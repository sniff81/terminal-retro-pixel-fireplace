#define _XOPEN_SOURCE 700
#define _DEFAULT_SOURCE

#if defined(__has_include)
#  if __has_include(<ncursesw/curses.h>)
#    include <ncursesw/curses.h>
#  else
#    include <ncurses.h>
#  endif
#else
#  include <ncurses.h>
#endif
#include <locale.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <wchar.h>
#include <pthread.h>
#include <SDL2/SDL.h>


#define W 16
#define H 16
#define CELLS (W * H)
#define FPS 15
/* Number of frames skipped between major fire physics updates (6 = update every 7th tick). */
#define FIRE_SKIP_FRAMES 6
#define MAX_RED_SPARKS 8
#define MAX_YELLOW_SPARKS 8


#define SAMPLE_RATE 44100
#define CHANNELS 1
#define BUFFER_SIZE 4096

volatile int running = 1;

/*
 * Retro Pixel Fireplace - ncurses port
 *
 * The source animation uses a 16x16 cell buffer.  Each logical pixel is
 * rendered as the wide Unicode block "██" (two terminal columns), so a
 * pixel is approximately square in a normal monospace terminal.
 *
 * Controls:
 *   q / Q / Esc : quit
 */

/* Controls how high the flames reach (1 = very low, 12 = full height up to top). */
static int flame_height = 9;

/* Controls how high the outer side flames reach (0 = low/minimal, 12 = full height). */
static int flame_side_height = 9;

/* Controls ONLY the flame speed (1.0 = normal, higher = faster flames, e.g. 60.0). */
static double fire_speed = 60.0;

/* Controls vertical flame bounce intensity in logical rows (0.0 = off, 0.85 = subtle, 1.5 = bouncy). */
static double fire_bounce = 1.5;

typedef struct {
    bool active;
    int r, g, b;
} BlockCell;

static int fire[CELLS];
static int prev_fire[CELLS];
static int foreground_yellow[CELLS];
static int wood[CELLS];

/* Track 2-column block slots (y, x_pair) to avoid splitting "██" wide
   characters or clearing the whole screen every frame. */
static BlockCell *prev_blocks = NULL;
static BlockCell *curr_blocks = NULL;
static int blk_rows = 0;
static int blk_pairs = 0;

static double fire_wind = 0.0;
static int fire_gust_timer = 0;
static int fire_frame = 0;
static int fire_skip_counter = 0;
static double fire_interp_t = 0.0;
static double fire_bounce_phase = 0.0;

/* Match JavaScript retro-crunch flame constants. */
static const double FIRE_CRUNCH = 0.70;
static const double FIRE_CHUNK = 0.90;
static const double FIRE_EDGE_BREAK = 0.50;
static const double FIRE_SNAP = 0.10;

static double candle_phase = 0.0;
static double crown_phase = 0.0;
static double side_phase = 0.0;

static int forever_max = 18;
static int forever_min = 18;
static int match_count = 0;

typedef struct {
    int row, col;
    bool active;
} Spark;

static Spark yellow[MAX_YELLOW_SPARKS];
static Spark red[MAX_RED_SPARKS];

static int yellow_stage[MAX_YELLOW_SPARKS];
static int yellow_start[MAX_YELLOW_SPARKS];

static double log_phase[CELLS];
static double log_speed[CELLS];
static double log_light_amount[CELLS];
static double log_hue_amount[CELLS];

static int clampi(int v, int lo, int hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static double clampd(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static int rnd(int lo, int hi) {
    if (hi <= lo) return lo;
    return lo + rand() % (hi - lo + 1);
}

static double frand01(void) {
    return (double)rand() / (double)RAND_MAX;
}

static bool is_flame(int v) {
    return v >= 19 && v <= 23;
}

static bool is_log(int v) {
    return v >= 26 && v <= 41;
}

static bool is_yellow(int v) {
    return v == 24 || v == 25;
}

static void rgb_from_hsl(double h, double s, double l,
                         int *out_r, int *out_g, int *out_b) {
    h = fmod(h, 360.0);
    if (h < 0.0) h += 360.0;
    s = clampd(s, 0.0, 1.0);
    l = clampd(l, 0.0, 1.0);

    double c = (1.0 - fabs(2.0 * l - 1.0)) * s;
    double hp = h / 60.0;
    double x = c * (1.0 - fabs(fmod(hp, 2.0) - 1.0));
    double r1 = 0, g1 = 0, b1 = 0;

    if (hp < 1)      { r1 = c; g1 = x; }
    else if (hp < 2) { r1 = x; g1 = c; }
    else if (hp < 3) { g1 = c; b1 = x; }
    else if (hp < 4) { g1 = x; b1 = c; }
    else if (hp < 5) { r1 = x; g1 = c; }
    else             { r1 = c; b1 = x; }

    double m = l - c / 2.0;
    *out_r = clampi((int)lround((r1 + m) * 255.0), 0, 255);
    *out_g = clampi((int)lround((g1 + m) * 255.0), 0, 255);
    *out_b = clampi((int)lround((b1 + m) * 255.0), 0, 255);
}

static void ensure_block_buffers(int rows, int cols) {
    int pairs = cols / 2;
    if (rows <= 0 || pairs <= 0) return;
    if (rows == blk_rows && pairs == blk_pairs && prev_blocks && curr_blocks) return;

    free(prev_blocks);
    free(curr_blocks);
    prev_blocks = calloc((size_t)rows * (size_t)pairs, sizeof(BlockCell));
    curr_blocks = calloc((size_t)rows * (size_t)pairs, sizeof(BlockCell));
    blk_rows = rows;
    blk_pairs = pairs;
}

static void clear_curr_blocks(void) {
    if (!curr_blocks || blk_rows <= 0 || blk_pairs <= 0) return;
    memset(curr_blocks, 0, (size_t)blk_rows * (size_t)blk_pairs * sizeof(BlockCell));
}

static void set_block_pair(int y, int x, int r, int g, int b) {
    if (!curr_blocks || y < 0 || y >= blk_rows || x < 0 || x + 1 >= COLS) return;
    int p = x / 2;
    if (p < 0 || p >= blk_pairs) return;
    BlockCell *cell = &curr_blocks[y * blk_pairs + p];
    cell->active = true;
    cell->r = r;
    cell->g = g;
    cell->b = b;
}

static void stage_pixel(int row, int col, int scale, int r, int g, int b,
                        int top, int left) {
    for (int sy = 0; sy < scale; ++sy) {
        int y = top + row * scale + sy;
        if (y < 0 || y >= LINES) continue;
        for (int sx = 0; sx < scale; ++sx) {
            int x = left + col * scale * 2 + sx * 2;
            if (x < 0 || x + 1 >= COLS) continue;
            set_block_pair(y, x, r, g, b);
        }
    }
}

static bool block_equal(const BlockCell *a, const BlockCell *b) {
    if (a->active != b->active) return false;
    if (!a->active) return true;
    return a->r == b->r && a->g == b->g && a->b == b->b;
}

static void present_blocks(bool force_full) {
    if (!prev_blocks || !curr_blocks || blk_rows <= 0 || blk_pairs <= 0) return;

    if (force_full) {
        printf("\033[0m\033[2J\033[H");
        memset(prev_blocks, 0, (size_t)blk_rows * (size_t)blk_pairs * sizeof(BlockCell));
    }

    int last_r = -1, last_g = -1, last_b = -1;
    bool has_last_color = false;

    for (int y = 0; y < blk_rows; ++y) {
        int p = 0;
        while (p < blk_pairs) {
            int idx = y * blk_pairs + p;
            if (!force_full && block_equal(&prev_blocks[idx], &curr_blocks[idx])) {
                ++p;
                continue;
            }

            int run_start = p;
            int screen_x = run_start * 2 + 1;
            int screen_y = y + 1;
            printf("\033[%d;%dH", screen_y, screen_x);

            while (p < blk_pairs) {
                int cidx = y * blk_pairs + p;
                if (!force_full && block_equal(&prev_blocks[cidx], &curr_blocks[cidx]))
                    break;

                BlockCell *c = &curr_blocks[cidx];
                if (!c->active) {
                    if (has_last_color) {
                        printf("\033[0m");
                        has_last_color = false;
                        last_r = last_g = last_b = -1;
                    }
                    printf("  ");
                } else {
                    if (!has_last_color || c->r != last_r ||
                        c->g != last_g || c->b != last_b) {
                        printf("\033[38;2;%d;%d;%dm", c->r, c->g, c->b);
                        last_r = c->r;
                        last_g = c->g;
                        last_b = c->b;
                        has_last_color = true;
                    }
                    printf("██");
                }

                prev_blocks[cidx] = *c;
                ++p;
            }
        }
    }

    if (has_last_color) printf("\033[0m");
    fflush(stdout);
}

/* Radial flame gradient: bright yellow at the inner core -> orange on the outer edge. */
static void flame_rgb(int id, int row, int col, int *r, int *g, int *b) {
    const double cx = 8.0;
    const double cy = 16.0 * 0.72;
    const double inner_radius = 16.0 * 0.08;
    const double outer_radius = 16.0 * 0.66;
    double px = col + 0.5;
    double py = row + 0.5;
    double radius = hypot(px - cx, py - cy);
    double t = (radius - inner_radius) / (outer_radius - inner_radius);
    t = clampd(t, 0.0, 1.0);

    static const double stops[] = {0.00, 0.22, 0.48, 0.74, 1.00};
    static const int colors[][3] = {
        {255, 250, 15},   /* bright yellow core */
        {255, 232, 10},   /* bright yellow */
        {255, 200, 12},   /* golden yellow */
        {255, 165, 8},    /* warm orange */
        {242, 128, 4}     /* outer orange */
    };
    int k = 0;
    while (k < 3 && t > stops[k + 1]) ++k;
    double f = (t - stops[k]) / (stops[k + 1] - stops[k]);
    double heat_scale = is_flame(id) ? clampd(0.88 + (id - 19) * 0.03, 0.88, 1.00) : 1.0;

    double out_r = (colors[k][0] + (colors[k + 1][0] - colors[k][0]) * f) * heat_scale;
    double out_g = (colors[k][1] + (colors[k + 1][1] - colors[k][1]) * f) * heat_scale;
    double out_b = (colors[k][2] + (colors[k + 1][2] - colors[k][2]) * f) * heat_scale;

    *r = clampi((int)lround(out_r), 0, 255);
    *g = clampi((int)lround(out_g), 0, 255);
    *b = clampi((int)lround(out_b), 0, 255);
}

static void pixel_color(int id, int row, int col, int *r, int *g, int *b) {
    if (is_flame(id)) {
        flame_rgb(id, row, col, r, g, b);
        return;
    }

    if (is_log(id)) {
        double progress = clampd((row - 12.0) / 3.0, 0.0, 1.0);
        double light = 60.0 - progress * 37.0;
        double hue = 27.0 + progress * 3.0;
        double sat = 48.0 + progress * 8.0;
        int index = row * W + col;
        log_phase[index] += log_speed[index];
        light += sin(log_phase[index]) * log_light_amount[index];
        hue += sin(log_phase[index] * 0.73 + 1.2) * log_hue_amount[index];
        rgb_from_hsl(hue, sat / 100.0, light / 100.0, r, g, b);
        return;
    }

    static const double hue[43] = {
        0,21,20,10,0,29,34,0,0,0,0,0,0,0,0,0,0,0,0,25,29,34,39,43,48,53,57,24,22,19,22,22,22,22,22,24,22,19,23,24,22,18,25
    };
    static const double sat[42] = {
        0,100,100,100,0,100,100,0,0,0,0,0,0,0,0,0,0,0,90,100,100,100,100,100,100,100,55,51,58,54,56,55,55,55,55,51,58,54,56,51,55,55
    };
    static const double light[43] = {
        0,0,0,0,0,50,50,0,0,0,0,0,0,0,0,0,0,0,0,45,50,50,50,50,50,50,50,10,14,8,4,11,4,4,4,4,7,4,6,5,6,4,4
    };

    if (id == 24 || id == 25) {
        rgb_from_hsl(hue[id], sat[id] / 100.0, light[id] / 100.0, r, g, b);
        return;
    }
    if (id >= 1 && id <= 8) {
        rgb_from_hsl(hue[id], sat[id] / 100.0, light[id] / 100.0, r, g, b);
        return;
    }
    *r = *g = *b = 0;
}

static void init_wood_and_log_shimmer(void) {
    memset(wood, 0, sizeof wood);
    for (int c = 0; c < 16; ++c) wood[15 * 16 + c] = rnd(27, 33);
    for (int c = 1; c < 15; ++c) wood[14 * 16 + c] = rnd(27, 33);
    for (int c = 6; c < 13; ++c) wood[13 * 16 + c] = rnd(34, 41);
    for (int c = 10; c < 12; ++c) wood[12 * 16 + c] = rnd(34, 41);

    for (int i = 0; i < CELLS; ++i) {
        log_phase[i] = frand01() * 6.283185307179586;
        log_speed[i] = 0.012 + frand01() * 0.018;
        log_light_amount[i] = 1.8 + frand01() * 2.0;
        log_hue_amount[i] = 0.35 + frand01() * 0.9;
    }
}

static void spread_fire(int src, int next[CELLS]) {
    if (src < 0 || src >= CELLS) return;
    int heat = fire[src];
    if (!is_flame(heat)) return;

    double cooling_roll = frand01();
    int cooling = cooling_roll < (0.08 + FIRE_CRUNCH * 0.10) ? 3 :
                  cooling_roll < (0.30 + FIRE_CRUNCH * 0.16) ? 2 :
                  cooling_roll < (0.66 + FIRE_CRUNCH * 0.10) ? 1 : 0;
    int value = heat - cooling;
    if (value < 19) return;

    double roll = frand01();
    int drift = roll < 0.08 ? -2 :
                roll < 0.28 ? -1 :
                roll < 0.72 ? 0 :
                roll < 0.92 ? 1 : 2;
    drift += (int)fire_wind;
    drift = clampi(drift, -2, 2);

    int col = src & 15;
    int target_col = clampi(col + drift, 0, 15);
    int dst = src - 16 + target_col - col;

    if (dst >= 0 && dst < 240) {
        int target = next[dst];
        if ((target == 0 || is_flame(target)) && target < value)
            next[dst] = value;
    }

    if (heat >= 21 && frand01() < FIRE_CHUNK) {
        int dir = frand01() < 0.5 ? -1 : 1;
        int bc = col + dir;
        int bd = src - 16 + dir;
        if (bc >= 0 && bc < 16 && bd >= 0 && bd < 240) {
            int bh = value - (frand01() < 0.65 ? 0 : 1);
            int bt = next[bd];
            if ((bt == 0 || is_flame(bt)) && bt < bh) next[bd] = bh;
        }
    }

    if (heat >= 22 && frand01() < (0.07 + FIRE_CRUNCH * 0.07)) {
        int dir = frand01() < 0.5 ? -1 : 1;
        int fc = col + dir;
        int fd = src - 16 + dir;
        if (fc >= 0 && fc < 16 && fd >= 0 && fd < 240) {
            int ft = next[fd];
            int fh = value - 1;
            if ((ft == 0 || is_flame(ft)) && ft < fh) next[fd] = fh;
        }
    }
}

static void do_fire(void) {
    ++fire_frame;
    --fire_gust_timer;
    if (fire_gust_timer <= 0) {
        fire_wind = rnd(-1, 1);
        fire_gust_timer = rnd(2, 6);
    }

    int next[CELLS];
    memcpy(next, fire, sizeof next);

    for (int i = 0; i < 240; ++i) {
        int value = fire[i];
        if (is_flame(value)) {
            double fade = frand01();
            int cooling = fade < (0.07 + FIRE_CRUNCH * 0.09) ? 3 :
                          fade < (0.27 + FIRE_CRUNCH * 0.13) ? 2 :
                          fade < (0.62 + FIRE_CRUNCH * 0.10) ? 1 : 0;
            if (frand01() < FIRE_SNAP * FIRE_CRUNCH) {
                next[i] = 0;
            } else {
                value -= cooling;
                next[i] = value < 19 ? 0 : value;
            }
        }
    }

    for (int row = 13; row >= 0; --row) {
        for (int col = 0; col < 16; ++col) {
            int source = (row + 1) * 16 + col;
            spread_fire(source, next);
            if (row > 1 && fire[source] >= 22 &&
                frand01() < (0.025 + FIRE_CRUNCH * 0.025))
                spread_fire(source, next);
        }
    }

    for (int row = 0; row < 5; ++row) {
        for (int col = 0; col < 16; ++col) {
            int idx = row * 16 + col;
            if (is_flame(next[idx])) {
                int neighbors = 0;
                if (col > 0 && is_flame(next[idx - 1])) ++neighbors;
                if (col < 15 && is_flame(next[idx + 1])) ++neighbors;
                if (row < 4 && is_flame(next[idx + 16])) ++neighbors;
                if (neighbors == 0 && frand01() < FIRE_EDGE_BREAK)
                    next[idx] = 0;
            }
        }
    }

    static const int side_cols[6] = {0, 1, 2, 13, 14, 15};
    for (int row = 10; row <= 14; ++row) {
        for (int s = 0; s < 6; ++s) {
            int col = side_cols[s];
            int idx = row * 16 + col;
            if (is_flame(next[idx])) {
                int neighbors = 0;
                if (col > 0 && is_flame(next[idx - 1])) ++neighbors;
                if (col < 15 && is_flame(next[idx + 1])) ++neighbors;
                if (row > 0 && is_flame(next[idx - 16])) ++neighbors;
                if (row < 14 && is_flame(next[idx + 16])) ++neighbors;
                if (neighbors <= 1 && frand01() < FIRE_EDGE_BREAK * 0.85)
                    next[idx] = 0;
            }
        }
    }

    for (int i = 0; i < 240; ++i) {
        if (is_flame(fire[i]) || is_flame(next[i])) fire[i] = next[i];
    }
}

static void candle_sway(double phase_delta) {
    candle_phase = fmod(candle_phase + phase_delta, 6.283185307179586);
    double sway_wave = sin(candle_phase);

    int next[CELLS];
    memcpy(next, fire, sizeof next);

    for (int i = 0; i < 240; ++i) {
        if (is_flame(next[i])) next[i] = 0;
    }

    for (int row = 0; row < 15; ++row) {
        double height_weight = (14.0 - row) / 14.0;
        int shift = (int)lround(sway_wave * (0.35 + height_weight * 1.25));

        for (int col = 0; col < 16; ++col) {
            int src_idx = row * 16 + col;
            int value = fire[src_idx];
            if (!is_flame(value)) continue;

            int inward = 0;
            if (col < 4 && frand01() < 0.35) inward = 1;
            else if (col > 11 && frand01() < 0.35) inward = -1;

            int target_col = clampi(col + shift + inward, 0, 15);

            double dist_from_center = fabs(target_col - 7.5);
            int out_val = value;
            if (dist_from_center > 4.5 && frand01() < 0.35) {
                out_val--;
            }

            if (out_val >= 19) {
                int dst_idx = row * 16 + target_col;
                if (next[dst_idx] == 0 || next[dst_idx] < out_val) {
                    next[dst_idx] = out_val;
                }
            }
        }
    }

    for (int i = 0; i < 240; ++i) {
        int old = fire[i], updated = next[i];
        if ((old == 0 || is_flame(old)) &&
            (updated == 0 || is_flame(updated)))
            fire[i] = updated;
    }
}

static void crown_shape(double phase_delta) {
    crown_phase = fmod(crown_phase + phase_delta, 6.283185307179586);
    double side_factor = clampd(flame_side_height / 12.0, 0.0, 1.0);
    double arch_gain = 11.5 - side_factor * 4.5;

    for (int col = 0; col < 16; ++col) {
        bool is_side = (col <= 2 || col >= 13);
        double norm_x = (col - 7.5) / 7.5;
        double arch_curve = norm_x * norm_x * arch_gain;
        double wave = sin(crown_phase + col * 0.45) * 1.1;
        double ripple = cos(crown_phase * 0.7 - col * 0.3) * 0.5;

        int top_row = (int)lround(2.2 + arch_curve - wave - ripple);
        top_row = clampi(top_row, 0, 9);
        if (is_side) {
            int low_ceiling = 14 - (int)lround(side_factor * 3.5);
            if (top_row < low_ceiling) top_row = low_ceiling;
        }

        for (int row = 0; row < 15; ++row) {
            int idx = row * 16 + col;
            int val = fire[idx];
            if (val != 0 && !is_flame(val)) continue;

            if (row < top_row) {
                fire[idx] = 0;
            } else if (row == top_row) {
                if (val >= 19 && val > 20) fire[idx] = 20;
            } else if (row == top_row + 1) {
                if (val > 21) fire[idx] = 21;
            }
        }
    }
}

static void animate_side_flames(double phase_delta) {
    side_phase = fmod(side_phase + phase_delta, 6.283185307179586);
    double side_factor = clampd(flame_side_height / 12.0, 0.0, 1.0);
    if (side_factor <= 0.0) return;

    static const int side_cols[6] = {0, 1, 2, 13, 14, 15};

    for (int s = 0; s < 6; ++s) {
        int col = side_cols[s];
        bool is_left = (col <= 2);
        double edge_t = is_left ? ((2 - col) / 2.0) : ((col - 13) / 2.0);

        double bounce_wave = fabs(sin(side_phase * 1.15 + col * 1.35 + (is_left ? 0.0 : 1.7)));
        double secondary_hop = 0.5 + 0.5 * cos(side_phase * 2.4 - col * 0.85);
        double max_lift = 1.2 + side_factor * (2.6 - edge_t * 0.8);
        double tip_exact = 14.2 - bounce_wave * max_lift - secondary_hop * 0.9 * side_factor;
        int tip_row = clampi((int)lround(tip_exact), 11, 14);

        for (int row = 14; row >= tip_row; --row) {
            int idx = row * 16 + col;
            if (is_log(wood[idx])) continue;

            double span = (14 > tip_row) ? (double)(14 - row) / (double)(14 - tip_row) : 1.0;
            double seed_prob = (0.55 + 0.40 * side_factor * bounce_wave) * (1.0 - span * 0.35);
            if (frand01() < seed_prob) {
                int heat = 22 - (int)lround(span * 2.0) + rnd(-1, 1);
                heat = clampi(heat, 19, 23);
                if (!is_flame(fire[idx]) || fire[idx] < heat) {
                    fire[idx] = heat;
                }
            }
        }
    }
}

static void update_yellow_sparks(void) {
    for (int i = 0; i < MAX_YELLOW_SPARKS; ++i) {
        if (yellow_stage[i] == 0) {
            yellow_start[i] = rnd(0, 15);
            yellow[i].active = true;
            yellow[i].col = yellow_start[i];
            yellow[i].row = 15;
        }

        int stage = yellow_stage[i];
        if (stage < 3) yellow[i].row = 15;
        else if (stage < 6) yellow[i].row = 14;
        else if (stage < 9) yellow[i].row = 13;
        else yellow[i].row = 12;

        yellow[i].col = yellow_start[i];
        yellow_stage[i]++;
        if (yellow_stage[i] > 11) yellow_stage[i] = 0;
    }
}

static bool red_touches(int row, int col, int skip) {
    for (int i = 0; i < MAX_RED_SPARKS; ++i) {
        if (i == skip || !red[i].active) continue;
        if (abs(red[i].row - row) + abs(red[i].col - col) <= 1)
            return true;
    }
    return false;
}

static void update_red_sparks(void) {
    for (int i = MAX_RED_SPARKS - 1; i >= 0; --i) {
        if (!red[i].active) continue;
        if (frand01() < 0.70) {
            int nr = red[i].row - 1;
            if (nr < 0) {
                red[i].active = false;
                continue;
            }
            if (!red_touches(nr, red[i].col, i)) red[i].row = nr;
        }
    }

    for (int tries = 0; tries < 20; ++tries) {
        int count = 0;
        for (int i = 0; i < MAX_RED_SPARKS; ++i)
            if (red[i].active) ++count;
        if (count >= MAX_RED_SPARKS) break;
        if (frand01() >= 0.75) continue;

        int col = rnd(0, 15);
        int row = rnd(2, 14);
        int idx = row * 16 + col;
        int id = fire[idx];
        if (id >= 19 && id <= 41) continue;
        if (red_touches(row, col, -1)) continue;

        for (int i = 0; i < MAX_RED_SPARKS; ++i) {
            if (!red[i].active) {
                red[i].active = true;
                red[i].row = row;
                red[i].col = col;
                break;
            }
        }
        break;
    }
}

static void add_flame_sources(void) {
    int h_scale = clampi(flame_height, 1, 12);
    int side_scale = clampi(flame_side_height, 0, 12);

    for (int col = 0; col < 16; ++col) {
        int dmin;
        bool is_side_col = (col <= 2 || col >= 13);

        if (col == 0 || col == 15) dmin = rnd(10, 13);
        else if (col == 1 || col == 14) dmin = rnd(9, 12);
        else if (col == 2 || col == 13) dmin = rnd(8, 10);
        else if (col == 3 || col == 4) dmin = rnd(7, 9);
        else if (col == 5 || col == 6 || col == 7) dmin = rnd(6, 8);
        else if (col == 8 || col == 9 || col == 10) dmin = rnd(4, 6);
        else dmin = rnd(5, 7);

        int lame = rnd(0, 2);
        ++match_count;
        if (forever_max < 18 && match_count > 9128) {
            ++forever_max;
            if (forever_max > 17) {
                match_count = 0;
                forever_max = 18;
            }
            ++forever_min;
            if (forever_min > 0) forever_min = 18;
        }

        int lo = forever_min - dmin - lame;
        int hi = forever_max - dmin - lame;
        int count = (lo <= hi) ? rnd(lo, hi) : rnd(hi, lo);
        int effective_scale = is_side_col ? (h_scale * side_scale) / 12 : h_scale;
        count = (count * effective_scale) / 10;
        count = clampi(count, 0, 16);

        for (int i = 2; i < count; ++i) {
            int idx = 272 + col - i * 16;
            if (idx < 0 || idx >= CELLS) continue;

            int value = 22;
            if (i == count - 1) value = 19;
            else if (i == count - 2) value = (frand01() < 0.5 ? 20 : 21);
            else if (i == count - 3) value = rnd(20, 21);
            else if (i == count - 4) value = rnd(21, 22);
            else if (i == count - 5) value = rnd(22, 23);
            else if (i == count - 6) value = 23;
            else if (i == count - 7) value = 23;

            fire[idx] = clampi(value, 19, 23);
        }
    }
}

static void restore_wood(void) {
    for (int i = 0; i < CELLS; ++i)
        if (is_log(wood[i])) fire[i] = wood[i];
}

/* 1) Fire physics: advances major simulation updates every (FIRE_SKIP_FRAMES + 1) ticks,
      scaled directly by `fire_speed`. */
static void update_fire_physics(double speed_val) {
    if (speed_val <= 0.0) return;

    memcpy(prev_fire, fire, sizeof prev_fire);

    int passes = clampi((int)lround(speed_val), 1, 64);
    double candle_delta = 0.14 * speed_val;
    double crown_delta  = 0.14 * speed_val;
    double side_delta   = 0.46 * speed_val;

    for (int p = 0; p < passes; ++p) {
        add_flame_sources();
        do_fire();
    }
    animate_side_flames(side_delta);
    candle_sway(candle_delta);
    crown_shape(crown_delta);
    restore_wood();
}

/* 3) Other effects: continue updating normally at 15 FPS. */
static void update_other_effects(void) {
    fire_bounce_phase = fmod(fire_bounce_phase + 0.55, 6.283185307179586);

    update_yellow_sparks();
    memset(foreground_yellow, 0, sizeof foreground_yellow);
    for (int i = 0; i < MAX_YELLOW_SPARKS; ++i) {
        if (yellow[i].active) {
            int idx = yellow[i].row * 16 + yellow[i].col;
            if (idx > 0 && idx < CELLS)
                foreground_yellow[idx] = (yellow_stage[i] & 1) ? 24 : 25;
        }
    }
    restore_wood();
    update_red_sparks();

    foreground_yellow[0] = 0;
}

static void simulate_frame(void) {
    int skip = FIRE_SKIP_FRAMES < 0 ? 0 : FIRE_SKIP_FRAMES;
    int interval = skip + 1;
    double speed_factor = clampd(fire_speed / 7.0, 0.15, 1.0);

    if (fire_skip_counter == 0) {
        update_fire_physics(fire_speed);
        fire_interp_t = 0.0;
    } else {
        double base_step = 1.0 / (double)interval;
        fire_interp_t = clampd(fire_interp_t + base_step * speed_factor, 0.0, 1.0);
    }

    fire_skip_counter = (fire_skip_counter + 1) % interval;
    update_other_effects();
}

static int get_fire_bounce_dy(int col) {
    if (fire_bounce <= 0.0) return 0;
    double wave = sin(fire_bounce_phase + col * 0.42);
    double hop = wave >= 0.0 ? pow(wave, 0.75) : -pow(-wave, 0.85) * 0.5;
    return (int)lround(hop * fire_bounce);
}

/* 2) Flame rendering at 15 FPS using interpolation between prev_fire and fire. */
static void sample_interpolated_flame_rgb(int prev_id, int curr_id, int row, int col,
                                          double t, int *r, int *g, int *b) {
    bool prev_f = is_flame(prev_id);
    bool curr_f = is_flame(curr_id);

    int pr = 0, pg = 0, pb = 0;
    int cr = 0, cg = 0, cb = 0;

    if (prev_f) flame_rgb(prev_id, row, col, &pr, &pg, &pb);
    if (curr_f) flame_rgb(curr_id, row, col, &cr, &cg, &cb);

    if (prev_f && curr_f) {
        *r = clampi((int)lround(pr + (cr - pr) * t), 0, 255);
        *g = clampi((int)lround(pg + (cg - pg) * t), 0, 255);
        *b = clampi((int)lround(pb + (cb - pb) * t), 0, 255);
    } else if (!prev_f && curr_f) {
        double in_t = clampd(0.25 + 0.75 * t, 0.0, 1.0);
        *r = clampi((int)lround(cr * in_t), 0, 255);
        *g = clampi((int)lround(cg * in_t), 0, 255);
        *b = clampi((int)lround(cb * in_t), 0, 255);
    } else if (prev_f && !curr_f) {
        double out_t = clampd(1.0 - t, 0.0, 1.0);
        *r = clampi((int)lround(pr * out_t), 0, 255);
        *g = clampi((int)lround(pg * out_t), 0, 255);
        *b = clampi((int)lround(pb * out_t), 0, 255);
    } else {
        *r = *g = *b = 0;
    }
}

static void render_fireplace(bool force_full) {
    ensure_block_buffers(LINES, COLS);
    clear_curr_blocks();

    int scale = COLS / 32;
    int by_height = LINES / 16;
    if (by_height < scale) scale = by_height;
    if (scale < 1) scale = 1;

    int image_w = 32 * scale;
    int image_h = 16 * scale;
    int left = ((COLS - image_w) / 2) & ~1;
    int top = LINES - image_h;
    if (top < 0) top = 0;

    for (int i = 0; i < MAX_RED_SPARKS; ++i) {
        if (!red[i].active) continue;
        int idx = red[i].row * 16 + red[i].col;
        int id = fire[idx];
        if (id >= 19 && id <= 41) continue;
        stage_pixel(red[i].row, red[i].col, scale, 255, 112, 0, top, left);
    }

    /* Render logs in place first so bouncing fire doesn't pull logs off the base. */
    for (int row = 0; row < 16; ++row) {
        for (int col = 0; col < 16; ++col) {
            int idx = row * 16 + col;
            if (!is_log(wood[idx])) continue;

            int r, g, b;
            pixel_color(wood[idx], row, col, &r, &g, &b);
            stage_pixel(row, col, scale, r, g, b, top, left);
        }
    }

    /* Render interpolated flame pixels at 15 FPS with bounce offset, never
       overlapping logs, and filling any gap left above logs when lifting. */
    int col_dy[16];
    for (int col = 0; col < 16; ++col) {
        col_dy[col] = get_fire_bounce_dy(col);
    }

    for (int row = 0; row < 16; ++row) {
        for (int col = 0; col < 16; ++col) {
            int dy = col_dy[col];
            int draw_row = clampi(row + dy, 0, 14);
            if (is_log(wood[draw_row * 16 + col])) continue;

            int src_row = clampi(draw_row - dy, 0, 14);
            int idx = src_row * 16 + col;
            int prev_id = prev_fire[idx];
            int curr_id = fire[idx];
            if (!is_flame(prev_id) && !is_flame(curr_id)) continue;

            int r, g, b;
            sample_interpolated_flame_rgb(prev_id, curr_id, src_row, col,
                                          fire_interp_t, &r, &g, &b);
            if (r == 0 && g == 0 && b == 0) continue;

            stage_pixel(draw_row, col, scale, r, g, b, top, left);
        }
    }

    /* If a column bounced upward (dy < 0), fill the vacated space right above
       any log using the same radial flame gradient so no gap appears. */
    for (int col = 0; col < 16; ++col) {
        int dy = col_dy[col];
        if (dy >= 0) continue;

        int base_row = 14;
        while (base_row > 0 && is_log(wood[base_row * 16 + col])) {
            --base_row;
        }
        int lift_top = clampi(base_row + dy, 0, base_row);
        for (int r_fill = lift_top; r_fill <= base_row; ++r_fill) {
            if (is_log(wood[r_fill * 16 + col])) continue;
            int idx = r_fill * 16 + col;
            int prev_id = prev_fire[idx];
            int curr_id = fire[idx];
            int r, g, b;
            if (is_flame(prev_id) || is_flame(curr_id)) {
                sample_interpolated_flame_rgb(prev_id, curr_id, r_fill, col,
                                              fire_interp_t, &r, &g, &b);
            } else {
                flame_rgb(22, r_fill, col, &r, &g, &b);
            }
            stage_pixel(r_fill, col, scale, r, g, b, top, left);
        }
    }

    for (int row = 0; row < 16; ++row) {
        for (int col = 0; col < 16; ++col) {
            int id = foreground_yellow[row * 16 + col];
            if (!is_yellow(id)) continue;
            int r, g, b;
            pixel_color(id, row, col, &r, &g, &b);
            stage_pixel(row, col, scale, r, g, b, top, left);
        }
    }

    present_blocks(force_full);
}



void *loop_two(void *arg) {

    SDL_AudioDeviceID audio_device = 0;
    SDL_AudioSpec want;
    SDL_AudioSpec have;

    if (SDL_Init(SDL_INIT_AUDIO) != 0) {
        fprintf(stderr, "SDL audio initialization failed: %s\n", SDL_GetError());
        running = 0;
        return 0;
    }

    SDL_zero(want);
    SDL_zero(have);

    want.freq = SAMPLE_RATE;
    want.format = AUDIO_S16SYS;
    want.channels = CHANNELS;
    want.samples = BUFFER_SIZE;
    want.callback = NULL;

    audio_device = SDL_OpenAudioDevice(
        NULL,
        0,
        &want,
        &have,
        0
    );

    if (audio_device == 0) {
        fprintf(stderr, "Unable to open SDL audio device: %s\n", SDL_GetError());
        SDL_QuitSubSystem(SDL_INIT_AUDIO);
        running = 0;
        return 0;
    }

    /*
     * SDL_QueueAudio() does not perform sample-rate or format
     * conversion. Make sure Android/SDL actually gave us the
     * requested format.
     */
    if (have.freq != SAMPLE_RATE ||
        have.channels != CHANNELS ||
        have.format != AUDIO_S16SYS) {

        fprintf(stderr,
                "SDL audio format mismatch.\n"
                "Requested: %d Hz, %d channel, S16\n"
                "Received:  %d Hz, %d channel, format 0x%x\n",
                SAMPLE_RATE,
                CHANNELS,
                have.freq,
                have.channels,
                have.format);

        SDL_CloseAudioDevice(audio_device);
        SDL_QuitSubSystem(SDL_INIT_AUDIO);
        running = 0;
        return 0;
    }

    /*
     * Start the SDL playback device.
     *
     * With callback = NULL, SDL uses its queued-audio mechanism.
     * Audio is supplied later with SDL_QueueAudio().
     */
    SDL_PauseAudioDevice(audio_device, 0);

    double flame_accumulator = 0.0;
    double last_swoosh = 0.0;
    double base_swoosh_alpha = 0.04;

    double pop_envelope = 0.0;
    double pop_decay = 0.9996;
    double pop_max_vol = 0.35;
    long pop_cooldown = 0;
    double pop_filter_alpha = 0.05;
    double pop_filter_out = 0.0;

    double ember_filter_out = 0.0;
    double ember_filter_alpha = 0.07;

    unsigned long sample_counter = 0;

    short samples[BUFFER_SIZE];

    srand(time(NULL));

    while (running) {

        /*
         * Keep the SDL audio queue from growing without limit.
         *
         * Each sample is 2 bytes because the format is S16 mono.
         * BUFFER_SIZE therefore represents 8192 bytes of audio.
         */
        while (running &&
               SDL_GetQueuedAudioSize(audio_device) > (BUFFER_SIZE * 4)) {
            SDL_Delay(5);
        }

        if (!running)
            break;

        /*
         * Existing audio-generation algorithm.
         */
        for (int i = 0; i < BUFFER_SIZE; i++) {
            sample_counter++;

            double raw_noise =
                ((double)rand() / RAND_MAX * 2.0 - 1.0);

            flame_accumulator =
                (flame_accumulator + (0.12 * raw_noise)) * 0.98;

            double osc1 =
                0.4 * sin(sample_counter * 0.00004);

            double osc2 =
                0.3 * sin(sample_counter * 0.00012);

            double osc3 =
                0.2 * cos(sample_counter * 0.00045);

            double total_turbulence =
                osc1 + osc2 + osc3 + (0.1 * raw_noise);

            if (total_turbulence > 1.0)
                total_turbulence = 1.0;

            if (total_turbulence < -1.0)
                total_turbulence = -1.0;

            double dynamic_swoosh_alpha =
                base_swoosh_alpha +
                (total_turbulence * 0.015);

            if (dynamic_swoosh_alpha < 0.01)
                dynamic_swoosh_alpha = 0.01;

            last_swoosh =
                last_swoosh +
                dynamic_swoosh_alpha *
                (flame_accumulator - last_swoosh);

            double current_flame_vol =
                0.07 + (total_turbulence * 0.02);

            double sample =
                last_swoosh * current_flame_vol;

            double ember_thermal_wave =
                0.4 * sin(sample_counter * 0.00002) +
                0.3 * sin(sample_counter * 0.000007) +
                0.3 * ((double)rand() / RAND_MAX);

            double ember_pulse = 0.0;

            double current_ember_chance =
                4.0 + (ember_thermal_wave * 12.0);

            if (current_ember_chance < 1.0)
                current_ember_chance = 1.0;

            if (rand() % 4000 < current_ember_chance) {
                double micro_intensity =
                    0.020 +
                    ((double)rand() / RAND_MAX * 0.040);

                ember_pulse =
                    raw_noise * micro_intensity;
            }

            double dynamic_ember_alpha =
                ember_filter_alpha +
                (raw_noise * 0.01);

            if (dynamic_ember_alpha < 0.04)
                dynamic_ember_alpha = 0.04;

            ember_filter_out =
                ember_filter_out +
                dynamic_ember_alpha *
                (ember_pulse - ember_filter_out);

            sample += ember_filter_out * 1.3;

            if (pop_cooldown > 0)
                pop_cooldown--;

            if (pop_cooldown == 0 &&
                pop_envelope <= 0.001) {

                if (rand() % 900000 < 2) {
                    pop_envelope = 1.0;

                    pop_max_vol =
                        0.25 +
                        ((double)rand() / RAND_MAX * 0.15);

                    pop_decay =
                        0.9994 +
                        ((double)rand() / RAND_MAX * 0.0002);

                    pop_filter_alpha =
                        0.04 +
                        ((double)rand() / RAND_MAX * 0.04);

                    pop_cooldown =
                        SAMPLE_RATE * (12 + rand() % 18);
                }
            }

            double pop_signal = 0.0;

            if (pop_envelope > 0.001) {
                pop_signal =
                    raw_noise *
                    pop_envelope *
                    pop_max_vol;

                pop_envelope *= pop_decay;
            }

            pop_filter_out =
                pop_filter_out +
                pop_filter_alpha *
                (pop_signal - pop_filter_out);

            sample += pop_filter_out;

            if (sample > 1.0)
                sample = 1.0;

            if (sample < -1.0)
                sample = -1.0;

            samples[i] =
                (short)(sample * 32767);
        }

        /*
         * Send the generated samples to SDL.
         *
         * BUFFER_SIZE samples x 2 bytes/sample.
         */
        if (SDL_QueueAudio(
                audio_device,
                samples,
                sizeof(samples)) != 0) {

            fprintf(stderr,
                    "SDL_QueueAudio failed: %s\n",
                    SDL_GetError());

            running = 0;
            break;
        }
    }

    /*
     * Stop adding new audio.
     */
    SDL_ClearQueuedAudio(audio_device);

    SDL_CloseAudioDevice(audio_device);

    SDL_QuitSubSystem(SDL_INIT_AUDIO);

    return 0;
}


void *loop_one(void *arg) {
    setlocale(LC_ALL, "");
    srand((unsigned int)(time(NULL) ^ getpid()));

    initscr();
    cbreak();
    noecho();
    curs_set(0);
    keypad(stdscr, TRUE);
    nodelay(stdscr, TRUE);
    ensure_block_buffers(LINES, COLS);
    printf("\033[?25l\033[2J");
    fflush(stdout);

    if (has_colors()) {
        start_color();
        use_default_colors();
    }

    for (int i = 0; i < MAX_YELLOW_SPARKS; ++i) {
        yellow_stage[i] = i + 1;
        yellow[i].active = false;
    }
    for (int i = 0; i < MAX_RED_SPARKS; ++i)
        red[i].active = false;

    init_wood_and_log_shimmer();
    restore_wood();
    memcpy(prev_fire, fire, sizeof prev_fire);

    bool running = true;
    bool force_full = true;
    const struct timespec frame_delay = {0, 1000000000L / FPS};

    while (running) {
        int key;
        while ((key = getch()) != ERR) {
            if (key == 'q' || key == 'Q' || key == 27) {
                running = false;
                break;
            }
            if (key == KEY_RESIZE) {
                clear();
                force_full = true;
            }
        }
        if (!running) break;

        simulate_frame();
        render_fireplace(force_full);
        force_full = false;
        nanosleep(&frame_delay, NULL);
    }

    free(prev_blocks);
    free(curr_blocks);
    printf("\033[0m\033[?25h\033[2J\033[H");
    fflush(stdout);
    endwin();
    return 0;
}


int main() {
    pthread_t thread1;

    pthread_create(&thread1, NULL, loop_one, NULL);
   // pthread_create(&thread2, NULL, loop_two, NULL);

    pthread_join(thread1, NULL);
  //  pthread_join(thread2, NULL);

    return 0;
}

