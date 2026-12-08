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
#include <sys/types.h>
#include <SDL2/SDL.h>


#define W 16
#define H 16
#define CELLS (W * H)
#define FPS 15
/* Number of frames skipped between major fire physics updates (6 = update every 7th tick). */
#define FIRE_SKIP_FRAMES 6
#define MAX_RED_SPARKS 8
#define MAX_YELLOW_SPARKS 8
#define MAX_L_FLAMES 6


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
static double fire_speed = 1.0;

/* Multiplier applied to flame motion speed (1.0 = normal, >1.0 = faster, <1.0 = slower). */
static double flame_speed_multiplier = 1.0;

/* Controls vertical flame bounce intensity in logical rows (0.0 = off, 0.85 = subtle, 1.5 = bouncy). */
static double fire_bounce = 1.5;

/* Bounces the entire flame mass up/down together in logical rows without any wave (0.0 = off). */
static double fire_uniform_bounce = 1.0;

typedef struct {
    bool active;
    int r, g, b;
} BlockCell;

/* 3 columns (width) x 2 rows (height) upside-down "L":
 * Row 0: 1 1 1
 * Row 1: 1 0 0
 */
static const int L_FLAME_SHAPE[3][3] = {
    {1, 1, 1},
    {1, 0, 0},
    {1, 0, 0}
};

typedef struct {
    double x;        /* Left column in 0..W (rolls left -> right indefinitely) */
    double vx;       /* Horizontal speed (logical cols per frame) */
    double base_row; /* Anchor row inside the flame body */
    double amp;      /* Vertical rise/fall range in logical rows */
    double phase;    /* Current oscillation phase */
    double freq;     /* Rise/fall rate (radians per frame) */
    int heat_id;     /* Flame heat value (19..23) for color gradient */
} RollingLFlame;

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
static const double FIRE_CRUNCH = 0.0;
static const double FIRE_CHUNK = 0.0;
static const double FIRE_EDGE_BREAK = 0.0;
static const double FIRE_SNAP = 0.0;

static double candle_phase = 0.0;
static double crown_phase = 0.0;
static double side_phase = 0.0;
static double curl_phase = 0.0;

static int forever_max = 18;
static int forever_min = 18;
static int match_count = 0;

typedef struct {
    int row, col;
    bool active;
} Spark;

static Spark yellow[MAX_YELLOW_SPARKS];
static Spark red[MAX_RED_SPARKS];
static RollingLFlame l_flames[MAX_L_FLAMES];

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

static double get_effective_flame_speed(void) {
    double mult = flame_speed_multiplier < 0.0 ? 0.0 : flame_speed_multiplier;
    return fire_speed * mult;
}

/* Semi-circle profile across all columns (0..15): 1.0 at center (7.5), curving down to 0.0 at edges. */
static double semicircle_profile(int col) {
    double nx = (col - 7.5) / 7.5;
    double r2 = clampd(1.0 - nx * nx, 0.0, 1.0);
    return sqrt(r2);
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
    else if (hp < 5) { r1 = x; b1 = c; }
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

/* Radial flame gradient: bright yellow at the inner core -> red on the outer edge.
   Center of gradient is at the very bottom center of the screen (row H, col W/2). */
static void flame_rgb(int id, int row, int col, int *r, int *g, int *b) {
    const double cx = W * 0.5;
    const double cy = H * 1.0;

    const double inner_radius = W * 0.1;
    const double outer_radius = W * 0.9;

    double px = col + 0.5;
    double py = row + 0.5;
    double radius = hypot(px - cx, py - cy);

    double t = (radius - inner_radius) / (outer_radius - inner_radius);
    t = clampd(t, 0.0, 1.0);

    static const int yellow[3] = {255, 232, 10};
    static const int red[3]    = {200, 0, 0};

    double out_r = yellow[0] + (red[0] - yellow[0]) * t;
    double out_g = yellow[1] + (red[1] - yellow[1]) * t;
    double out_b = yellow[2] + (red[2] - yellow[2]) * t;

    if (is_flame(id)) {
        double heat_scale = clampd(0.90 + (id - 19) * 0.025, 0.90, 1.00);
        out_r *= heat_scale;
        out_g *= heat_scale;
        out_b *= heat_scale;
    }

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

static void init_rolling_l_flames(void) {
    for (int i = 0; i < MAX_L_FLAMES; ++i) {
        l_flames[i].x = frand01() * (double)W;
        l_flames[i].vx = 0.08 + frand01() * 0.24;        /* Roll left -> right at varied speeds */
        l_flames[i].base_row = 9.5 + frand01() * 3.0;     /* Anchor inside the flame body */
        l_flames[i].amp = 1.5 + frand01() * 2.2;          /* Rise and fall within the flames */
        l_flames[i].phase = frand01() * 6.283185307179586;
        l_flames[i].freq = 0.08 + frand01() * 0.26;       /* Different rise/fall rates */
        l_flames[i].heat_id = rnd(20, 23);
    }
}

static void update_rolling_l_flames(void) {
    double mult = flame_speed_multiplier < 0.0 ? 0.0 : flame_speed_multiplier;
    for (int i = 0; i < MAX_L_FLAMES; ++i) {
        /* Indefinitely roll left -> right, wrapping smoothly around W */
        l_flames[i].x += l_flames[i].vx * mult;
        while (l_flames[i].x >= (double)W) {
            l_flames[i].x -= (double)W;
        }
        while (l_flames[i].x < 0.0) {
            l_flames[i].x += (double)W;
        }

        /* Rise and fall at each flame's own rate */
        l_flames[i].phase += l_flames[i].freq * mult;
        if (l_flames[i].phase > 6283185.307179586) {
            l_flames[i].phase -= 6283185.307179586;
        }
    }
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

    /* Prune isolated floating specks near the top tips */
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
        int shift = (int)lround(sway_wave * (0.45 + height_weight * 1.35));

        for (int col = 0; col < 16; ++col) {
            int src_idx = row * 16 + col;
            int value = fire[src_idx];
            if (!is_flame(value)) continue;

            int target_col = clampi(col + shift, 0, 15);
            int dst_idx = row * 16 + target_col;
            if (next[dst_idx] == 0 || next[dst_idx] < value) {
                next[dst_idx] = value;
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

/* Pixel-fireplace style rolling edge crests and curling flame tongues on the flanks */
static void edge_crests_and_curls(double phase_delta) {
    curl_phase = fmod(curl_phase + phase_delta, 6.283185307179586);
    double side_factor = clampd(flame_side_height / 12.0, 0.0, 1.0);
    if (side_factor <= 0.0) return;

    int next[CELLS];
    memcpy(next, fire, sizeof next);

    /* Left side (cols 0..4) curls outward/upward toward left; right side (cols 11..15) toward right */
    for (int side = 0; side < 2; ++side) {
        int dir = (side == 0) ? -1 : 1;
        double crest_wave = sin(curl_phase * 1.35 + side * 2.1);
        double curl_roll = cos(curl_phase * 2.1 - side * 1.4);

        /* Rolling crest tongue along the flank */
        int tongue_base_row = 13 - (int)lround(side_factor * (3.5 + 1.5 * crest_wave));
        tongue_base_row = clampi(tongue_base_row, 7, 14);
        int tongue_reach = 1 + (int)lround(side_factor * (2.2 + 1.3 * fabs(curl_roll)));
        tongue_reach = clampi(tongue_reach, 1, 4);

        for (int step = 0; step <= tongue_reach; ++step) {
            int col = (side == 0) ? (4 - step) : (11 + step);
            if (col < 0 || col > 15) continue;

            /* Curl arcs slightly upward as it rolls out, then dips at the outer tip */
            double t = (double)step / (double)(tongue_reach > 0 ? tongue_reach : 1);
            double curl_arc = sin(t * 3.141592653589793) * (1.2 + 0.8 * side_factor);
            int row = (int)lround((double)tongue_base_row - curl_arc + t * 1.2);
            row = clampi(row, 4, 14);

            int idx = row * 16 + col;
            if (!is_log(wood[idx])) {
                int heat = 22 - (int)lround(t * 2.5) + (int)lround(0.8 * curl_roll);
                heat = clampi(heat, 19, 23);
                if (next[idx] == 0 || (is_flame(next[idx]) && next[idx] < heat)) {
                    next[idx] = heat;
                }
            }

            /* Secondary crest lick right above the curling tongue */
            if (step < tongue_reach && row > 5 && frand01() < (0.35 + 0.35 * side_factor)) {
                int lick_row = row - 1;
                int lick_col = clampi(col + dir, 0, 15);
                int lidx = lick_row * 16 + lick_col;
                if (!is_log(wood[lidx])) {
                    int lheat = clampi(20 - (step / 2), 19, 21);
                    if (next[lidx] == 0 || (is_flame(next[lidx]) && next[lidx] < lheat)) {
                        next[lidx] = lheat;
                    }
                }
            }
        }
    }

    for (int i = 0; i < 240; ++i) {
        if ((fire[i] == 0 || is_flame(fire[i])) &&
            (next[i] == 0 || is_flame(next[i]))) {
            fire[i] = next[i];
        }
    }
}

static void crown_shape(double phase_delta) {
    crown_phase = fmod(crown_phase + phase_delta, 6.283185307179586);
    double h_factor = clampd(flame_height / 12.0, 0.0, 1.0);
    double side_factor = clampd(flame_side_height / 12.0, 0.0, 1.0);

    for (int col = 0; col < 16; ++col) {
        double wave = sin(crown_phase + col * 0.45) * 1.25;
        double ripple = cos(crown_phase * 0.7 - col * 0.3) * 0.65;
        double arch = semicircle_profile(col);
        double edge_dist = fabs(col - 7.5);
        double side_scale = (edge_dist > 4.5)
            ? clampd(0.25 + 0.75 * side_factor, 0.25, 1.0)
            : 1.0;

        /* Semi-circle dome top row: highest (lowest row index) at center, curving down along arch */
        double dome_height_rows = (1.0 + h_factor * 13.0) * arch * side_scale;
        double base_top = 14.0 - dome_height_rows;
        int top_row = (int)lround(base_top - wave - ripple);
        top_row = clampi(top_row, 0, 14);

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

static void seed_side_flames(double phase_delta) {
    side_phase = fmod(side_phase + phase_delta, 6.283185307179586);
    double side_factor = clampd(flame_side_height / 12.0, 0.0, 1.0);
    if (side_factor <= 0.0) return;

    static const int side_cols[6] = {0, 1, 2, 13, 14, 15};

    for (int s = 0; s < 6; ++s) {
        int col = side_cols[s];
        bool is_left = (col <= 2);
        double bounce_wave = fabs(sin(side_phase * 1.15 + col * 0.95 + (is_left ? 0.0 : 1.4)));
        double secondary_hop = 0.5 + 0.5 * cos(side_phase * 2.2 - col * 0.75);
        double max_lift = 0.4 + side_factor * 3.0;
        double tip_exact = 14.3 - bounce_wave * max_lift - secondary_hop * 0.7 * side_factor;
        int min_tip_row = 14 - (int)lround(side_factor * 4.5);
        int tip_row = clampi((int)lround(tip_exact), min_tip_row, 14);

        for (int row = 14; row >= tip_row; --row) {
            int idx = row * 16 + col;
            if (is_log(wood[idx])) continue;

            double span = (14 > tip_row) ? (double)(14 - row) / (double)(14 - tip_row) : 1.0;
            double seed_prob = (0.35 + 0.45 * side_factor * bounce_wave) * (1.0 - span * 0.25);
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
    double side_factor = side_scale / 12.0;

    for (int col = 0; col < 16; ++col) {
        int dmin;
        if (col == 0 || col == 15) dmin = rnd(11, 13);
        else if (col == 1 || col == 14) dmin = rnd(10, 12);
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

        double arch = semicircle_profile(col);
        double col_mult = (col <= 2 || col >= 13)
            ? (double)h_scale * side_factor * arch
            : (double)h_scale * (0.35 + 0.65 * arch);
        count = (count * (int)lround(col_mult)) / 10;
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

static bool has_flank_crest(void) {
    int crest_count = 0;

    for (int col = 0; col <= 3; ++col) {
        for (int row = 4; row <= 10; ++row) {
            int v = fire[row * 16 + col];
            if (is_flame(v) && v >= 20) {
                ++crest_count;
                break;
            }
        }
    }

    for (int col = 12; col <= 15; ++col) {
        for (int row = 4; row <= 10; ++row) {
            int v = fire[row * 16 + col];
            if (is_flame(v) && v >= 20) {
                ++crest_count;
                break;
            }
        }
    }

    return crest_count >= 2;
}

static void step_fire_once(double speed_val) {
    int passes = clampi((int)lround(speed_val), 1, 64);
    double candle_delta = 0.14 * speed_val;
    double crown_delta  = 0.14 * speed_val;
    double side_step    = (0.46 * speed_val) / (double)passes;

    for (int p = 0; p < passes; ++p) {
        add_flame_sources();
        seed_side_flames(side_step);
        do_fire();
    }
    candle_sway(candle_delta);
    edge_crests_and_curls(crown_delta * 1.15);
    crown_shape(crown_delta);
    restore_wood();
}

/* 1) Fire physics: advances at full effective flame speed, skipping frames until a flank crest forms. */
static void update_fire_physics(double speed_val) {
    if (speed_val <= 0.0) return;

    memcpy(prev_fire, fire, sizeof prev_fire);

    const int max_seek_steps = 48;
    for (int step = 0; step < max_seek_steps; ++step) {
        step_fire_once(speed_val);
        if (has_flank_crest()) {
            fire_interp_t = 1.0;
            break;
        }
    }
}

/* 3) Other effects: continue updating normally at 15 FPS. */
static void update_other_effects(void) {
    double mult = flame_speed_multiplier < 0.0 ? 0.0 : flame_speed_multiplier;
    fire_bounce_phase = fmod(fire_bounce_phase + 0.55 * mult, 6.283185307179586);
    update_rolling_l_flames();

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
    (void)fire_skip_counter;
    update_fire_physics(get_effective_flame_speed());
    update_other_effects();
}

static int get_fire_uniform_bounce_dy(void) {
    if (fire_uniform_bounce == 0.0) return 0;
    return (int)lround(sin(fire_bounce_phase) * fire_uniform_bounce);
}

static int get_fire_bounce_dy(int col) {
    int uniform_dy = get_fire_uniform_bounce_dy();
    if (fire_bounce <= 0.0) return uniform_dy;
    double wave = sin(fire_bounce_phase + col * 0.42);
    double hop = wave >= 0.0 ? pow(wave, 0.75) : -pow(-wave, 0.85) * 0.5;
    return uniform_dy + (int)lround(hop * fire_bounce);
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

/* Stamp each 3x2 upside-down "L" lick strictly where active fire exists so it stays attached. */
static void stage_rolling_l_flames(const int col_dy[16], int scale, int top, int left) {
    for (int i = 0; i < MAX_L_FLAMES; ++i) {
        const RollingLFlame *f = &l_flames[i];
        int top_row = (int)lround(f->base_row + sin(f->phase) * f->amp);
        int left_col = (int)lround(f->x);

        for (int dr = 0; dr < 2; ++dr) {
            int r_cell = top_row + dr;
            if (r_cell < 0 || r_cell >= H) continue;

            for (int dc = 0; dc < 3; ++dc) {
                if (!L_FLAME_SHAPE[dr][dc]) continue;

                int c_cell = (left_col + dc) % W;
                if (c_cell < 0) c_cell += W;

                int draw_row = r_cell + col_dy[c_cell];
                if (draw_row < 0 || draw_row > 14) continue;
                if (is_log(wood[draw_row * W + c_cell])) continue;

                /* Require an active flame at the target cell so licks stay attached to the fire */
                int cell_idx = r_cell * W + c_cell;
                if (!is_flame(fire[cell_idx]) && !is_flame(prev_fire[cell_idx])) {
                    continue;
                }

                int r, g, b;
                flame_rgb(f->heat_id, draw_row, c_cell, &r, &g, &b);
                stage_pixel(draw_row, c_cell, scale, r, g, b, top, left);
            }
        }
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

    /* Render interpolated flame pixels at 15 FPS with bounce offset across all 16 columns. */
    int col_dy[16];
    for (int col = 0; col < 16; ++col) {
        col_dy[col] = get_fire_bounce_dy(col);
    }

    for (int row = 0; row < 15; ++row) {
        for (int col = 0; col < 16; ++col) {
            int dy = col_dy[col];
            int draw_row = row + dy;
            if (draw_row < 0 || draw_row > 14) continue;
            if (is_log(wood[draw_row * 16 + col])) continue;

            int idx = row * 16 + col;
            int prev_id = prev_fire[idx];
            int curr_id = fire[idx];
            if (!is_flame(prev_id) && !is_flame(curr_id)) continue;

            int r, g, b;
            sample_interpolated_flame_rgb(prev_id, curr_id, row, col,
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
        int lift_top = clampi(base_row + dy + 1, 0, base_row);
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

    /* Stamp rolling 3x2 upside-down "L" flame licks attached to active fire */
    stage_rolling_l_flames(col_dy, scale, top, left);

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
    (void)arg;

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

    srand((unsigned int)time(NULL));

    while (running) {

        while (running &&
               SDL_GetQueuedAudioSize(audio_device) > (BUFFER_SIZE * 4)) {
            SDL_Delay(5);
        }

        if (!running)
            break;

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

    SDL_ClearQueuedAudio(audio_device);
    SDL_CloseAudioDevice(audio_device);
    SDL_QuitSubSystem(SDL_INIT_AUDIO);

    return 0;
}

void *loop_one(void *arg) {
    (void)arg;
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
    init_rolling_l_flames();
    restore_wood();
    memcpy(prev_fire, fire, sizeof prev_fire);

    bool loop_running = true;
    bool force_full = true;
    const struct timespec frame_delay = {0, 1000000000L / FPS};

    while (loop_running) {
        int key;
        while ((key = getch()) != ERR) {
            if (key == 'q' || key == 'Q' || key == 27) {
                loop_running = false;
                running = 0;
                break;
            }
            if (key == KEY_RESIZE) {
                clear();
                force_full = true;
            }
        }
        if (!loop_running) break;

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
    pthread_t thread1, thread2;

    pthread_create(&thread1, NULL, loop_one, NULL);
    pthread_create(&thread2, NULL, loop_two, NULL);

    pthread_join(thread1, NULL);
    pthread_join(thread2, NULL);

    return 0;
}
