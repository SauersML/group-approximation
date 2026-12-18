/* memory: under 300 MB; time: "quick" about 10 minutes, "long" about 90 minutes (estimates); one core; no packages, cc and libm
   cc -O3 -march=native -o cold_fv cold_fv.c -lm ;  ./cold_fv quick ;  ./cold_fv long
   Smallest eigenvalues for sizes that are too large for a list of states: W copies of the killed process; a copy that dies is
   replaced by the state of another one, chosen at random.  value = deaths per copy and unit of time.  The error from finite W
   falls like 1/W, so some sizes run with W and 4W.  This is a simulation: statistical errors, no proof.
   corner: plane partitions, each site that can be added or removed changes at rate 1, a step out of the box of side R kills.
           plane: the same for Young diagrams.  Start: empty.
   droplet: neutral flips at rate 1, each flip that would lower the energy kills at rate 1.  Start: the full cube of side L.
            plane: the full square.   Only the states that neutral flips join to the full cube are seen.
   Compare the small sizes with cold_exact and cold_small (corner: "space R x R x R"; droplet: "joined to the full box"). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t s0 = 0x9E3779B97F4A7C15ull, s1 = 0xD1B54A32D192ED03ull;
static inline uint64_t rnd(void) {                       /* xoroshiro128+ */
  uint64_t a = s0, b = s1, r = a + b;
  b ^= a;
  s0 = ((a << 24) | (a >> 40)) ^ b ^ (b << 16);
  s1 = (b << 37) | (b >> 27);
  return r;
}
static inline uint32_t below(uint32_t n) { return (uint32_t)(((rnd() >> 32) * (uint64_t)n) >> 32); }

static int8_t *st;
static int W, len;                                       /* number of copies, bytes per copy */
static double size_sum, size_num;

static void reborn(int w) {
  int u = (int)below((uint32_t)(W - 1));
  if (u >= w) u++;
  memcpy(st + (size_t)w * len, st + (size_t)u * len, len);
}

/* ---- corner: heights with a border: row -1 and column -1 hold R, row A and column B hold 0 ---- */
static int R, A, B, X;
static inline int corner_try(int8_t *h, uint32_t k) {    /* 1 = died */
  uint32_t m = (uint32_t)(2 * A * B);
  if (k >= m) return k == m ? h[A * X + 1] >= 1 : h[X + B] >= 1;
  int up = k & 1;
  k >>= 1;
  int8_t *p = h + ((int)k / B + 1) * X + (int)k % B + 1;
  if (up) {
    if (*p == R) return p == h + X + 1;
    if (*p < p[-X] && *p < p[-1]) ++*p;
  } else if (*p > p[X] && *p > p[1]) --*p;
  return 0;
}

/* ---- droplet: bytes 0, 1 with a border of 0 ---- */
static int L, dim, Y, half;
static inline int drop_try(int8_t *h, uint32_t k) {
  int x, y, z = 0, n;
  int8_t *p;
  if (dim == 3) {
    x = (int)k / (L * L); y = (int)k / L % L; z = (int)k % L;
    p = h + ((x + 1) * Y + y + 1) * Y + z + 1;
    n = p[1] + p[-1] + p[Y] + p[-Y] + p[Y * Y] + p[-Y * Y];
  } else {
    x = (int)k / L; y = (int)k % L;
    p = h + (x + 1) * Y + y + 1;
    n = p[1] + p[-1] + p[Y] + p[-Y];
  }
  if (n == half) { *p ^= 1; return 0; }
  return *p ? n < half : n > half;
}

/* value with blocks: burn-in 'burn', then 20 blocks of length 'tb' (in units of time) */
static double run(int which, uint32_t clocks, double burn, double tb, double *err, double *h1, double *h2) {
  double val[20], mean = 0, var = 0;
  const int chunk = 16;
  size_sum = size_num = 0;
  for (int b = -1; b < 20; b++) {
    double T = b < 0 ? burn : tb;
    uint64_t steps = (uint64_t)(T * W * clocks / chunk) + 1, dead = 0;
    for (uint64_t s = 0; s < steps; s++) {
      int w = (int)below((uint32_t)W);
      int8_t *h = st + (size_t)w * len;
      if (which == 0) { for (int c = 0; c < chunk; c++) if (corner_try(h, below(clocks))) { dead++; reborn(w); } }
      else            { for (int c = 0; c < chunk; c++) if (drop_try(h, below(clocks))) { dead++; reborn(w); } }
    }
    if (b < 0) continue;
    val[b] = (double)dead / ((double)steps * chunk / clocks);
    mean += val[b] / 20;
    for (int w = 0; w < W; w++) {
      double q = 0;
      int8_t *h = st + (size_t)w * len;
      if (which == 0) { for (int i = 1; i <= A; i++) for (int j = 1; j <= B; j++) q += h[i * X + j]; }
      else for (int i = 0; i < len; i++) q += h[i];
      size_sum += q; size_num++;
    }
  }
  *h1 = *h2 = 0;
  for (int b = 0; b < 20; b++) { var += (val[b] - mean) * (val[b] - mean); *(b < 10 ? h1 : h2) += val[b] / 10; }
  *err = sqrt(var / 19 / 20);
  return mean;
}

static double before, sbefore;
static void line(const char *name, int size, double v, double e, double h1, double h2, double full) {
  printf("  %s size %3d copies %5d  value %.5f +- %.5f  size*value %.4f  halves %.5f %.5f  mean volume/box %.3f", name, size, W, v, e, size * v, h1, h2, size_sum / size_num / full);
  if (before > 0 && size != sbefore) printf("  exponent %.3f", -log(v / before) / log(size / sbefore));
  printf("\n");
  fflush(stdout);
  before = v; sbefore = size;
}

static void corner(int space, int r, int copies, double f) {
  double e, a, b;
  R = r; A = r; B = space ? r : 1; X = B + 2; W = copies;
  len = (A + 2) * X;
  st = calloc((size_t)W * len, 1);
  if (!st) { printf("no memory\n"); exit(1); }
  for (int w = 0; w < W; w++) {
    int8_t *h = st + (size_t)w * len;
    for (int j = 0; j < X; j++) h[j] = R;
    for (int i = 0; i < A + 2; i++) h[i * X] = R;
  }
  /* clocks: up and down for each column, then one step out along each of the two floor directions (one in the plane);
     the step out upwards is the clock "up" of the first column */
  double v = run(0, (uint32_t)(2 * A * B + (space ? 2 : 1)), 5.0 * r * r + 50, f * (r * r + 20.0), &e, &a, &b);
  line(space ? "corner space" : "corner plane", r, v, e, a, b, (double)A * B * R);
  free(st);
}

static void droplet(int d, int l, int copies, double f) {
  double e, a, b;
  L = l; dim = d; half = d; Y = L + 2; W = copies;
  len = d == 3 ? Y * Y * Y : Y * Y;
  st = calloc((size_t)W * len, 1);
  if (!st) { printf("no memory\n"); exit(1); }
  for (int w = 0; w < W; w++) {
    int8_t *h = st + (size_t)w * len;
    if (d == 3) { for (int x = 1; x <= L; x++) for (int y = 1; y <= L; y++) for (int z = 1; z <= L; z++) h[(x * Y + y) * Y + z] = 1; }
    else for (int x = 1; x <= L; x++) for (int y = 1; y <= L; y++) h[x * Y + y] = 1;
  }
  double v = run(1, (uint32_t)(d == 3 ? L * L * L : L * L), 5.0 * l * l + 50, f * (l * l + 20.0), &e, &a, &b);
  line(d == 3 ? "droplet space" : "droplet plane", l, v, e, a, b, d == 3 ? (double)L * L * L : (double)L * L);
  free(st);
}

static void fresh(const char *t) { printf("== %s\n", t); before = 0; sbefore = 0; }

int main(int c, char **v) {
  int longer = c > 1 && !strcmp(v[1], "long");
  if (!longer) {
    fresh("corner in the plane, control: exponent must go to 1");
    for (int r = 1; r <= 8; r++) corner(0, r, 2000, 10);
    corner(0, 12, 2000, 3); corner(0, 16, 2000, 3); corner(0, 24, 1000, 2);
    fresh("corner in space");
    for (int r = 1; r <= 5; r++) corner(1, r, 2000, 10);
    corner(1, 6, 1000, 3); corner(1, 8, 1000, 2); corner(1, 12, 1000, 1);
    fresh("droplet in the plane, control: exponent must go to 1");
    for (int l = 2; l <= 6; l++) droplet(2, l, 2000, 5);
    droplet(2, 8, 1000, 3); droplet(2, 12, 1000, 1); droplet(2, 16, 1000, 1);
    fresh("droplet in space");
    for (int l = 2; l <= 5; l++) droplet(3, l, 2000, 4);
    droplet(3, 6, 1000, 2); droplet(3, 8, 1000, 1);
  } else {
    fresh("corner in the plane, control");
    corner(0, 8, 4000, 3); corner(0, 16, 4000, 2); corner(0, 32, 2000, 1); corner(0, 32, 8000, 1); corner(0, 64, 1000, 1);
    fresh("corner in space");
    corner(1, 4, 4000, 10); corner(1, 8, 1000, 2); corner(1, 8, 4000, 2); corner(1, 16, 1000, 1); corner(1, 16, 4000, 1); corner(1, 24, 1000, 1); corner(1, 32, 1000, 1);
    fresh("droplet in the plane, control");
    droplet(2, 4, 4000, 10); droplet(2, 8, 4000, 2); droplet(2, 16, 1000, 1); droplet(2, 16, 4000, 1); droplet(2, 32, 1000, 1);
    fresh("droplet in space");
    droplet(3, 4, 4000, 5); droplet(3, 8, 1000, 1); droplet(3, 8, 4000, 1); droplet(3, 12, 1000, 1); droplet(3, 16, 1000, 1); droplet(3, 20, 500, 1);
  }
  printf("END\n");
  return 0;
}
