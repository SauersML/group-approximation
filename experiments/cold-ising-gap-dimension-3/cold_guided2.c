/* memory: under 300 MB; time: "quick" about 20 minutes, "long" about 60 minutes (estimates); one core; no packages, cc and libm
   cc -O3 -march=native -o cold_guided2 cold_guided2.c -lm ;  ./cold_guided2 quick ;  ./cold_guided2 long
   As cold_fv, but the copies are led by a trial function psi(v) = exp(-g(v)), v = volume, so that they stay where the lowest state lives:
   step to the state D' at rate psi(D')/psi(D); for a step with ratio r < 1 a copy dies at rate 1-r, for r > 1 it is doubled at rate r-1.
   value = (deaths - doublings) per copy and unit of time.  It must not depend on psi (gam), nor on the number of copies W; if it does,
   it can't be used.  In the corner it must also fall when the box grows, and agree with the lists for R <= 5.
   gam = 0 is the unguided process of cold_fv.   g(v) = gam k^(1/3) ((v+k-1)^(2/3) - (k-1)^(2/3)), k = number of corners (1 or 8).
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
static int *vol;
static double *rup, *rdn, cm, gam;                       /* psi(v+1)/psi(v), psi(v-1)/psi(v), and a bound for all rates */
enum { NOTHING = 0, DIES = 1, DOUBLES = 2 };
static inline double uni(void) { return (double)(rnd() >> 11) * 1.1102230246251565e-16 * cm; }   /* in [0, cm) */

static void guide(int most, double k, double g) {
  double *q = malloc((most + 2) * sizeof(double));
  gam = g; cm = 1;
  rup = malloc((most + 1) * sizeof(double)); rdn = malloc((most + 1) * sizeof(double));
  for (int v = 0; v <= most + 1; v++) q[v] = g * cbrt(k) * (pow(v + k - 1, 2.0 / 3) - pow(k - 1, 2.0 / 3));
  for (int v = 0; v <= most; v++) {
    rup[v] = exp(q[v] - q[v + 1]);
    rdn[v] = v ? exp(q[v] - q[v - 1]) : 1;
    if (2 * rdn[v] - 1 > cm) cm = 2 * rdn[v] - 1;
  }
  free(q);
}
/* a step that changes the volume by +1 or -1 is possible: 0 = nothing, 1 = dies, 2 = doubles, 3 = do the step */
static inline int step(int v, int up) {
  double u = uni(), r = up ? rup[v] : rdn[v];
  if (u < r) return 3;
  if (up) return u < 1 ? DIES : NOTHING;
  return u < 2 * r - 1 ? DOUBLES : NOTHING;
}
static inline int leaves(void) { return uni() < 1 ? DIES : NOTHING; }

static void reborn(int w) {
  int u = (int)below((uint32_t)(W - 1));
  if (u >= w) u++;
  memcpy(st + (size_t)w * len, st + (size_t)u * len, len);
  vol[w] = vol[u];
}
static void doubled(int w) {                             /* takes the place of another one */
  int u = (int)below((uint32_t)(W - 1));
  if (u >= w) u++;
  memcpy(st + (size_t)u * len, st + (size_t)w * len, len);
  vol[u] = vol[w];
}

/* ---- corner: heights with a border: row -1 and column -1 hold R, row A and column B hold 0 ---- */
static int R, A, B, X;
static inline int corner_try(int8_t *h, int *v, uint32_t k) {
  uint32_t m = (uint32_t)(2 * A * B);
  if (k >= m) return (k == m ? h[A * X + 1] >= 1 : h[X + B] >= 1) ? leaves() : NOTHING;
  int up = k & 1;
  k >>= 1;
  int8_t *p = h + ((int)k / B + 1) * X + (int)k % B + 1;
  if (up) {
    if (*p == R) return p == h + X + 1 ? leaves() : NOTHING;
    if (*p < p[-X] && *p < p[-1]) {
      int e = step(*v, 1);
      if (e != 3) return e;
      ++*p; ++*v;
    }
  } else if (*p > p[X] && *p > p[1]) {
    int e = step(*v, 0);
    if (e != 3) return e;
    --*p; --*v;
  }
  return NOTHING;
}

/* ---- droplet: bytes 0, 1 with a border of 0 ---- */
static int L, dim, Y, half;
static inline int drop_try(int8_t *h, int *v, uint32_t k) {          /* v = number of missing sites */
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
  if (n == half) {
    int e = step(*v, *p);
    if (e != 3) return e;
    *v += *p ? 1 : -1;
    *p ^= 1;
    return NOTHING;
  }
  return (*p ? n < half : n > half) ? leaves() : NOTHING;
}

/* value with blocks: burn-in 'burn', then 20 blocks of length 'tb' (in units of time) */
static double run(int which, uint32_t clocks, double burn, double tb, double *err, double *h1, double *h2) {
  double val[20], mean = 0, var = 0;
  const int chunk = gam > 0 ? 1 : 16;                    /* several moves in a row would be wrong with doubling: the copy isn't replaced meanwhile */
  size_sum = size_num = 0;
  for (int b = -1; b < 20; b++) {
    double T = b < 0 ? burn : tb;
    uint64_t steps = (uint64_t)(T * W * clocks * cm / chunk) + 1;
    int64_t dead = 0;
    for (uint64_t s = 0; s < steps; s++) {
      int w = (int)below((uint32_t)W);
      int8_t *h = st + (size_t)w * len;
      for (int c = 0; c < chunk; c++) {
        int e = which == 0 ? corner_try(h, vol + w, below(clocks)) : drop_try(h, vol + w, below(clocks));
        if (e == DIES) { dead++; reborn(w); }
        else if (e == DOUBLES) { dead--; doubled(w); }
      }
    }
    if (b < 0) continue;
    val[b] = (double)dead / ((double)steps * chunk / (clocks * cm));
    mean += val[b] / 20;
    for (int w = 0; w < W; w++) { size_sum += vol[w]; size_num++; }
  }
  *h1 = *h2 = 0;
  for (int b = 0; b < 20; b++) { var += (val[b] - mean) * (val[b] - mean); *(b < 10 ? h1 : h2) += val[b] / 10; }
  *err = sqrt(var / 19 / 20);
  return mean;
}

static int wrong;
static double before, sbefore;
static void line(const char *name, int size, double v, double e, double h1, double h2) {
  printf("  %s size %3d gam %.2f copies %5d  value %.5f +- %.5f  size*value %.4f  halves %.5f %.5f  mean volume %.2f", name, size, gam, W, v, e, size * v, h1, h2, size_sum / size_num);
  if (before > 0 && size != sbefore) printf("  exponent %.3f", -log(v / before) / log(size / sbefore));
  printf("\n");
  fflush(stdout);
  before = v; sbefore = size;
  const double corner_exact[5] = {0, 0.6972244, 0.5613851, 0.4962, 0.4583};
  double x = name[0] == 'c' && name[7] == 's' && size <= 4 ? corner_exact[size] : name[0] == 'd' && name[8] == 's' && size == 2 ? 3.5606077 : 0;
  if (x > 0 && fabs(v - x) > 4 * e + 0.003 * x) { wrong++; printf("    NOT the exact value %.4f\n", x); }
}

static void corner(int space, int r, int copies, double f, double g) {
  double e, a, b;
  R = r; A = r; B = space ? r : 1; X = B + 2; W = copies;
  len = (A + 2) * X;
  st = calloc((size_t)W * len, 1); vol = calloc(W, sizeof(int));
  guide(A * B * R, 1, g);
  if (!st) { printf("no memory\n"); exit(1); }
  for (int w = 0; w < W; w++) {
    int8_t *h = st + (size_t)w * len;
    for (int j = 0; j < X; j++) h[j] = R;
    for (int i = 0; i < A + 2; i++) h[i * X] = R;
  }
  /* clocks: up and down for each column, then one step out along each of the two floor directions (one in the plane);
     the step out upwards is the clock "up" of the first column */
  double v = run(0, (uint32_t)(2 * A * B + (space ? 2 : 1)), 5.0 * r * r + 50, f * (r * r + 20.0), &e, &a, &b);
  line(space ? "corner space" : "corner plane", r, v, e, a, b);
  free(st); free(vol); free(rup); free(rdn);
}

static void droplet(int d, int l, int copies, double f, double g) {
  double e, a, b;
  L = l; dim = d; half = d; Y = L + 2; W = copies;
  len = d == 3 ? Y * Y * Y : Y * Y;
  st = calloc((size_t)W * len, 1); vol = calloc(W, sizeof(int));
  guide(d == 3 ? L * L * L : L * L, d == 3 ? 8 : 4, g);
  if (!st) { printf("no memory\n"); exit(1); }
  for (int w = 0; w < W; w++) {
    int8_t *h = st + (size_t)w * len;
    if (d == 3) { for (int x = 1; x <= L; x++) for (int y = 1; y <= L; y++) for (int z = 1; z <= L; z++) h[(x * Y + y) * Y + z] = 1; }
    else for (int x = 1; x <= L; x++) for (int y = 1; y <= L; y++) h[x * Y + y] = 1;
  }
  double v = run(1, (uint32_t)(d == 3 ? L * L * L : L * L), 5.0 * l * l + 50, f * (l * l + 20.0), &e, &a, &b);
  line(d == 3 ? "droplet space" : "droplet plane", l, v, e, a, b);
  free(st); free(vol); free(rup); free(rdn);
}

/* small sizes against the exact values: |value - exact| <= 4 sigma + 0.003 exact */
static void fresh(const char *t) { printf("== %s\n", t); before = 0; sbefore = 0; }

int main(int c, char **v) {
  const char *m = c > 1 ? v[1] : "quick";
  const double gs[4] = {0, 0.4, 0.7, 1.0};
  if (!strcmp(m, "tiny")) {
    for (int k = 0; k < 4; k++) { fresh("corner, exact 0.69722 0.56139 0.49621 0.45833"); for (int r = 1; r <= 4; r++) corner(1, r, 500, 3, gs[k]); }
    for (int k = 0; k < 4; k++) { fresh("droplet, exact for L = 2: 3.56061"); for (int l = 2; l <= 3; l++) droplet(3, l, 500, 2, gs[k]); }
  } else if (!strcmp(m, "quick")) {
    for (int k = 0; k < 4; k++) {
      fresh("corner in space, exact 0.69722 0.56139 0.49621 0.45833");
      for (int r = 1; r <= 5; r++) corner(1, r, 2000, 5, gs[k]);
      if (k) for (int r = 6; r <= 10; r += 2) corner(1, r, 2000, 2, gs[k]);
    }
    for (int k = 0; k < 4; k++) {
      fresh("droplet in space, exact for L = 2: 3.56061");
      for (int l = 2; l <= 6; l++) droplet(3, l, 2000, 2, gs[k]);
    }
  } else {
    for (int k = 1; k < 4; k++) {
      fresh("corner in space");
      corner(1, 5, 8000, 5, gs[k]); corner(1, 8, 2000, 3, gs[k]); corner(1, 8, 8000, 3, gs[k]);
      corner(1, 12, 2000, 2, gs[k]); corner(1, 12, 8000, 2, gs[k]); corner(1, 16, 4000, 1, gs[k]);
      fresh("droplet in space");
      droplet(3, 5, 8000, 2, gs[k]); droplet(3, 6, 8000, 2, gs[k]); droplet(3, 8, 2000, 1, gs[k]); droplet(3, 8, 8000, 1, gs[k]);
    }
  }
  printf(wrong ? "NOT AS WANTED: %d small sizes miss the exact value\n" : "SMALL SIZES AGREE WITH THE EXACT VALUES\n", wrong);
  return 0;
}
