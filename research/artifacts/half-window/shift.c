/* Rising shapes on a grid of step 1/n in the box [0,M] x [0,N]: column i = [lo_i, hi_i], lo and hi do not fall
   (gaps between columns stand for vertical threads of area 0). Everything is exact: areas are whole numbers of small cells,
   and the largest window and the best shifts are reached at whole-number positions, as the areas are linear in between.
   Grid points in the shape, all four quadrants met:  case 1: (1,1), box 2x2 (proved, control)
   case 2: (1,1),(2,1), box 3x2 (one grid segment)    case 3: (1,1),(2,1),(2,2), box 3x3 (one corner)
   w = largest window, always w < 1/2.   rest = shape without lower left quadrant of the first and upper right one of the last point.
   A: largest |E|/w (hoped for: at most M+N-1)      B: largest rest/w (hoped for: at most r = number of points)
   C: largest rest/seen, seen = best sum over windows z_k - shift, shifts constant across each segment (above 1: shifts fail)
   args: seconds seed n */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define X 48
static int n, M, N, r, G[X][X];
typedef struct { int lo[X], hi[X]; } S;
static unsigned long long s0;
static double ru(void){ s0 ^= s0 << 13; s0 ^= s0 >> 7; s0 ^= s0 << 17; return (double)(s0 >> 12) / 4503599627370496.0; }
static int ov(int a, int b, int c, int d){ int l = a > c ? a : c, h = b < d ? b : d; return h > l ? h - l : 0; }
static int ok(const S *e){
  for (int i = 0; i < M * n; i++) if (e->lo[i] > e->hi[i]) return 0;
  if (e->hi[n-1] <= n || e->lo[n] >= n) return 0;
  if (r > 1 && (e->hi[2*n-1] <= n || e->lo[2*n] >= n)) return 0;
  if (r > 2 && (e->hi[2*n-1] <= 2*n || e->lo[2*n] >= 2*n)) return 0;
  return 1; }
static int table(const S *e){ int w = 0;
  for (int b = 0; b <= (N-1)*n; b++) { int a = 0; for (int i = 0; i < M*n; i++) { a += ov(e->lo[i], e->hi[i], b, b+n);
      if (i >= n) a -= ov(e->lo[i-n], e->hi[i-n], b, b+n);
      if (i >= n-1) { G[i-n+1][b] = a; if (a > w) w = a; } } }
  return w; }
static int area(const S *e){ int a = 0; for (int i = 0; i < M*n; i++) a += e->hi[i] - e->lo[i]; return a; }
static int rest(const S *e){ int a = area(e), x = r > 1 ? 2*n : n, y = r > 2 ? 2*n : n;
  for (int i = 0; i < n; i++) a -= ov(e->lo[i], e->hi[i], 0, n);
  for (int i = x; i < M*n; i++) a -= ov(e->lo[i], e->hi[i], y, N*n);
  return a; }
static int seen(void){ int best = 0;
  if (r == 1) { for (int s = 0; s <= n; s++) for (int t = 0; t <= n; t++) if (G[n-s][n-t] > best) best = G[n-s][n-t]; return best; }
  int g3[X]; if (r == 3) for (int t = 0; t <= n; t++) { g3[t] = 0; for (int s = 0; s <= n; s++) if (G[2*n-s][2*n-t] > g3[t]) g3[t] = G[2*n-s][2*n-t]; }
  for (int s = 0; s <= n; s++) { int g1 = 0, g2 = 0;
    for (int t = 0; t <= n; t++) { if (G[n-s][n-t] > g1) g1 = G[n-s][n-t]; int v = G[2*n-s][n-t] + (r == 3 ? g3[t] : 0); if (v > g2) g2 = v; }
    if (g1 + g2 > best) best = g1 + g2; }
  return best; }
static double val(const S *e, int mode){ int w = table(e); if (2*w >= n*n || !w) return -1;
  if (mode == 0) return (double)area(e) / w; if (mode == 1) return (double)rest(e) / w;
  int s = seen(); return s ? (double)rest(e) / s : -1; }
static void start(S *e){ for (int i = 0; i < M*n; i++) { e->hi[i] = n+1; e->lo[i] = n-1; if (r == 3 && i >= 2*n-1) e->hi[i] = 2*n+1; if (r == 3 && i > 2*n) e->lo[i] = 2*n-1; } }
static void set(int *a, int i, int v){ if (v < 0) v = 0; if (v > N*n) v = N*n;
  if (v > a[i]) { for (int j = i; j < M*n && a[j] < v; j++) a[j] = v; } else for (int j = i; j >= 0 && a[j] > v; j--) a[j] = v; }
int main(int c, char **v){ double sec = atof(v[1]); s0 = 88172645463325252ULL + 7919ULL * atoi(v[2]); n = atoi(v[3]); long tot = 0;
  double wt[3] = {.12, .33, .55};
  for (int cs = 1; cs <= 3; cs++) { r = cs; M = cs > 1 ? 3 : 2; N = cs > 2 ? 3 : 2;
    for (int mode = 0; mode < 3; mode++) { double B = -9; S b; int runs = 6; double lim = sec * wt[cs-1] / 3 / runs;
      for (int k = 0; k < runs; k++) { S e; start(&e); double E = val(&e, mode), T = .1; clock_t t0 = clock();
        for (long it = 0;; it++) { if (!(it & 127)) { double f = (double)(clock() - t0) / CLOCKS_PER_SEC / lim; if (f > 1) break; T = .15 * pow(.004, f); }
          S m = e; int q = 1 + (int)(ru() * 3); for (int z = 0; z < q; z++) { int i = (int)(ru() * M * n), d = 1 + (int)(ru() * ru() * n); if (ru() < .5) d = -d;
            double p = ru(); if (p < .4) set(m.hi, i, m.hi[i] + d); else if (p < .8) set(m.lo, i, m.lo[i] + d); else { set(m.hi, i, m.hi[i] + d); set(m.lo, i, m.lo[i] + d); } }
          if (!ok(&m)) continue; double F = val(&m, mode); tot++; if (F < 0) continue;
          if (F >= E || ru() < exp((F - E) / T)) { e = m; E = F; if (E > B) { B = E; b = e; } } } }
      int w = table(&b); double lm = mode == 0 ? M + N - 1 : mode == 1 ? r : 1;
      printf("case %d %c: best %.6f  bound %.0f  %s   area %d rest %d w %d seen %d of n*n=%d\n", cs, 'A' + mode, B, lm, B > lm + 1e-9 ? "ABOVE" : "ok", area(&b), rest(&b), w, seen(), n*n);
      printf("   lo"); for (int i = 0; i < M*n; i++) printf(" %d", b.lo[i]); printf("\n   hi"); for (int i = 0; i < M*n; i++) printf(" %d", b.hi[i]); printf("\n"); } }
  printf("shapes tested %ld\n", tot); return 0; }
