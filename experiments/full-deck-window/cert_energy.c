/* Prints what addition-2.md asks for: for every degree and every line of the parameter file, bounds from both sides for rho, Pi, M, Gam and
 * C(u_{j+1}). It uses the functions of cert_run.c as they are, so the arithmetic is the same. It decides nothing and does not compute T_j;
 * the parameter file has at least one line for each j with T_j > 0, and here all its lines are printed.
 *   cert_energy FILE */
#define main cert_run_main
#include "cert_run.c"
#undef main
#define OUT_ 1e-10     /* the printed numbers have 10 decimals; each bound is moved outwards by this much first */
int main(int argc, char **argv) {
    FILE *f = argc == 2 ? fopen(argv[1], "r") : NULL; int d, n; double wide = 0; if (!f) return 2;
    while (fscanf(f, "%d %d", &d, &n) == 2) {
        law(d); printf("d %d lines %d rho %.10f %.10f\n", d, n, rho_ - OUT_, rho_ + OUT_);
        for (int i = 1; i <= n; i++) {
            double z[6]; for (int k = 0; k < 6; k++) if (fscanf(f, "%lf", &z[k]) != 1) return 3;
            curve(d, kapv((int)z[4]), xv((int)z[5]));
            double lo[4] = {Pi_, M_[0], G_[0], Cv(d, i * W, 0)}, up[4] = {Pi_, M_[1], G_[1], Cv(d, i * W, 1)};
            printf("%d %d %d", i - 1, (int)z[4], (int)z[5]);                      /* j, a, b */
            for (int k = 0; k < 4; k++) { printf("  %.10f %.10f", lo[k] - OUT_, up[k] + OUT_); wide = mx(wide, up[k] - lo[k] + 2 * OUT_); }
            printf("\n");
        }
    }
    fclose(f); printf("widest interval %.2e, allowed 1e-5: %s\n", wide, wide < 1e-5 ? "ok" : "TOO WIDE"); return wide < 1e-5 ? 0 : 1;
}
