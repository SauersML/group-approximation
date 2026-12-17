/* cert_window.h at seven cases for which the process was simulated (30 million runs each, l not constant on cells there). */
#include "cert_window.h"
#include <time.h>
int main(void) {
    double par[][6] = {{3, .3, .8, .6, 1, .7}, {5, .05, .9, 1.03, 1.02, .8}, {5, .2, .83, 1.03, 1.02, .72}, {5, .4, .8, 1.0, 1.02, .6},
                       {8, .1, .84, 1.54, 1.02, .75}, {8, .3, .84, 1.54, 1.02, .65}, {12, .2, .78, 1.98, 1.02, .65}};
    double sim[] = {1.3632, 1.5597, 1.4291, 1.2788, 1.4391, 1.3106, 1.3270};
    for (int g = 0; g < 7; g++) {
        double *z = par[g]; setup((int)z[0], z[1]);
        clock_t t0 = clock();
        CERT = 1; double c10 = gain(z[2], z[3], z[4], z[5], 10), c20 = gain(z[2], z[3], z[4], z[5], 20);
        double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
        CERT = 0; double f20 = gain(z[2], z[3], z[4], z[5], 20);
        printf("d %2.0f u %.2f  certified %.5f (10 cells) %.5f (20)  floating - certified %.1e   simulated %.4f   %.3f s\n",
               z[0], z[1], c10, c20, f20 - c20, sim[g], sec);
    }
    return 0;
}
