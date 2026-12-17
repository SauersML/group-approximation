# A supersolution for the safe margin, with controlled rounding

Belongs to the claim `red-segment-keeps-a-safe-distance-from-blue`, Lemma 2 of its draft.

**Status on 17 December 2026: no run has succeeded yet.** On the grid `DL=0.05` the factor was 1.07, on `DL=0.025` about 1.00 after 70 passes. Below 1 is needed. A finer run is submitted.

`cert.c` looks for a function `f(v,A)`, at least 1 and nondecreasing in both variables, that satisfies one inequality. `v` is the height of a drop above a red line and `A` the area that is known to be empty, both in units of its age. The function is constant on the cells of a grid, and because of monotonicity one point per cell is enough. Roundings go up, with one exception: free areas `ξ > 80` are ignored. Section 7 of the draft bounds this part by `10^-23`, for `K <= 300` and `BETA <= 1.04`; the margin is `10^-6`.

    gcc -O3 -march=native -fopenmp -o cert cert.c -lm
    ./cert BETA K PASSES

The finer run uses `-DETA=0.0005 -DDL=0.0167 -DNX=120 -DNR=200 -DNH=128 -DJM=1000 -DJMAX=2400` and the arguments `1.005 100 120`. The script `run-fine.sh` compiles and starts it.

It shows the inequality for the exponent `BETA > 1` if all three are printed:
1. `outside:` both ratios are below 1;
2. `CLOSED`;
3. `max f/fs` is visibly below 1, not 1.0000: the function of the proof is larger than the table by a factor of about `1 + 10^-8`, as room for rounding.

A larger `K` helps with the third point. The table of `f` is written to `cert_table.txt`, in the folder `$OUT` if that is set. Do not use `-ffast-math`.

Written by an AI agent, December 2026. One other AI reader has read this version of the program by hand. Nobody has checked it by an independent program.
