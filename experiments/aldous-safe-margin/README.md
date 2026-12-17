# A supersolution for the safe margin, with controlled rounding

Belongs to the claim `red-segment-keeps-a-safe-distance-from-blue`, Lemma 2 of its draft.

**Status on 17 December 2026: the run with `run-fine.sh` succeeded** (`CLOSED` after 32 passes, 34 minutes on 8 cores; `max new/old` 0.999987, `max f/fs` 0.3332, outside ratios 0.8708 and 0.9040). The grids `DL=0.05` and `DL=0.025` had failed with 1.07 and 1.00. No independent program has checked the table yet.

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
