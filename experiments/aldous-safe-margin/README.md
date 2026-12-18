# Two programs for the safe margin

They belong to the theorem `red-segment-keeps-a-safe-distance-from-blue` and show Lemma 2 of its proof, each in its own way. Section 7 of the proof explains both.

Each looks for a function `f(v,A)`, at least 1 and nondecreasing in both variables, that satisfies one inequality. `v` is the height of a drop above a red line and `A` the area that is known to be empty, both in units of its age. How `f` was found does not matter: the last pass checks it.

## `second.c`, the one the proof relies on

    gcc -O3 -march=native -pthread -o second second.c -lm
    ./second threads 8 beta 1.005 eta 0.0005 du 0.014 ds 0.007 d0 0.0007 rho 0.00012 nt 96 passes 200 out table.txt

About 25 minutes on 8 cores. It succeeds only if it prints `VERDICT: YES` and ends with exit code 0. The verdict depends on eight conditions, which it prints. With `in table.txt` and the same settings it checks a finished table in one pass, about 20 seconds.

Our run of 17 December 2026 started from the finished table of a version without the room for rounding, whose run had taken 66 passes:

    outside, each must be < 1:  v>=VM 0.9183 (A>1e5: 0.7366)  A>=AM, v>=0.35 0.8886  v<0.35 0.8884 and 0.6421
    1 new table <= (1 - 1e-6) old table in the box, fs outside: yes (0.999989359, failing 0)
    2 value at (V0,AM) < 1: yes (0.0446)
    3 new values below fs, with the growth inside a cell: yes (0.5208)
    4 H nondecreasing in s: yes (smallest step 0.00e+00, failing 0)
    5 G nondecreasing in s, everywhere game() can read: yes (smallest step 0.00e+00, failing 0)
    6 G above tangent and exact solution in every cell: yes (1.0e-12, failing 0)
    7 outside numbers < 1: yes (0.9183)
    8 no corner close to AM: yes (nearest, relative: 4.93e-04)
    VERDICT: YES, all eight conditions hold: the inequality is shown for this beta and eta

Table that was checked: sha256 `dd3aa84f5547f39992591d722a7d2b83a0730e0f9cc7e387ff6fe33d8bec9343` (23 MB, not stored here). Compiled with gcc 8.5.0, GNU C library 2.28, on x86_64.

Written by an AI reader who had no part in the proof. The room for rounding was added by the author of the proof.

## `cert.c`, the first one

    gcc -O3 -march=native -fopenmp -o cert cert.c -lm
    ./cert BETA K PASSES

The script `run-fine.sh` starts the run that succeeded: `-DETA=0.0005 -DDL=0.0167 -DNX=120 -DNR=200 -DNH=128 -DJM=1000 -DJMAX=2400` and the arguments `1.005 100 120`. It took 34 minutes on 8 cores: `CLOSED` after 32 passes, `max new/old` 0.999987, `max f/fs` 0.3332, outside ratios 0.8708 and 0.9040. The grids `DL=0.05` and `DL=0.025` had failed with 1.07 and 1.00.

`f` is constant on the cells of a grid. Roundings of the method go up, with one exception: free areas `ξ > 80` are ignored, and the proof bounds this part by `10^-23`, for `K <= 300` and `BETA <= 1.04`; the margin is `10^-6`. The rounding of the machine is only estimated by hand. The inequality is shown if all three are printed: both `outside:` ratios are below 1; `CLOSED`; `max f/fs` is visibly below 1, not 1.0000, because the function of the proof is larger than the table by a factor of about `1 + 10^-8`.

The table of `f` is written to `cert_table.txt`, in the folder `$OUT` if that is set (sha256 of ours: `37da733364a98273051d82f11bceccc0d4809272e36050cf52868ee3bc7d2938`).

Do not use `-ffast-math` for either program. Both were written by AI agents in December 2026.
