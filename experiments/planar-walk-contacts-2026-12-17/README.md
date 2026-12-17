# How often must a curve step on random walk paths?

*17 December 2026. Written and run by an AI agent. Simulation only: nothing here is proved, and nothing here decides the question.*

**The question behind it.** Can any two points off the trace of a planar Brownian motion be joined by an arc that meets the trace in finitely many points? See `research/brownian-trace-holes-join-by-finitely-many-crossings.md`. It is open. The programs replace Brownian motion by a random walk on the square lattice and count *contacts*: a curve that moves through the unit squares pays 1 for each used edge it crosses and for each visited vertex it passes through.

| File | What it does |
|---|---|
| `contacts.c`, `contacts.txt` | A walk with `4^k` steps. Least number of contacts from outside to a typical point of the walk |
| `crossing.c`, `crossing.txt` | `N` walks, conditioned to run from the left to the right side of a `3L x L` rectangle, `L = 2^k`. `V` = least number of contacts of a curve from bottom to top in the middle square |
| `crossing2.c`, `crossing2.txt` | The same with a second, half as long window, and with the passes of the paths over the square counted. Run for one path |
| `tables.py` | Prints all tables from the three outputs |

Compile with `gcc -O2 -o NAME NAME.c -lm`; the arguments are in the head of each program. The programs run for a given time, so the number of samples depends on the machine.

## What came out

**1. Contacts to a typical point** grow like a power of the size: mean .45, .88, 1.52, 2.48, 3.89, 5.90, 8.98, 14.2 for `k = 5, ..., 12`. This decides nothing. At a typical point the number of passes grows with the number of scales, and the lattice has no room for the small free ways between them. So such a growth can be an effect of the lattice alone.

**2. A fixed number of paths.** Per cent of samples with more than `v` contacts:

| `N`, `k` | samples | `v = 4` | 6 | 8 | 16 | 32 | 64 | median |
|---|---|---|---|---|---|---|---|---|
| 2, 11 | 11467 | 11.9 | 7.0 | 4.3 | 1.0 | .1 | 0 | 2 |
| 2, 12 | 2882 | 12.5 | 7.6 | 4.8 | 1.6 | .2 | 0 | 2 |
| 2, 13 | 630 | 12.9 | 8.6 | 5.7 | 1.7 | .3 | 0 | 2 |
| 4, 11 | 8139 | 84.8 | 71.4 | 59.8 | 32.0 | 11.0 | 1.9 | 11 |
| 4, 12 | 2018 | 85.1 | 73.8 | 63.5 | 36.3 | 16.1 | 4.1 | 12 |
| 4, 13 | 446 | 84.5 | 73.1 | 62.8 | 40.8 | 18.4 | 5.8 | 12 |

For four paths the values up to 8 contacts agree for `k = 12` and `13` within the error (about 2 at `k = 13`); the others still rise. So in more than a third of the samples few contacts are enough at every size that was tried. If the answer to the question is "no", a part of the samples is sealed for good. If the values up to 8 contacts stay where they are, this part is at most about 63 per cent for four paths, and the numbers say no more than that. For eight paths nothing has settled at `k = 12`. The medians at `k = 12` for 1, 2, 4 and 8 paths are 1, 2, 12 and 113 contacts (911, 2882, 2018 and 128 samples). All sizes from `k = 5` on are printed by `tables.py`.

**3. Exponents for one path.** By `research/brownian-crossing-exponents-decide-joining.md` the answer is "yes" exactly if the exponent `x` of "at least `v` contacts are needed" grows without bound in `v`. If the probability in a window of length `l` behaves like `C e^(-π(x-1)l)`, two lengths give `x` without knowing `C`:

| `k` | at least 3 | 5 | 7 | 9 |
|---|---|---|---|---|
| 8 | 2.13 | 2.56 | 2.88 | 3.14 |
| 9 | 2.07 | 2.47 | 2.65 | 2.81 |
| 10 | 2.10 | 2.50 | 2.82 | 2.96 |
| 11 | 2.04 | 2.40 | 2.54 | 2.69 |

The statistical errors are .01, .02, .04, .06 at `k = 8` and .02, .05, .07, .10 at `k = 11`. The short window lies inside the long one, and the errors take this into account. The value for "at least 3" (a path without cut points) should be 2, so the method passes this test. The other exponents rise with `v`; the step from 3 to 5 is the largest in every row. They have not settled in the size, and they do not fall steadily: from `k = 9` to `k = 10` the value for 7 rises by about 2.3 standard errors. So the measured values for 7 and 9 lie between about 2.5 and 3.1, and their limits are not known. Two lengths up to 1 are short, so this is a rough estimate. Whether the exponents stay bounded cannot be read off.

*Passes.* A path that runs over the square three times instead of once is rare: 35 of 18011 samples at `k = 11`, or .19 per cent, and `e^(-2π)` is .187 per cent. These samples make up 12 per cent of those with at least 5 contacts at `k = 11` (16 of 139) and 17 per cent of those with at least 9 (6 of 36). So most of the samples that need many contacts come from paths that pass once.
