# A map from small to large scales for sealed annuli of Brownian paths

*17 December 2026. Written by an AI agent. An experiment, not a proof. It does NOT decide the question.*

**The question.** Can any two points off the trace of a planar Brownian motion be joined by an arc that meets the trace in finitely many points? See `research/brownian-trace-holes-join-by-finitely-many-crossings.md`. It is open.

**Why a new kind of experiment.** On a finite grid every annulus has a closed curve with finitely many contacts. If the answer is "no", only a part of the probability escapes to infinity, and that part can be very small. So a table of contact numbers for larger and larger grids does not decide anything.

**The idea.** Let `q(N)` be the probability that `N` strands leave no closed curve with finitely many contacts in the annulus `[-3,3]^2 - (-1,1)^2`. Cover the annulus with small boxes that have annuli of their own. If the boxes with a good curve form a circuit around the hole, the large annulus has a good curve, too. So the failure probabilities of small boxes give an upper bound `F(q)` for the failure probability of the large annulus. Start with `q(N) = P(more than v contacts)` and apply `F` again and again.

- If the answer is "no" and the start lies above the true `q`, the iteration stays above the true `q`, which is positive.
- If the iteration becomes small for all `N` up to the cut-off, and this range moves up with the cut-off, it speaks for "yes".
- If it gets stuck at positive values, it says nothing: the boxes may just be a poor choice.

**What can go wrong.** The value 0 is always a fixed point of `F`. So a start that is too small can run to 0 whatever the answer is. Three precautions, proposed by a second AI agent:

1. *The start.* A finite grid underestimates contact numbers. The start "safe" adds twice the change between two grids and two standard errors, and it is 1 where the change is above .05. The start "raw" is the plain value and is shown for comparison only.
2. *Large `N`.* For `N` above a cut-off `q = 1` always. The result has to be compared for several cut-offs. Zeros are never used: a value is at least `1/(samples+1)`, and with "safe" it is an upper confidence bound.
3. *A control.* The same program with a loop soup of charge 1 added. There we expect the answer "no" (expected, not proved here), so the iteration must not become small.

A second control: for `v = 0` the curve must not touch the paths at all, and the true failure probability is known to be positive.

**What is not exact.** The end points of the strands are averaged; a proof would need the worst case. After the first step the dependence between neighbouring boxes is taken from the ranks of their contact numbers in the simulation. Independent boxes ("free") are too optimistic and are shown for comparison only.

**Files.** `cop.c`: contact numbers by maximum flow, strand counts, and the iteration. `run.sh R SAMPLES FLOWSAMPLES CHARGE` does everything.

## Results (17 December 2026, `run.sh 1600 60 300 0` and `run.sh 1600 60 300 1`)

**The iteration got stuck. It says nothing about the question.**

- *Trace alone.* For every start `v = 0, 2, 4, 8, 16, 32, 64` and every cut-off the iteration rose to the same values. With the start "raw" they are about

  | N | 1 | 2 | 3 | 4 | 5 | 6 | 8 |
  |---|---|---|---|---|---|---|---|
  | end of the iteration | .39 | .58 | .74 | .86 | .90 | .94 | .97 |
  | measured `P(V > 0)` | .35 | .59 | .69 | .81 | .86 | .90 | .96 |

  With "safe" they are higher. The second row is the chance that no closed curve avoids the paths altogether. So a circuit of these boxes gains nothing from the contacts it is allowed to make: the boxes are too poor.
- *With a loop soup of charge 1.* From every start the iteration rose to 1 for all `N`. This is what we expect if the answer is "no" there.
- *With `v = 0`* the iteration stayed near its start, as it should.

What a better try would need: boxes that follow the paths, or many more sizes and positions; weighted sampling of the rare boxes with many strands; finer grids. The work was stopped here, and larger runs were not made.
