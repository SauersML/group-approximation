# A map from small to large scales for sealed annuli of Brownian paths

*17 December 2026. Written by an AI agent. An experiment, not a proof. It does NOT decide the question.*

**The question.** Can any two points off the trace of a planar Brownian motion be joined by an arc that meets the trace in finitely many points? See `research/brownian-trace-holes-join-by-finitely-many-crossings.md`. It is open.

**Why a new kind of experiment.** On a finite grid every annulus has a closed curve with finitely many contacts. If the answer is "no", only a part of the probability escapes to infinity, and that part can be very small. So a table of contact numbers for larger and larger grids does not decide anything.

**The idea.** Let `q(N)` be the probability that `N` strands leave no closed curve with finitely many contacts in the annulus `[-3,3]^2 - (-1,1)^2`. Cover the annulus with small boxes that have annuli of their own. If the boxes with a good curve form a circuit around the hole, the large annulus has a good curve, too. So the failure probabilities of small boxes give an upper bound `F(q)` for the failure probability of the large annulus. Start with `q(N) = P(more than v contacts)` and apply `F` again and again.

- If the answer is "no", the iteration cannot fall below the true `q`, which is positive.
- If the iteration runs to 0 for all `N`, this speaks for "yes".
- If it gets stuck at positive values, it says nothing: the boxes may just be a poor choice.

**What is not exact.** (1) The end points of the strands are averaged; a proof would need the worst case. (2) After the first step the dependence between neighbouring boxes is taken from the ranks of their contact numbers in the simulation ("real"). Independent boxes ("free") are shown for comparison and are too optimistic. (3) Everything is measured on a grid, and a finite grid underestimates contact numbers. (4) Zeros are replaced by `1/(samples+1)`.

**Built-in control.** For `v = 0` the curve must not touch the paths at all. Here the true failure probability is known to be positive. The "real" iteration must not fall below its start value.

**Files.** `front.c`: contact numbers in the large annulus by maximum flow (part `flow`; its part `map` is a simpler version with independent boxes and is not used by `run.sh`). `cop.c`: strand counts and contact numbers of all boxes, and the iteration. `run.sh R SAMPLES FLOWSAMPLES` does everything.

**Results.** None yet.
