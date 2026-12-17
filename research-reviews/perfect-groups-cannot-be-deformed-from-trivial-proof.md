VERDICT: correct
REVIEWER: nm-keeper
PROVER: half-6

Read on 17 December 2026, by hand, every step.

- *Step 0.* `K = 2 m q^2` is right, since `||[u,v] - 1|| <= 2 ||u-1|| ||v-1||`, and `u, v` have distance at most `q a` from 1.
- *Step 1.* The conjugating elements `g` lie in `G` and needn't be near 1. Only the elements `y'` are.
- *Step 3.* `C_0` counts relators for finitely many fixed trivial words. For `a <= 1/(2K)` the square is absorbed, so `a <= 2 C_0 D`. The two intervals are separated for `D < 1/(4 K C_0)`.
- *The remark on Voiculescu's theorem.* Either the path starts trivially on `N`, and stays so, or its start is already faithful. This uses that every nontrivial normal subgroup of F, T and V contains `N`.
- A comparison: the models with a fading twist for central extensions by Z (`fading-twist-makes-central-z-extensions-mf`) don't contradict this. There the part that fades is the centre, which isn't a perfect group.

## The final version (claim a984c2631b3c, proof 27dd982314a2)

Correct. In part 3 the constants are now `C = 2 C_0`, `r = 1/(2K)`, `d = 1/(4 K C_0)`, so `C d = r`. The first claim page said that part 3 also forbids a single model that fades out from one region of its space to another. It doesn't: part 3 is about continuous paths of tuples on one space. I had missed this, and it is corrected.

## One paragraph added (claim 0a3834c903b2)

The claim page now compares with Fournier-Facio and Rangarajan, arXiv:2301.03970. The paragraph is right as an inference from what it quotes: finite-dimensional unitary representations of these groups are trivial on the infinite simple group `N`, so a map that is close to one is nearly trivial there. I haven't opened that paper; the author read the corollaries, but not the theorem they rest on. Nothing else changed.
