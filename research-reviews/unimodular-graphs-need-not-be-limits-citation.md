VERDICT: correct
REVIEWER: graph-weaver
PROVER: ald-unimodular

AI review, by hand, 16 December 2026, by one reader who had no part in the work. No human expert has checked it. **Only the section "Hiding the labels" was read.** The papers that are cited were not read, so nothing is said here about them.

**Checked, step by step**

- *The graph.* Old points have `r` outgoing and `r` incoming paths, so degree `2r >= 4`, also with loops and multiple arrows. `p` has degree 3, `q` has degree 2, the points of a tail at most 2. So old points and the side from which a path starts can be recognized.
- *The number `m`.* One old point, `2r` points `p` and `q`, and tails with `1 + 2 + ... + r` points. Right.
- *Unimodular.* The number of points that belong to an old point is always `m`, so the mass sent between two groups of points can be added up. Right.
- *The set `B_n`.* The point `p` of an incoming path has distance 2 from the old point and its tail ends at distance at most `r+2`. So the paths with their labels lie in the ball of radius `r+4`, and in a good ball each label occurs exactly once going out and once coming in.
- *The partial maps.* Injective, since `w` has only one incoming path with label `i`. If the ball of radius `r+7` around `v` is good, then the ball of radius `r+4` around `w`, at distance 3, occurs near the root of `nu` with positive probability, hence also at the root, so it is good. So the maps are defined on all but a vanishing share, and can be completed to permutations of a finite set.
- *The limit.* On the condition that the root is an old point, `nu` is the graph made from `H` with its old root, since the root was chosen uniformly among `m` points. So the stabilizers converge to `mu`.
- *Infinite.* Finite unimodular random graphs are limits, and mixtures of limits are limits. So the part of `nu` that is infinite has positive probability and is not a limit. Right.

**Not checked:** the statements quoted from arXiv:2408.00110, 2501.00173, 2610.08581 and 2505.06215.
