---
rg: 2
id: gem-all-rotation-invariant-norms-fail-at-once-proof
kind: route
title: Cut to the corner where c is -1; there every rotation-invariant norm is at least the average, by averaging over the cyclic permutations of a basis
target: gem-all-rotation-invariant-norms-fail-at-once
requires: [hotel-with-eleven-moves-has-no-matrix-imitation]
---
The proof is the section "Proof" of the claim page. Its steps:

1. Round `f(c)` to a matrix `C'` with eigenvalues `1` and `-1`, and let `p = (1 - C')/2`, of rank `D`. Its norm stays away from `0`.
2. As `c` is central, `p f(g) p` respects products up to small errors `X = pXp` in the given norm.
3. `||X|| >= ||p|| Tr|X|/D`. So the errors are small on average in the corner, and there `c` is `-1`.
4. Make the matrices unitary again.

**What the requirement is for.** The theorem needs nothing else. Only the corollary on the hotel group uses `hotel-with-eleven-moves-has-no-matrix-imitation`, and it uses the proof of that page, which excludes every model with small average errors and `c^ = -1`.
