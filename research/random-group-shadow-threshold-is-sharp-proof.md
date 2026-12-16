---
rg: 2
id: random-group-shadow-threshold-is-sharp-proof
kind: route
title: Independent blocks of relators give the sharp threshold; cubulation below 1/6 and collapse above 1/2 give the bounds
target: random-group-shadow-threshold-is-sharp
requires: []
---

Call `Q` *dark* if every homomorphism from `Q` to a group in `P` is trivial. A quotient of a dark group is dark. So more relators can only make `Q(l, K)` dark, and `p_l` does not decrease. Also `p_l(0) = 0`, and `p_l(K) → 1` for fixed `l` as `K → ∞`: sooner or later all words occur, among them `a^l`, `a^(l-1) b` and `a^(l-1) b^-1` for basis elements `a, b`, which give `a = b = b^-1`, so `a^2 = 1` and,
with `a^l = 1` and `l` odd, `a = 1`. So `K_l` exists.

**Sharpness.** Split `tK` independent relators into `t` blocks of `K`. If the quotient by all of them is not dark, then neither is the quotient by any one block. The blocks are independent, so `1 - p_l(tK) <= (1 - p_l(K))^t`. With `K = K_l` this gives `p_l(tK_l) >= 1 - 2^-t`. If `tK < K_l`, then `1/2 < 1 - p_l(tK) <= (1 - p_l(K))^t`, so
`p_l(K) < 1 - 2^(-1/t)`. For the last sentence of part 1 take `t` close to `(2m-1)^(εl)`, which tends to infinity.

**Upper bound.** At density `d > 1/2` and for odd `l` the random group is trivial with probability tending to `1` (Gromov; Ollivier, https://arxiv.org/abs/math/0301187). The trivial group is dark. So `d*(l) <= 1/2 + o(1)`.

**Lower bound.** Let `0 < d < 1/6`. With probability tending to `1` the random group at density `d` is infinite and hyperbolic, and acts freely and cocompactly on a CAT(0) cube complex (Ollivier and Wise, Trans. AMS 363 (2011) 4701--4733, Theorem 10.4). By Agol's theorem it is then virtually special, so it is residually finite. An infinite residually finite group has a nontrivial finite quotient, and finite groups are
in `P`. So the group is not dark, and `d*(l) >= 1/6 - o(1)`.

These sources take a random set of relators of the given size. For `d < 1/2`, `K` independent words are pairwise different with probability tending to `1`, up to cyclic permutation and inversion as well, so this makes no difference. For `d > 1/2` a smaller number of different relators, still of density above `1/2`, is enough.
