---
rg: 2
id: heisenberg-groups-have-no-midpoints-for-pairs
kind: claim
title: In a Heisenberg group one cannot give every two points a middle that moves only a little when the points do
distinct_from:
  groups-in-which-every-finite-set-has-a-centre: there all finite sets need a centre with one common constant, and a dimension count excludes nilpotent groups that are not virtually abelian; here only pairs (or only k points, for one k) need a middle, and the dimension count does not apply.
  a-doubled-simplex-is-a-hole-in-a-solvable-group: there midpoints for pairs are excluded by a hole in the asymptotic cone; the cone of a Heisenberg group has no hole and even has continuous midpoints, and the obstruction is one of Lipschitz maps.
---
**Setting.** Let `G` be a finitely generated group with a word metric `d`, and `k >= 2`. A *middle for `k` points* is a map `c: G^k -> G` with a number `K` such that

- `d(c(x,...,x), x) <= K`,
- `d(c(x_1,...,x_k), c(x_(s(1)),...,x_(s(k)))) <= K` for every permutation `s`,
- `d(c(x_1,...,x_k), c(y_1,...,y_k)) <= K max d(x_i,y_i) + K`.

The *Heisenberg group* `H_n(Z)` is `Z^(2n) x Z` with the product `(v,s)(w,t) = (v+w, s+t+B(v,w))`, where `B(v,w) = v_1 w_(n+1) + ... + v_n w_(2n)`. `H_n(R)` is the same with real numbers, and its Carnot-Caratheodory metric comes from a norm on the horizontal plane `R^(2n)`.

**Statement.**

1. `H_n(R)` with a Carnot-Caratheodory metric has no Lipschitz map `m: H_n(R)^k -> H_n(R)` that is symmetric in its arguments and satisfies `m(x,...,x) = x`, for all `n >= 1` and `k >= 2`.
2. A group with a subgroup of finite index that is isomorphic to some `H_n(Z)`, `n >= 1`, has no middle for `k` points, for any `k >= 2`.
3. If `G` has a middle for `k` points and there are coarsely Lipschitz maps `i: H -> G` and `p: G -> H` with `d(p(i(x)),x)` bounded, then `H` has a middle for `k` points. So non-cocompact lattices in `SU(n,1)`, `n >= 2`, have no middle for `k` points, for any `k >= 2`.

**What it says.** In the real Heisenberg group there is an obvious middle of two points `g` and `h`: go half of the way along the one-parameter group from `g` to `h`, that is, `g exp(log(g^(-1)h)/2)`. This is symmetric, it is continuous, and it moves with the group. But it is not stable. If `h` is at distance `R` and moves by one step to the side, the middle moves by about `sqrt(R)`. The theorem says that this cannot be repaired by any other choice, however irregular.

*Why.* Look at a stable middle from infinitely far away, and then with a microscope at a typical pair `(x,y)`. There the map is a homomorphism of `H x H` to `H`. The two factors commute with each other, but `H` is not commutative. So if the middle follows `x` in a nondegenerate way, it cannot follow `y` at all. A conservation law says that whether it follows `x` depends only on `x`, and not on `y`. By symmetry the same is true for `y`. Both together are impossible, so typically the middle follows nobody in a nondegenerate way. Then it has no volume. But for `y` very near to `x` the middle is near to `x`, and so it has to sweep out a full ball.

**What we do not know.** Is there a finitely generated group that has middles for pairs, but no centres for all finite sets with a common constant? The proof here uses that every homomorphism of the Lie algebra of a Heisenberg group that is not injective kills the centre. For all nilpotent groups see `nilpotent-groups-with-stable-midpoints-are-abelian`.

**Known before.** Checked 16 December 2026 (web searches, this repository; the papers were read in part). Middles are the *stable barycenters for `k` points* of Durham, Minsky and Sisto ([arXiv:2009.13647](https://arxiv.org/abs/2009.13647), Definition 6.2), with the first condition added; they exist for mapping class groups. Lipschitz means on metric spaces are studied by Kovalev ([arXiv:2208.03818](https://arxiv.org/abs/2208.03818)). The conservation law is a case of the pullback theorem of Kleiner, Mueller and Xie ([arXiv:2004.09271](https://arxiv.org/abs/2004.09271), Theorem 4.2), who use it for the rigidity of maps between products. For medians of three points, Kim showed that virtually nilpotent groups are coarse median only if they are virtually abelian ([arXiv:2606.02284](https://arxiv.org/abs/2606.02284)). We found no statement on middles of two points in Heisenberg groups.
