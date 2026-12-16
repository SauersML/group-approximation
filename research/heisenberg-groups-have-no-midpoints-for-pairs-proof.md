---
rg: 2
id: heisenberg-groups-have-no-midpoints-for-pairs-proof
kind: route
title: At almost every pair the middle can follow only one of the two points, a conservation law makes this choice independent of the other point, and symmetry makes it impossible
target: heisenberg-groups-have-no-midpoints-for-pairs
requires: []
---
**Notation.** Let `H = H_n(R)`, with Lie algebra `h = V + Z`, `dim V = 2n`, `Z` the centre, of dimension 1, `[V,V] = Z`. The bracket gives a nondegenerate alternating form on `V`. The dilations `delta_r` are `r` on `V` and `r^2` on `Z`. Let `Q = 2n+2`. Let `d` be a Carnot-Caratheodory metric; it is left-invariant and `d(delta_r x, delta_r y) = r d(x,y)`. The Haar measure of a ball of radius `r` is `const r^Q`. Different norms on `V` give metrics that are bi-Lipschitz equivalent. `H^k` with the maximum metric is up to a bi-Lipschitz change a Carnot group with Lie algebra `h_1 + ... + h_k`, `h_i = V_i + Z_i`, and homogeneous dimension `kQ`. Let `vol` be the left-invariant volume form of `H`, and `vol_i` the one of factor number `i`.

*Homomorphisms.* Let `D: h_1 + ... + h_k -> h` be a homomorphism of Lie algebras that commutes with the dilations, and `A_i` its restriction to `h_i`. A nonzero ideal of `h` contains `Z`. So `A_i` is an automorphism or `A_i(Z_i) = 0`.

(1) *If `A_i` is an automorphism, then `A_l = 0` for all `l != i`.* The image of `A_l` commutes with the image of `A_i`, which is `h`. So `A_l(V_l)` lies in `V` and in the centre, so it is 0, and `V_l` generates `h_l`.

(2) *`D^* vol = a_1 vol_1 + ... + a_k vol_k`, where `a_i` is the determinant of `A_i`, and at most one `a_i` is not zero.* If some `A_i` is an automorphism, this follows from (1). If none is, then `D` is 0 on all `Z_i`. The form `vol` has a factor `theta` that is 0 on `V`. `D^* theta` is 0 on `V_i`, since `D(V_i)` lies in `V`, and 0 on `Z_i`. So `D^* vol = 0`, and all `a_i` are 0.

**Part 1.** Let `m: H^k -> H` be Lipschitz and symmetric with `m(x,...,x) = x`. By the theorem of Pansu `m` is differentiable at almost every point `(x_1,...,x_k)`, and the differential is given by a `D` as above. Let `a_i(x_1,...,x_k)` be the numbers from (2). They are bounded measurable functions.

*Step 1: `a_1` depends only on `x_1`.* The pullback theorem of Kleiner, Mueller and Xie ([arXiv:2004.09271](https://arxiv.org/abs/2004.09271), Theorem 4.2) says in our case: if `eta` is a smooth form with compact support on `H^k` of degree `k dim H - dim H - 1`, and every summand of `d eta` has weight at least `(k-1)Q`, then

`integral of m^*vol ^ d eta = 0`.

Here `m^* vol` is formed with the differential `D`, the weight of a form on `V_i` is 1 and on `Z_i` is 2 (they use the opposite sign), and `vol` is closed of weight `Q`. The theorem is stated for maps in the Sobolev space `W^(1,p)` locally, for some `p > kQ`; this contains the Lipschitz maps.

Let `l != 1`, `Y` a left-invariant vector field from `V_l`, `phi` a smooth function with compact support, and

`eta = phi (i_Y vol_l) ^ (product of the vol_r with r != 1, l)`.

The form `i_Y vol_l` is closed, as left-invariant fields preserve the volume, and it has weight `Q - 1`. So `d eta = d phi ^ (i_Y vol_l) ^ ...`, and all its summands have weight at least `1 + (Q-1) + (k-2)Q = (k-1)Q`. The part of `d phi` in the direction of factor `l` gives `Y(phi) vol_l ^ ...` up to sign. The parts in the directions `r != 1, l` give 0. The part in the direction of factor 1 gives a form that has degree 1 in factor 1 and degree `dim H - 1` in factor `l`. Its product with `a_i vol_i` is 0 for every `i`: for `i = 1` the degree in factor 1 is too large, for `i = l` the degree in factor `l`, for other `i` the degree in factor `i`. The product of `Y(phi) vol_l ^ ...` with `a_i vol_i` is 0 for `i != 1`. So we get

`integral of a_1 Y(phi) = 0` for all `phi`.

So the derivative of `a_1` in the direction of `Y` is 0 in the sense of distributions. This holds for all `Y` from `V_l`, so also for their commutators, so for all directions of factor `l`. So `a_1` does not depend on `x_l`, for each `l != 1`.

*Step 2: all `a_i` are zero.* We have `a_1(x_1,...,x_k) = a(x_1)` almost everywhere, for a function `a` on `H`. As `m` is symmetric, `a_2(x_1,...,x_k) = a(x_2)`. By (2) `a(x_1) a(x_2) = 0` almost everywhere. So `a = 0` almost everywhere, and all `a_i = 0` almost everywhere. So for almost all points the differential `D` of `m` is 0 on all `Z_i`.

*Step 3: the contradiction.* For `g = (g_1,...,g_k)` in `H^k` let `F_g(x) = m(g_1 x, ..., g_k x)`, a Lipschitz map from `H` to `H`. For fixed `x` the map `g -> (g_1 x,...,g_k x)` preserves the Haar measure. So by Fubini, for almost all `g`, for almost all `x` the map `m` is differentiable at `(g_1 x,...,g_k x)` with a differential `D` that is 0 on all `Z_i`. Then `F_g` is differentiable at `x`, with the differential `v -> D(v,...,v)`, because left translations are isometries. This differential is 0 on `Z`, so its image has measure 0. By the area formula for Lipschitz maps between Carnot groups (Magnani; Pansu) `F_g(H)` has measure 0.

On the other hand `d(F_g(x), x) = d(m(g_1 x,...,g_k x), m(x,...,x)) <= L max d(g_i x, x)`, which goes to 0 for `g -> 1`, uniformly for `x` in a compact set. Let `B` be a closed Euclidean ball around 0 in `H = R^(2n+1)`. If `g` is close enough to 1, then `F_g` moves the points of `B` so little that the straight homotopy from the identity to `F_g` on the boundary of `B` does not meet a small ball around 0. Then `F_g(B)` contains this small ball, by degree. This contradicts that `F_g(H)` has measure 0.

**Part 2.** Let `G` have a subgroup of finite index isomorphic to `H_n(Z)`, and suppose that `G` has a middle `c` for `k` points. Middles can be carried over by quasi-isometries, as in part 3. So let `G = H_n(Z)`. By Pansu an asymptotic cone of `G` is isometric to `H_n(R)` with a Carnot-Caratheodory metric. If `x_i = [g_(i,l)]`, let `m(x_1,...,x_k) = [c(g_(1,l),...,g_(k,l))]`. This is well defined, Lipschitz with constant `K`, symmetric, and `m(x,...,x) = x`, as additive constants vanish in the cone. This contradicts part 1.

**Part 3.** The map `(x_1,...,x_k) -> p(c(i(x_1),...,i(x_k)))` is a middle for `k` points in `H`. A non-cocompact lattice in `SU(n,1)` is hyperbolic relative to its cusp groups, which contain `H_(n-1)(Z)` or another lattice of `H_(n-1)(R)` with finite index. All lattices of `H_(n-1)(R)` have this group with a Carnot-Caratheodory metric as asymptotic cone, so part 2 holds for them with the same proof. The inclusion of a cusp group is coarsely Lipschitz, and the nearest-point projection to it as well (Drutu and Sapir). QED
