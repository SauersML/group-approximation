---
rg: 2
id: separation-is-bought-at-a-fixed-price-proof
kind: route
title: Mix with the trivial representation and take tensor powers for the curve, a sign rule for the lower bound, and one inequality about an involution for the upper bound
target: separation-is-bought-at-a-fixed-price
requires:
  - central-powers-are-imitated-no-better-than-at-random
  - imitation-by-matrices-is-perfect-or-guessing
  - powers-amplify-the-error-of-matrix-imitation
  - brin-2v-trivial-maps-to-matrix-ideal-quotients
---
`tr` and `tau` are normalized traces, `|x|^2 = tau(x*x)`. For unitary `x, y`: `|x - y|^2 = 2 - 2 Re tau(x* y)`. All maps `u` have `u_1 = 1`. [P] is the proof of `powers-amplify-the-error-of-matrix-imitation`, [Q] the second proof of part 1 of `imitation-by-matrices-is-perfect-or-guessing`, [C] the proof of `central-powers-are-imitated-no-better-than-at-random`.

## Part 1

*Mixing.* Let `u, v` be maps on `F` of sizes `m, n`, and let `a, b >= 0` be integers, not both 0. The direct sum of `an` copies of `u` and `bm` copies of `v` has weights `p = a/(a+b)` and `1 - p` for the two parts. All its squared errors, and its squared separation, are the averages of those of `u` and `v` with these weights. So `Phi_F(px + (1-p)y) >= p Phi_F(x) + (1-p) Phi_F(y)` for rational `p`. As `Phi_F` is non-decreasing and bounded by 4, it is concave on `[0, infinity)`. The map with `u_w = -1` and all other matrices 1 has `s = 2` and `e <= 2`, so `Phi_F(4) = 4`; if `Phi_F(x) >= 2` for all `x > 0`, then by concavity `Phi_F(x) > 2` for all `x > 0`.

*Upper bound.* Let `k = k_F(w)` be finite. If `e(u)^2 <= x`, then `s(u)^2 <= k^2 e(u)^2 <= k^2 x`; if `e(u) = 0`, then `s(u) = 0`.

*Lower bound.* Let `u` be a map with `s(u) > 0`, and `y = s(u)^2`, `z = e(u)^2`. Let `0 < p <= 1/2` be rational and `N >= 1`. Let `T` be the direct sum of the trivial map (all matrices 1) with weight `1 - p`, of `u` with weight `p/2`, and of the complex conjugate of `u` with weight `p/2`. Let `V` be the `N`-th tensor power of `T`. For `g, h, gh` in `F` let `X = u_(gh)* u_g u_h` and `d = |X - 1|`. The corresponding product for `T` has the trace `1 - p + p Re tr X = 1 - p d^2/2`, a number in `[0,1]` as `d <= 2`. For `V` it is the `N`-th power of this. So

`|V_g V_h - V_(gh)|^2 = 2 - 2(1 - p d^2/2)^N <= 2 - 2(1 - p z/2)^N`, and in the same way `|V_w - 1|^2 = 2 - 2(1 - p y/2)^N`.

Let `0 < x < 2`. If `z > 0`, let `N` be the largest number with `(1 - pz/2)^N >= 1 - x/2`; it exists for small `p`. Then `e(V)^2 <= x`. For `p -> 0` we have `N p z/2 -> -log(1 - x/2)`, so `(1 - py/2)^N -> (1 - x/2)^(y/z)`. So `Phi_F(x) >= 2 - 2(1 - x/2)^(y/z)`. If `z = 0`, let `N -> infinity` for a fixed `p`: `Phi_F(x) >= 2`. Now let `y/z = s(u)^2/e(u)^2` tend to `k^2`. This is the lower bound for `x < 2`; for `x = 2` use that `Phi_F` is non-decreasing.

*The value at 2.* Part 2 gives, for every `F`, maps with `s(u) = 2` and squared errors as near to 2 as we like, or smaller. So `Phi_F(x) = 4` for `x > 2`. A concave function is continuous inside its interval, so `Phi_F(2) = 4`. If `k` is infinite, then `Phi_F(y) >= 2` for all `y > 0`, and concavity between `y` and 2, for `y -> 0`, gives `Phi_F(x) >= 2(1 - x/2) + 4x/2 = 2 + x`.

*One gap gives the price.* Suppose that every `u` with `s(u) >= 1` has `e(u) >= eta > 0`. As `Phi_F(2) = 4`, `eta^2 <= 2`. For `0 < x < eta^2` we have `Phi_F(x) <= 1`, so `k` is finite and `(1 - x/2)^(k^2) >= 1/2` by the lower bound. As `-log(1 - x/2) >= x/2`, this gives `k^2 <= 2 log(2)/x`. Let `x` tend to `eta^2`. If `eta` is the largest such number, there are `u` with `s(u) >= 1` and `e(u)` as near to `eta` as we like, so `k >= 1/eta`.

*Dead elements.* If `w` is not dead, there is a homomorphism `rho` from `G` to the unitary group of a tracial ultraproduct of matrix algebras with `rho(w)` not 1. (An algebra that embeds in an ultrapower of the hyperfinite II_1 factor embeds in such an ultraproduct.) Unitary elements of an ultraproduct are classes of families of unitary matrices. So for every `F` there are maps `u` with `s(u)` near `|rho(w) - 1| > 0` and `e(u)` as small as we like, and `k_F(w)` is infinite. Conversely let `k_F(w)` be infinite for all `F`. By the lower bound there are, for every `F` and `j >= 1`, maps `u` on `F` with `e(u)^2 <= 1/j` and `s(u)^2 >= 1`. Their classes in the tracial ultraproduct over the pairs `(F, j)` give a homomorphism that does not map `w` to 1. As every matrix algebra lies in the hyperfinite II_1 factor, this ultraproduct embeds in an ultrapower of that factor. So `w` is not dead.

*A consequence, used in parts 3 and 4.* (*) Let `q >= 1`, and suppose that every map `u` from `G` to the unitary group of a tracial ultraproduct of matrix algebras, with `u_1 = 1` and all errors at most `D`, satisfies `|u_w - 1| <= qD`, for all `D > 0`. Then `k(w) <= q`. For let `k(w) > r > q`. Let `x` be in `(0,2)`. As `k_F(w) > r`, the lower bound gives for every `F` a map `u` on `F` with `e(u)^2 <= x` and `s(u)^2 >= 2 - 2(1 - x/2)^(r^2)`. The ultraproduct over all `F` gives a map on `G` with errors at most `x^(1/2)` and `|u_w - 1|^2 >= 2 - 2(1 - x/2)^(r^2)`. For small `x` this is more than `q^2 x`, a contradiction.

## Part 2

In both constructions we name unitary matrices of even size `n`, some of them random, and let `n -> infinity`. Limits of traces are meant in probability; so for a finite set `F` one choice of the matrices serves all products. Independent random unitary matrices (Haar measure) and independent random involutions of trace 0 (conjugates of a fixed one by Haar unitaries) are free in the limit: the trace of a product of factors that belong in turn to different ones of them and have trace 0 tends to 0.

*Every `w`.* Let `u_1 = 1`, `u_w = -1`, and let the other `u_g` be independent Haar unitaries. Let `gh = l`. If `g` or `h` is 1, the error is 0. Otherwise `l` is different from `g` and `h`.
- If none of `g, h, l` is 1 or `w`, then `tr(u_l* u_g u_h) -> 0`, as `u_l` is independent of `u_g` and `u_h`.
- If one or more of them are 1 or `w`, then up to a sign one of these is left: a Haar unitary, a product of two independent ones or of one and the inverse of another, or the square of one, with trace tending to 0; or `g = h = w`, `l = 1`, with error 0. (Two inverse factors cannot meet, since `l` is not `g` or `h`.)

So all squared errors tend to 2 or 0, `s(u) = 2`, and `k_F(w) >= 2/sqrt(2)`.

*The sign rule.* Suppose that `w^a` is never conjugate to `w^b` with `a + b` odd. (If `w` has order `2m`, and `w^a` and `w^b` are conjugate, then they have the same order, so `a` and `b` have the same greatest common divisor with `2m`, and both are even or both are odd.) Let `H` be the group generated by `w`. If `w^a g w^b = w^(a') g w^(b')`, then `w^(a-a')` is conjugate to `w^(b'-b)`, so `a + b` and `a' + b'` are both even or both odd. So for every double coset `HgH` and its chosen element `g` there is a well-defined sign `(-1)^(a+b)` of `w^a g w^b`. We define unitary matrices `v_y`, `y` in `G`:
- `v_(w^a) = (-1)^a`.
- If `HgH` does not contain `g^(-1)`, choose `g` in one of `HgH` and `Hg^(-1)H`, let `v_g` be a Haar unitary, and `v_(w^a g w^b) = (-1)^(a+b) v_g`, `v_(w^a g^(-1) w^b) = (-1)^(a+b) v_g*`.
- If `g^(-1) = w^i g w^j`, let `v_g` be a random involution of trace 0 if `i + j` is even, and `sqrt(-1)` times one if `i + j` is odd, and `v_(w^a g w^b) = (-1)^(a+b) v_g`. So `v_(g^(-1)) = v_g*`.

The random matrices for different sets `HgH + Hg^(-1)H` are independent. In all cases

`v_(wy) = v_(yw) = -v_y` and `v_(y^(-1)) = v_y*` for all `y` in `G`.

Let `u_y` be the direct sum of a part of weight `1/3`, which is `-1` for `y = w` and `1` for all other `y`, and of `v_y` with weight `2/3`. So `u_1 = 1`, `u_w = -1` and `s(u) = 2`. Let `gh = l`, with `g, h` not 1.
- *First part.* It has error 0 or the squared error `4 * 1/3 = 4/3`; and error 0 if none of `g, h, l` is `w`. If `g = h = w`, the error is 0.
- *Second part.* It has error 0 if one of `g, h, l` is in `H`. For `g = w^a` we have `v_l = (-1)^a v_h`; the same for `h`; and if `l = w^a`, then `h = g^(-1) w^a`, so `v_g v_h = (-1)^a v_g v_g* = v_l`.
- If none of `g, h, l` is in `H`, then up to sign `v_l* v_g v_h` is a product of three factors, each of them one of the random matrices or its inverse. If all three come from the same one, it is, up to a factor of absolute value 1, an odd power of a Haar unitary or an involution of trace 0, and has trace tending to 0. If not, then one of them, `r`, is independent of the two others, and after a cyclic change of order the trace is that of `r` times the product of the two others; as `r` has trace tending to 0, so has this. So the squared error of the second part tends to `2 * 2/3 = 4/3`.

As one of the two parts has error 0 in each case, all squared errors tend to at most `4/3`. So `k_F(w) >= 2/(4/3)^(1/2) = sqrt(3)` for all `F`.

## Part 3

`c` has order 2, so `k(c) >= sqrt(3)` by part 2. Mix the maps of part 2 with the trivial map, with weights `r` and `1 - r`: the squared errors tend to at most `4r/3`, and `s^2 = 4r`. With `r = 3D^2/4` this is a map with errors at most `D` and separation `sqrt(3) D`, in the ultraproduct over the finite sets `F`, for every `D <= 2/sqrt(3)`. (If `r` is irrational, take rational weights that tend to `r`.)

For the upper bound let `u^0` be a map from `G^+` to the unitary group of a tracial ultraproduct of matrix algebras, `u^0_1 = 1`, with all errors at most `D`, and `s = |u^0_c - 1|`. We show `s^2 <= 3D^2`. By (*) this proves `k(c) <= sqrt(3)`.

**An inequality for involutions.** *Let `u` be a map from a group to the unitary group of a finite von Neumann algebra with faithful normal trace `tau`, with `u_1 = 1` and all errors at most `D`, let `c^2 = 1`, and let `a` be any element. Then*

(1) `|u_c - 1|^2 <= D^2 + |u_(ca) - u_a|^2`.

*Proof.* Let `Z = u_(ca) u_a*` and `R = (Z + Z*)/2`, so `R <= 1`. The error of the pair `(c, a)` is `|u_c - Z|`, and that of `(c, ca)` is `|u_c u_(ca) - u_a| = |u_c Z - 1| = |u_c - Z*|`. So `2 - 2 Re tau(u_c* Z) <= D^2` and `2 - 2 Re tau(u_c* Z*) <= D^2`; the average is `2 - 2 Re tau(u_c* R) <= D^2`. Hence

`|u_c - 1|^2 = 2 - 2 Re tau(u_c*) <= D^2 + 2 Re tau(u_c*(R - 1)) <= D^2 + 2 tau(1 - R)`,

as `|tau(xy)| <= ||x|| tau(|y|)` and `1 - R >= 0`. And `2 tau(1 - R) = 2 - 2 Re tau(Z) = |Z - 1|^2 = |u_(ca) - u_a|^2`. QED

**There is an `a` for which the right side is small.** `G^+` contains its finite central powers over `c`, and `c` is dead in it ([C], section 6). [C], section 1, turns `u^0` into a map `u'` from `Gamma'`, the group generated by the central sum of copies of `G^+`, numbered by the integers, and the shift, to the unitary group of a good algebra, with `u'(1) = 1` and all errors at most `D`. There `u^0_c = -1` is assumed; here we keep instead `|u'(c) - 1| = s`, which is also a condition on moments: the maps used there carry `c` to `c`, and in the last step `|D_N(u'(c)) - 1| = |u'(c) - 1|`, as the automorphisms preserve the trace. Let `u` be the composition of `Gamma = G^+ wr Z -> Gamma'` with `u'`, and `c_0` the copy of `c` in room 0.

Let `e = sup_a |u(a) + u(c_0 a)|`, over all `a` in `Gamma`. In [C] the equation `u(c_0) = -1` is used only to bound `e` by `D`. The rest of sections 1 to 3 there gives, without it,

(2) `1 - D^2/2 <= e^2/4`.

(In short: with points at infinity one finds contractions `B(b)` and, as `c_0` is dead, for every `eps > 0` a `b` with `|B(c_0 b) - B(b)| <= eps`. On the other hand `|B(b) + B(c_0 b)| <= e`. So `|B(b)| <= (e + eps)/2`. As `1 - D^2/2 <= Re tau(u(b)* B(b))`, and the same for `c_0 b`, the mean of the two gives `1 - D^2/2 <= (1/2) e (e + eps)/2 + eps`.)

As `|u(a) + u(c_0 a)|^2 + |u(a) - u(c_0 a)|^2 = 4`, (2) says that for every `eps > 0` there is an `a` with `|u(c_0 a) - u(a)|^2 <= 2D^2 + eps`. Use (1) for the map `u'`, the element `c`, and the image of `a` in `Gamma'`: `s^2 <= D^2 + 2D^2 + eps`. So `s^2 <= 3D^2`. QED

## Part 4

`2V` acts on the square `X` of the Cantor set by homeomorphisms that are, on the parts of finite partitions into bricks, the standard affine maps between bricks. `w` has order 2, so `k(w) >= sqrt(3)` by part 2.

*All elements of order 2 with a fixed point are conjugate.* Let `w` be one. Near a fixed point `w` is a standard affine map of bricks, with some scaling factors `2^i, 2^j`. As `w^2 = 1`, `i = j = 0`; such a map that fixes a point is the identity near it. So the set of fixed points is open and closed, and not empty, and the rest `X_1` is not empty. On `X_1` every point has a neighbourhood, open and closed, that is disjoint from its image. By compactness there are finitely many such sets `U_1, ..., U_m` that cover `X_1`, and by induction we find an open and closed set `A` with `X_1` the disjoint union of `A` and `w(A)`: put `A_0` empty and `A_i = A_(i-1) + (U_i - (A_(i-1) + w(A_(i-1))))`. Let `w'` be another such element, with `A'`. Any two non-empty open and closed sets are unions of the same number of disjoint bricks, for some number, since a brick can be cut into two. So there are piecewise standard maps from `A` onto `A'`, called `h`, and from the fixed points of `w` onto those of `w'`. Extend them by `w' h w` on `w(A)`. This is an element of `2V` that conjugates `w` to `w'`.

*The estimate.* Let `u^0` be a map from `2V` to the unitary group of a tracial ultraproduct of matrix algebras, `u^0_1 = 1`, with all errors at most `D`, and `s = |u^0_w - 1|`. If `w' = h w h^(-1)`, then `u^0_(w') u^0_h`, `u^0_(w'h) = u^0_(hw)` and `u^0_h u^0_w` follow each other at distances at most `D`. So `|u^0_(w') - 1| >= s - 2D` for all elements `w'` of order 2 with a fixed point.

`2V` contains `2V^m` for all `m`, where the `m` factors act in disjoint bricks. Compose `u^0` with these inclusions, and use this in step 1 of [P], part 1, in the place of the matrices there. Then steps 1 to 3 give a map `u` from `Gamma = 2V wr Z` to the unitary group of a good algebra, `u(1) = 1`, with all errors at most `D`. Let `w_0` be the copy of `w` in room 0. Every conjugate `w''` of `w_0` in `Gamma` is a copy, in some room, of a conjugate of `w` in `2V`. By the construction `|u(w'') - 1|` is a limit of numbers `|u^0_(w') - 1|`, where `w'` acts in one brick as a conjugate of `w` and is the identity elsewhere. So `|u(w'') - 1| >= s - 2D`.

On the other hand some `w''` is near 1. Every homomorphism from `2V` to the unitary group of an embeddable algebra is trivial (`brin-2v-trivial-maps-to-matrix-ideal-quotients`), so `w_0` is dead in `Gamma`. Let `e` be the supremum of `|u(a) + u(w''a)|` over all `a` in `Gamma` and all conjugates `w''` of `w_0`. The argument for (2) holds with `w_0` in the place of `c_0`. The only change is in section 2 of [C]: `g w_0 b = w'' g b` with `w'' = g w_0 g^(-1)`, and so again `|V_b^x + V_(w_0 b)^x| <= e`. So `1 - D^2/2 <= e^2/4`, and for every `eps > 0` there are `a` and `w''` with `|u(w''a) - u(a)|^2 <= 2D^2 + eps`. By (1), with `w''` for `c`, `|u(w'') - 1|^2 <= 3D^2 + eps`.

So `s <= 2D + sqrt(3) D`, and `k(w) <= 2 + sqrt(3)` by (*). QED
