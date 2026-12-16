---
rg: 2
id: index-of-surface-group-products-has-a-polygon-price-proof
kind: route
title: "Fill the product of two regular polygons with closed forms and use that the regular polygon encloses the largest area"
target: index-of-surface-group-products-has-a-polygon-price
requires: []
---

**Notation.** `W` is the product of the closed surfaces `S_g` and `S_h`, with a base point `*`. `s` runs through the `2g` generators of `Gamma_g`, `t` through the `2h` generators of `Gamma_h`; they are also loops in the two surfaces, simple and disjoint outside the base point. `|| ||` is the operator norm, `|| ||_2` the Frobenius norm. Let `l` be the largest operator norm and `l_2` the largest Frobenius norm of an error. A matrix, or a function or differential form with values in matrices, is `O_1` if its operator norm is at most `C l` and its Frobenius norm at most `C l_2`, and `O_2` if these are at most `C l^2` and `C l l_2`. Constants `C` depend only on `g`, `h` and on choices made once for `W`, never on `n`. Products of two terms `O_1` are `O_2`. The trace of a product of a term `O_1` and a term `O_2` is at most `C l l_2^2`; we call such numbers *negligible*. We assume that `l` is smaller than a constant.

## 1. The bundle

**Lemma 1.** (a) There is a hermitian bundle `E` over `W` with a unitary connection whose curvature is `O_1`, and an identification of the fibre over `*` with `C^n`, such that the parallel transport backwards along each loop `s`, `t` is `U_s`, `V_t`. (b) Two bundles with connections whose curvatures are smaller than a constant, and with the same transports along the loops `s`, `t`, are isomorphic.

*Proof.* (a) Fix a smooth triangulation of `W` in which `*` is a vertex and all loops `s`, `t` are paths of edges. For each vertex `v` fix a path of edges from `*` to `v`, which runs along `s` or `t` if `v` lies on this loop. Then each oriented edge `(v,w)` gives an element of the fundamental group; fix a word for it in the generators, the inverse word for `(w,v)`, the empty word for all edges of the loop `s` except the last one, and the word `s` for the last one; the same for `t`. Let `u_vw` be the value of the word in the matrices. For a triangle `(v,w,z)` the word of `(v,w)(w,z)(z,v)` is 1 in the group, so it is a product of a bounded number of conjugates of relations. Hence `u_vw u_wz = u_vz + O_1`. Let `f_v` be smooth functions with support in the open star of `v` and `sum f_v^2 = 1`. Let `q(x)` be the matrix with the blocks `f_v(x) f_w(x) u_vw`, a self-adjoint matrix. In the star of a vertex `o` let `T(x) : C^n -> sum of copies of C^n` be the map with the components `f_v(x) u_vo`. Then `T^* T = 1`, `T^* dT = (1/2) d(sum f_v^2) = 0`, and `q = T T^* + O_1` with all derivatives. So for small `l` the spectral projection `p(x)` of `q(x)` for `(1/2, infinity)` is `T T^* + O_1` with all derivatives. Let `E` be its image, with the connection `p d`. In the orthonormal frame `p T (T^* p T)^(-1/2)` the connection form is `T^* dT + O_1 = O_1`, with derivatives, so the curvature is `O_1`. The frames of two neighbouring vertices `v`, `w` differ by `u_vw + O_1`. So the transport backwards along `s` is `U_s + O_1`. Adding to the connection a 1-form `O_1` that is supported near one point of each loop, away from the other loops, we make these transports equal to `U_s` and `V_t`.

(b) Let `E`, `E'` be two such bundles, with curvature at most `d`. The transports along the fixed paths from `*` give unitary maps `r_v : E_v -> E'_v` for all vertices, and because of the equal transports along the generators these are compatible with the transports along the edges up to `C d`. For `x` in `W` let `r(x)` be the sum over `v` of `f_v(x)^2` times the map that goes from `x` to `v` by transport in the star of `v`, then by `r_v`, and back to `x` in `E'`. These maps differ from each other by at most `C d`, so `r(x)` is invertible for small `d`. []

The *index* is `m = integral of ch_2(E) = -(1/(8 pi^2)) integral of Tr(F ^ F)`. By (b) it depends only on the matrices. It is a whole number, because `ch_2 = c_1^2/2 - c_2` and the intersection form of `W` is even.

## 2. Forms on a regular polygon

Let `P` be the regular polygon with `M >= 4` sides of length 1, and `rho = (1/2) cot(pi/M)` the radius of its inscribed circle. Its area is `M rho/2`. The segments from the centre to the corners cut it into `M` triangles. We consider bounded forms that are smooth on each triangle and whose tangential parts agree on the common sides; for these Stokes' theorem holds.

**Lemma 2.** There are such 1-forms `x_1, ..., x_M` on `P` with
- the restriction of `x_k` to the side `k` is the length form `ds`, and to the other sides it is 0;
- `d x_k` is the same form `theta` for all `k`, the constant area form with total 1;
- for all vectors `c_1, ..., c_M` in a Hilbert space, `integral of |sum c_k x_k|^2 <= rho sum |c_k|^2`.

*Proof.* We describe the linear map `c -> X_c = sum c_k x_k` for complex numbers `c_k`. If `sum c_k = 0`, there is a function on the boundary that is linear on each side and grows by `c_k` along the side `k`; normalize it such that the sum of its values at the corners is 0, and extend it to `P` with the value 0 at the centre and linear on each triangle. Let `X_c` be the differential of this function. If all `c_k` are equal to `c`, let `X_c = (c/rho)(x dy - y dx)` in coordinates around the centre. On each side this is `c ds`, since the side has the distance `rho` from the centre, and `d X_c = (2c/rho) dx dy = M c theta`. This gives the first two statements. For the third it suffices to consider complex numbers. The rotations of `P` act on everything, so the parts of `c` that belong to different characters of the cyclic group are orthogonal, and also their forms. For `c_k = 1` for all `k`

    integral of |X_c|^2 = rho^(-2) integral of (x^2 + y^2) = M (rho/4 + 1/(48 rho)) <= M rho,        since rho >= 1/2.

For `c_k = z^(jk)`, `z = e^(2 pi i/M)`, `0 < j < M`, the function has at the beginning of the side `k` the value `z^(jk)/(z^j - 1)`, and in its middle a value with modulus `r_j = (1/2) |cot(pi j/M)| <= rho`. On the triangle over this side it is linear, with derivative of modulus 1 along the side and `r_j/rho` in the direction from the centre to the middle, which is orthogonal to the side. So the integral of `|X_c|^2` is `(M rho/2)(1 + r_j^2/rho^2) <= M rho`. []

## 3. The lower bound

Let `P` and `P'` be the regular polygons with `4g` and `4h` sides, and `rho`, `rho'`, `x_k`, `theta`, `x'_l`, `theta'` as in Section 2. Gluing the sides according to the two relations gives a map `P x P' -> W`; we choose it smooth up to the boundary and with constant speed on the sides. (Each corner of a polygon has an angle below `pi` and can be mapped linearly to its sector at `*`.) Pull back `E` and its connection, and trivialize it by transport along the segments from the corner that begins both relations. In this frame the connection form `A` is `O_1`. So `F = dA + O_2` and `dF = O_2`. Opposite parts of the boundary of `P x P'` are glued by unitary functions; as both connection forms are `O_1`, these functions are constant up to `O_1`, and they transform `F` exactly into `F`. We say that forms which are `O_1` *match* if they are transformed into each other by these functions, up to `O_2`; here one may replace the functions by the constants.

*Fluxes.* Let `c_kl` be the integral of `F` over (side `k`) x (side `l`), `B(y')` the integral over `P x {y'}` for a corner `y'` of `P'`, and `B'(y)` the integral over `{y} x P'` for a corner `y` of `P`. The transport around the boundary of such a cell is `1` minus this integral, up to `O_2` (and up to orientation); on the other hand it is conjugate to the value of a commutator `[U_s, V_t]^(+-1)`, of `R_1` or of `R_2`. So up to `O_2` in norm

    ||c_kl||_2 = ||[U_s, V_t] - 1||_2,    ||B(y')||_2 = ||R_1 - 1||_2,    ||B'(y)||_2 = ||R_2 - 1||_2,        (1)

if the side `k` belongs to `s` and `l` to `t`. As `dF = O_2`, the sum of the integrals of `F` over the boundary of `P x (side l)` is `O_2`. So the difference of `B` at the two ends of the side `l` is, up to sign and `O_2`, the sum of `c_kl` over `k`. In particular the sum of all `c_kl` is `O_2`. The same holds for `B'`. Changing `c_kl`, `B`, `B'` by `O_2` we may assume that these equations are exact.

*A simple form with the same fluxes.* Extend `B` to a function on `P'` that is linear on the sides and on the triangles and has at the centre the average of its values at the corners; the same for `B'` on `P`. Put

    omega = B(y') theta + sum over k, l of c_kl x_k ^ x'_l + B'(y) theta'.

Its fluxes through all cells are those of `F`. By Lemma 2, `d(sum c_kl x_k ^ x'_l) = theta ^ (sum c_kl x'_l) - (sum c_kl x_k) ^ theta'`. The sums over `k` of the `c_kl` add up to 0, so `sum c_kl x'_l` is the differential of a function that is linear on sides and triangles, and by the last paragraph it is `-dB`; in the same way `sum c_kl x_k = dB'`. (The signs are right, since Stokes' theorem holds for `omega` as for `F`.) So `d omega = 0`. The form `omega` is `O_1`, and it matches on the boundary, because its tangential part on (side `k`) x `P'` contains only `ds ^ (sum over l of c_kl x'_l)` and `B'(y) theta'`, with `B'` linear on the side.

**Lemma 3.** `integral of Tr(F ^ F) = integral of Tr(omega ^ omega)` over `P x P'`, up to a negligible number.

*Proof.* We construct a 1-form `b` on `P x P'` that is `O_1`, matches on the boundary, and satisfies `F - omega = db + O_2`. We use two facts for a convex polytope `Q` (a product of two polygons, or of a polygon and a segment, or of two segments, or a polygon). (i) A bounded form on the boundary with bounded differential extends to a form on `Q` with bounds of the same order for the form and its differential: use the radial projection to the boundary and a cut-off near the centre. (ii) Let `f` be a bounded `k`-form on `Q`, `k >= 1`, with bounded differential and tangential part 0 on the boundary; if `k = dim Q`, let its integral be 0. Then `f = d K f + K d f`, where `K f` has tangential part 0 on the boundary, and `K` is an integral operator with a kernel of size at most `C |x - y|^(1 - dim Q)` (Bogovskii; Costabel and McIntosh, Math. Z. 265 (2010)). For a form that is only bounded, extend it by 0, which is allowed because its tangential part is 0, smooth it, and pass to the limit with the bound for the kernel. The kernel has numbers as values, so `K` is bounded in the largest value of any norm on the matrices, with a constant that does not depend on `n`.
Now go through the cells of `W`. On the edges put `b = 0`. On a 2-cell the integral of `F - omega` is `O_2`; subtract a constant form `O_2`, and take `b = K(F - omega)`. Do this for one copy of each cell in the boundary of `P x P'`, and transport it to the other copies by the gluing functions `u` themselves, as `u b u^(-1)`. These functions fit together exactly, so the values of `b` on neighbouring cells agree on their common boundary, and `d(u b u^(-1)) = u (db) u^(-1) + O_2`, because `du` and `b` are `O_1`. On a 3-cell extend `b` from the boundary by (i) to `b_0`. The form `f = F - omega - d b_0` is `O_1`, its differential and its tangential part on the boundary are `O_2`. By (i) we may subtract a form `O_2` with differential `O_2` and make the tangential part 0. By (ii), `f = d K f + O_2`, and we take `b = b_0 + K f`. Do the same in the 4-cell `P x P'`.
Now `Tr(F ^ F) - Tr(omega ^ omega) = Tr((F - omega) ^ (F + omega)) = d Tr(b ^ (F + omega))`, up to negligible terms, as `d(F + omega) = O_2`. The integral is a sum over the boundary parts of `P x P'`. These are glued in pairs with opposite orientation, and since `b`, `F` and `omega` match, their contributions cancel up to negligible terms. []

*The inequality.* Rescale `P'` such that both polygons have the same area `a`. At each point let `|omega|^2` be the sum of `||omega_ij||_2^2` over the six coordinate planes. As `2 |Tr(XY)| <= ||X||_2^2 + ||Y||_2^2`,

    8 pi^2 |m|  <=  integral of |omega|^2  +  negligible terms.

The three parts of `omega` belong to different coordinate planes. For the first one, `|theta|^2 = 1/a^2`, and `||B(y')||_2` is at most the largest value at a corner, because `B(y')` is always an average of the values at the corners. So its integral is at most `a * a * a^(-2) ||R_1 - 1||_2^2`, up to negligible terms, and the third part gives `||R_2 - 1||_2^2`. The integral of the square of the middle part does not change if `P'` is rescaled. By Lemma 2, applied first in `P` and then in `P'`, it is at most

    rho rho' (sum over k, l of ||c_kl||_2^2)  =  4 rho rho' (sum over s, t of ||[U_s, V_t] - 1||_2^2) + negligible terms,

since each generator belongs to two sides. Here `4 rho rho' = cot(pi/4g) cot(pi/4h)`. As `l_2^2 <= Z` and `l = e`, we have proved

    8 pi^2 |m|  <=  ||R_1 - 1||_2^2 + ||R_2 - 1||_2^2 + cot(pi/4g) cot(pi/4h) (sum over s, t of ||U_s V_t - V_t U_s||_2^2) + C e Z.        (2)

Both cotangents are at least 1, so the right side is at most `(cot(pi/4g) cot(pi/4h) + C e) Z`. This is part 1.

## 4. Sharpness

*The regular polygon as a cocycle.* Let `z = e^(2 pi i/4g)`. Let `chi : Gamma_g -> U(1)` be the character with `chi(a_i) = -z^(-2)` and `chi(b_i) = -z^2`, and let `w(a_i) = z^(4i-4)`, `w(b_i) = -z^(4i-1)`. Extend `w` to words by `w(uv) = w(u) + chi(u) w(v)`. Along the relation the steps are, for the `i`-th commutator,

    w(a_i) = z^(4i-4),   chi(a_i) w(b_i) = z^(4i-3),   -chi(b_i) w(a_i) = z^(4i-2),   -w(b_i) = z^(4i-1).

So the relation is mapped to the closed regular `4g`-gon with sides of length 1, which has the area `2g rho`, and `w` is a cocycle on `Gamma_g`. The image `Q` of `chi` is finite. Let `S' -> S_g` be the covering with the group `Q` that belongs to the kernel of `chi`. On the lift `q` in `Q` of the edge `s` let `w'` have the value `q w(s)`. This is a closed cellular 1-cochain on `S'` with complex values, and the integral of the cup product of its real and its imaginary part is the sum of the areas of all lifted polygons, `|Q| 2g rho`. Moreover for every complex number `u`

    sum over q in Q and s of (Re(q w(s) u))^2  =  g |Q| |u|^2,        (3)

because the sum of all `(q w(s))^2` is 0: for `g >= 2` the character `chi^2` is not trivial, and for `g = 1` we have `Q = 1` and `w(a)^2 + w(b)^2 = 1 + i^2 = 0`. Let `h`, `S''`, `Q'`, `w''` be the same for the second surface.

*From real to whole numbers.* The closed cochains on `S'` form a vector space that is defined over the rational numbers. So for each `d > 0` there are a whole number `N_0` and closed cochains `x_1`, `x_2` on `S'` with whole values such that `(x_1 + i x_2)/N_0` differs from `w'` by at most `d`; the same with `y_1`, `y_2` for `w''`, with the same `N_0`. Let `N` be large, and let `S'_N -> S'` be the finite covering that belongs to the kernel of `H_1(S') -> H_1(S'; Z/N)`. A loop in `S'_N` is mapped to a class in `N H_1(S')`. So the pullbacks of `x_1/N` and `x_2/N` have whole periods. On `W_N = S'_N x S''` let

    c = (x_1 x y_1 + x_2 x y_2)/N,

a closed cochain that lives on the 2-cells (edge) x (edge), whose class is integral. There is a line bundle `L` on `W_N` with a connection whose curvature has the integral `2 pi i c`, up to sign, over each 2-cell and whose size is `O(1/N)` everywhere. Let `D` be the degree of the covering `W_N -> W`, and let `E` be the direct image of `L`, a bundle of rank `D` with curvature `O(1/N)`. Let `U_s`, `V_t` be its transports backwards along the loops. Since the integrals of the curvature over the lifts of `S_g x *` and `* x S_h` cut open vanish, both long relations hold exactly. `U_s V_t U_s^(-1) V_t^(-1)` is diagonal with the entries `e^(+-2 pi i c)`, where `c` is taken on the `D` lifts of the cell `s x t`. So `e = O(1/N)` and `Z <= 4 pi^2 sum c^2` over all lifts of all cells `s x t`. By Lemma 1(b) the index of these matrices is for large `N` the integral of `ch_2(E)`, which is the integral of `c^2/2` over `W_N`.

*The two sides.* The numbers `N c / N_0^2` on the lifts are `Re(q w(s) conj(q' w''(t)))` up to `O(d)`, and each pair `(q, q')` occurs `D/(|Q| |Q'|)` times. By (3) with `u = conj(q' w''(t))`, a number of modulus 1,

    Z  <=  4 pi^2 (N_0^4/N^2) D (2gh + O(d)).

The squares of the two terms of `c` vanish, so the integral of `c^2/2` is, up to sign, `N^(-2)` times the integral of `x_1 x_2` times the integral of `y_1 y_2`, times the degree of `W_N -> S' x S''`, which is `D/(|Q| |Q'|)`:

    |m|  =  (N_0^4/N^2) D ((2g rho)(2h rho') + O(d))  =  (N_0^4/N^2) D (gh cot(pi/4g) cot(pi/4h) + O(d)).

So `Z/|m| <= 8 pi^2 tan(pi/4g) tan(pi/4h) + O(d)`. This is part 2. []

*The example on the page.* For `g = 2`, `z = e^(2 pi i/8)`, we have `chi(a_i) = i`, `chi(b_i) = -i`, so `Q = Z/4`, and the turns by `i` preserve the Gaussian integers. The numbers `1, 1-i, -1, -1+i` for `a_1, b_1, a_2, b_2` give along the relation the steps `1, 1+i, i, -1+i, -1, -1-i, -i, 1-i`. For the torus take `y_1`, `y_2` dual to the two loops `c`, `d`, and instead of the covering `S'_N` the covering of the torus with `N^2` sheets, on which `y_1/N` and `y_2/N` have whole periods. The operators on the page are the transports: the formula `(U_u f)(s) = q^(...) f(s chi(u))` turns `w(uv) = w(u) + chi(u) w(v)` into `U_(uv) = U_u U_v`. Each of the four lifts has the area 7, so `|m| = 28`, and `Z = N^2 * 4 * (sum over the four generators of 4 sin^2(pi x/N) + 4 sin^2(pi y/N))`, which tends to `16 pi^2 (1 + 2 + 1 + 2) = 96 pi^2`; here the four values of `s` give the same sum. []

## 5. Other presentations of the same group

This proves the remark on presentations. We take `Z^4` with the generators `a_1, ..., a_4`; the first construction works in the same way for every group here.

*Cheaper.* Replace each of the six relations `a c = c a` by the chain `a c = u_1, u_1 = u_2, ..., u_(k-1) = u_k, u_k = c a` with new generators `u_1, ..., u_k`. The group is the same. Take matrices with small errors for the old presentation, write `A C = exp(L) C A` with the shortest logarithm `L`, and let the matrix of `u_j` be `exp((k+1-j) L/(k+1)) C A`. Each of the `k + 1` new errors has the Frobenius norm of `exp(L/(k+1)) - 1`, which is at most `||L||_2/(k+1) <= (1 + C e) ||A C - C A||_2/(k+1)`. So the sum of the squares falls by the factor `k + 1`, up to `1 + C e`, while the matrices of `a_1, ..., a_4` and their index stay the same. By the sharp examples for `Z^4` the price of this presentation is at most `8 pi^2/(k+1)`.

*Dearer.* List `a_1` in `k` copies, with the relations that the copies are equal and that each copy commutes with `a_2`, `a_3`, `a_4`. Let `U_1^(i)` be the matrices of the copies. For small errors they are close to each other, so by Lemma 1(b), applied along the short paths between them, all give the same index `m`. For one copy let `x_ij` be the Frobenius norm of the commutator of `U_1^(i)` and `U_j`, and `y_j` that of the commutator of the other two matrices. Estimate (6) in the proof for `Z^4`, with `p = 2`, gives

    8 pi^2 |m|  <=  2 (x_i2 y_2 + x_i3 y_3 + x_i4 y_4) + C e Z.

Take the mean over `i`, and let `x_j` be the mean of the `x_ij`. As `2 x_j y_j <= (k x_j^2 + y_j^2)/sqrt(k)` and `k x_j^2` is at most the sum of the `x_ij^2`, we get `8 pi^2 |m| <= Z/sqrt(k) + C e Z`. So the price of this presentation is at least `sqrt(k) 8 pi^2`. []
