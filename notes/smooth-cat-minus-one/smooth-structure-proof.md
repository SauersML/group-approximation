# The closed 4-manifold is homeomorphic to a smooth complete intersection

**Status, 16 December 2026.** Full proof on paper by an AI agent. A second AI agent read all of it once by hand and found no wrong step; four explanations were added after that. A third one, who wrote the Lean files on the thickening, read Lemma 1 and the equations against those files and found nothing false. They also tested the first of the two subdivisions with exact fractions: four small complexes `K`, 1,600 points of `R^6`. The special subdivision was checked by hand only. Not in Lean. It replaces hypothesis A (closed PL 4-manifolds are smoothable) for the one manifold `body K X` of the Lean proof. No smoothing theory is used.

## 0. The manifold
`K` is a finite complex of dimension at most 2 whose vertices have three colours, different on each simplex. `X` is its thickening after the special subdivision; `W` is the set of vertices of all `X v`. For `s` in `K` and `t` a set of vertices in `W`, call `s ∪ t` a simplex of `L` if `s` is not empty and `t` is empty or a simplex of `X v` for all `v` in `s`. `body K X` is the set of `(x, h)`, `x` in `|K|`, `h i` in `[0,2]`, such that `supp x ∪ {i : 0 < h i < 2}` is in `L`.

## 1. One fan in R^6
For each colour `c` take a plane `E_c` and in it the vectors `e_{c,k} = (k, 1)` for `k = 0, ..., m - 2` and `e_{c,m-1} = (-1, -1)`, where `m = 4(|A|+1)`. In this cyclic order they divide the plane into `m` sectors (`ThickeningCircle.lean`). The vertex `(c, a)` of `K` is `e_{c,4a+1}`, `a = 0, ..., |A| - 1`. Let `E` be the sum of the three planes. The products of the sectors are the cones of a complete simplicial fan `F0` in `E`; it is the cone over the join of the three cycles. Let `lam_c` be the function on `E_c`, linear on sectors, with the values `-1, 0, 1, 0` at `e_{c,k}`, `k = 0, 1, 2, 3` modulo 4, and `lam(p) = lam_1(p_1) + lam_2(p_2) + lam_3(p_3)`. Let `Z = {lam = 0}`.

**Lemma 1.** There is a complete simplicial fan `F` that refines `F0`, with one vector `w_u` on each ray, such that
(a) `lam` is linear on every cone, and `Z` is a union of cones;
(b) the elements of `V` (the vertices of `K`) and of `W` are rays of `F` in `Z`, with `w_v = v` for `v` in `V`;
(c) if a cone of `F` contains a ray in `V`, its rays in `Z` span a simplex of `L`, and all simplices of `L` occur; its other rays have values `lam(w_u) ≠ 0` of one sign.

*Proof.* The Lean proof divides the cells `Z ∩ C`, `C` in `F0`, into simplicial cones, without dividing cones of `K`. Extend this to `C ∩ {lam ≥ 0}`: order the rays of `F0`; if `C` has a ray with `lam > 0`, take the first one, and join it to the cones that divide the faces of `C ∩ {lam ≥ 0}` not containing it (induction on the dimension). `Z ∩ C` is one of these faces, and there the given division is used. The same for `lam ≤ 0`. On common faces the results agree. In the new fan, the rays in `Z` of a cone span its intersection with `Z`. So a subdivision of `Z` extends: replace the part of each cone in `Z` by its pieces and keep the other rays. Do this for the two subdivisions that lead to `L`: the one whose new vertices are the simplices that meet `K` and are not in `K`, and the special subdivision of the union of the `X v`. The second is given only on the cones over the union of the `X v`. It extends to `Z` in the same way, because the rays of a cone that are vertices of this union span a cone of it: they form a chain of simplices, the smallest one contains some `v` in `V`, and so the chain is a simplex of `X v`. Both subdivisions have straight cones, the second by the table in `SubdivisionTable.lean`. The rest of (c) holds because the first of them turns the neighbourhood of `K` in `Z` into `L`, and because a cone lies in `{lam ≥ 0}` or in `{lam ≤ 0}`. QED

Every `p` in `E` is `sum t_u(p) w_u` with `t_u(p) ≥ 0` and the `u` with `t_u(p) > 0` in one cone. The functions `t_u` are linear on cones, so they are Lipschitz. Let `mu = sum over v in V of t_v`.

**(1)** *If `t_u(p) > 0` and `t_u(p) + s > 0`, then `t_u(p + s w_u) = t_u(p) + s` and `t_{u'}(p + s w_u) = t_{u'}(p)` for `u' ≠ u`, and `lam(p + s w_u) = lam(p) + s lam(w_u)`.* The point stays in the same cone.

**(2)** *For `v` in `V` let `e_+, e_-` be its two neighbours in the cycle, with values `1, -1`, and `y_v = (e_+ - e_-)/2`. This is the vector `(1, 0)` in the plane of `v`. If `p` and `p + s y_v` have `t_v > 0`, then `lam(p + s y_v) = lam(p) + s`.* Since `t_v(p) > 0`, the part of `p` in the plane of `v` lies in one of the two sectors at `v`. Since `e_± = v ± y_v`, on both sectors together `lam_c` is the linear function with the value 0 at `v` and 1 at `y_v`.

**The equations.** The map `(x, h) -> (p, u)`, `p = sum x_v w_v + sum min(h_i, 2 - h_i) w_i`, `u_i = ± |1 - h_i|^(1/2)` with the sign of `1 - h_i`, is a homeomorphism from `body K X` to

    P0 = { (p, u) in E x R^W :  lam(p) = 0,  mu(p) = 1,  u_i^2 = 1 - t_i(p) for all i in W }.

It is continuous and injective. It is onto: if `lam(p) = 0` and `mu(p) = 1`, then by (c) the support of `p` is a simplex of `L`, and `0 ≤ t_i(p) ≤ 1`. The source is compact.

## 2. The smooth manifold
Let `f^` be the convolution of `f` with an even smooth bump function of integral 1 supported in the ball of radius `eps`. Write `Lam = lam^`, `H_u = (t_u)^`, `M = mu^`. They are smooth and differ from `lam, t_u, mu` by at most `C eps`. Call `u` *deep* at `p` if `t_u(p) ≥ 1/8`. If `eps` is small, `t_u > 0` on the ball of radius `2 eps` around such a `p`. So by averaging (1) and (2):

**(3)** *Where `u` is deep, `dH_u(w_u) = 1`, `dH_{u'}(w_u) = 0` for `u' ≠ u`, `dLam(w_u) = lam(w_u)`. Where `v` in `V` is deep, `dLam(y_v) = 1`, `dM(w_v) = 1`. Where `i` in `W` is deep, `dM(w_i) = 0`.*

    P1 = { (p, u) in E x R^W :  Lam(p) = 0,  M(p) = 1,  u_i^2 = 1 - H_i(p) for all i in W }.

*Compact:* `mu(p) ≥ 1 - C eps > 0`, so (c) applies to the cone of `p`. The `t_v` and `t_i` are at most `1 + C eps`. The other rays have values of one sign and `|lam(p)| ≤ C eps`, so their coordinates are at most `C' eps`.
*Smooth of dimension 4:* since `mu(p) ≥ 3/4` and at most three `t_v(p)` are not 0, some `v` in `V` is deep. If `u_i ≠ 0`, the equation with index `i` is regular in the direction of `u_i`. If `u_i = 0`, then `H_i(p) = 1` and `i` is deep. On the vectors `y_v, w_v, w_i` (these `i`) the differentials of `Lam, M, H_i` form a triangular matrix with diagonal 1, by (3) and `lam(w_v) = lam(w_i) = 0`. So the `2 + |W|` equations are independent, and the dimension is `6 + |W| - 2 - |W| = 4`.

## 3. P0 and P1 are homeomorphic
Let `B0 = {lam = 0, mu = 1, t_i ≤ 1}` and `B1 = {Lam = 0, M = 1, H_i ≤ 1}`. It is enough to find a homeomorphism `Psi : B0 -> B1` with `t_i(p) = 1` if and only if `H_i(Psi(p)) = 1`. Then `(p, u) -> (Psi(p), ± (1 - H_i(Psi(p)))^(1/2))`, with the signs of `u_i`, is a homeomorphism `P0 -> P1`.

`Psi` is a composition of three flows, each for time 1, of vector fields that are Lipschitz and of size `O(eps)`. All of them are defined on the open set where some `v` in `V` has `t_v > 1/6`, and there they are combinations of `w_u, y_v` with `u, v` deep. So the points stay deep for the whole time, both for the flow and for its inverse. Let `psi_v` be Lipschitz functions of the `t_{v'}`, with sum 1 on this set and `psi_v = 0` where `t_v ≤ 1/7`. Let `chi_i = chi(t_i)` with `chi = 1` on `[3/4, ∞)` and `0` on `[0, 1/2]`, Lipschitz.

Along a curve whose derivative is a combination of deep `w_u`, the coordinates `t_u` change exactly by the integrals of the coefficients, by (1), and `lam, M, H_i` change as (1) and (3) say. This is used for functions that are only Lipschitz.

In field 3 the derivative also contains the `y_v`. There one argues at a fixed time `s0`: for a short time `h`, go from the point along the terms of `h` times the field, one after another. All the deep coordinates stay positive, so (1) and (2) apply to each term, and `lam` changes by exactly the sum. The curve itself differs from this end point by `o(h)`, and `lam` is Lipschitz. So `lam` has the expected derivative along the curve. The `t_i` do not change exactly along field 3, but only by `O(eps)`, and that is enough for `chi_i = 1` where it is used.

1. *`mu` to `M`.* Field `(mu - M) sum psi_v w_v`. It keeps `lam` and all `t_i`. Along it `(1-s) mu + s M` at time `s` has derivative `(mu - M) + (M - mu) = 0`. So the end point `q` of `p` has `M(q) = mu(p)`.
2. *`t_i` to `H_i`.* Field `sum chi_i (t_i - H_i) w_i`. It keeps `lam` and `M`. If `t_i(p)` is at least `7/8`, then `chi_i = 1` along the curve, and as before `H_i(q) = t_i(p)`. If `t_i(p) < 7/8`, then `H_i(q) < 1`, since `t_i` moves by `O(eps)`.
3. *`lam` to `Lam`.* Field `Y - dM(Y) sum psi_v w_v - sum chi_i dH_i(Y) w_i` with `Y = (lam - Lam) sum psi_v y_v`. By (3), `M` is constant along it, and `H_i` is constant where `chi_i = 1`. By (1), (2) and (3), `(1-s) lam + s Lam` at time `s` has derivative `(lam - Lam) + (Lam - lam) = 0`. So `Lam(q) = lam(p)`. The coefficients are Lipschitz, because `M` and `H_i` are smooth. The field has size `O(eps)` with a constant that does not depend on `eps`: `M` and `H_i` have the same Lipschitz constants as `mu` and `t_i`, so `|dM(Y)|` and `|dH_i(Y)|` are at most `C |Y|`.

Together: `Lam(Psi(p)) = lam(p)`, `M(Psi(p)) = mu(p)`, and `H_i(Psi(p)) = t_i(p)` if one of the two is at least `15/16`. So `Psi` maps `B0` into `B1` with the condition on the faces. The inverse flows start on `B1` in the same set, since there `mu ≥ 3/4`, and by the same equations they lead to `B0`. QED

**Corollary.** `body K X` is homeomorphic to a closed smooth 4-manifold, a complete intersection in a Euclidean space. The structure is not claimed to be compatible with the piecewise linear one.

## What Lean would need (guess, about 3,500 lines)
| Part | Content | Lines, guess |
|---|---|---|
| S1 | Lemma 1: the functions `t_u` near `K` in `R^6`, with (1) and (2). The Lean files treat only `Z`, and there only the links; `SubdivisionExists` must be stated with its straight simplices, which are now only in its proof | 1,200 |
| S2 | mollifiers: (3), compactness | 500 |
| S3 | a regular level set in `R^N` is a smooth manifold | 700 |
| S4 | flows of Lipschitz fields as homeomorphisms; section 3 | 900 |
| S5 | the end: `groupTheorem` without hypothesis A | 200 |
