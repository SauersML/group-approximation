# The closed 4-manifold is homeomorphic to a smooth level set

**Status, 16 December 2026.** Proof on paper by an AI agent. Not in Lean. Two other AI agents read an earlier version by hand and found no wrong step; in Section 1 nothing has changed since, except the form of the equations at its end. They tested the first of its two subdivisions with exact fractions: four small complexes `K`, 1,600 points of `R^6`. Sections 2 and 3 are new: they replace three flows by one explicit map. A third agent read them and the equations by hand, with Lemma 1, (1) and (2) taken as given, and found that every step holds; the small clarifications asked for are made here. The page replaces hypothesis A (closed PL 4-manifolds are smoothable) for the one manifold `body K X` of the Lean proof. No smoothing theory is used.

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

**The equations.** The map `(x, h) -> (p, u)`, `p = sum x_v w_v + sum min(h_i, 2 - h_i) w_i`, `u_i = 1 - h_i`, is a homeomorphism from `body K X` to

    P0 = { (p, u) in E x R^W :  lam(p) = 0,  mu(p) = 1,  |u_i| + t_i(p) = 1 for all i in W }.

It is continuous and injective. It is onto: if `lam(p) = 0` and `mu(p) = 1`, then by (c) the support of `p` is a simplex of `L`, and `0 ≤ t_i(p) ≤ 1`. The source is compact. These are `2 + |W|` equations in dimension `6 + |W|`, and all functions are piecewise linear.

## 2. A general theorem
**Theorem S.** Let `E, F1, F2` be finite-dimensional, `Phi1 : E -> F1` and `Phi2 : E -> F2` Lipschitz. Let `V1(x) : F1 -> E` and `V2(x) : F2 -> E` be linear maps that are bounded and Lipschitz in `x`. Suppose that `A = {|Phi1| ≤ b, |Phi2| ≤ b}` is compact for some `b > 0`, and that for all `x` in `A`, `x'` and `z` near `x`, and small `a`, `c`

    Phi1(z + V1(x') a) = Phi1(z) + a,    Phi1(z + V2(x') c) = Phi1(z),    Phi2(z + V2(x') c) = Phi2(z) + c.

Then `N0 = {Phi1 = 0, Phi2 = 0}` is homeomorphic to a smooth submanifold of `E` of dimension `dim E - dim F1 - dim F2`.

*Proof.* `A` is compact, so there is one `r > 0` such that the equations hold for all `x` in `A`, `x', z` at distance less than `r` from `x`, and `|a|, |c| < r`. Let `G1, G2` be the convolutions of `Phi1, Phi2` with a smooth bump function of a radius that is small against `r` and `b`. They are smooth and close to `Phi1, Phi2`. So `N1 = {G1 = 0, G2 = 0}` lies in `A`. The three equations hold for `G1, G2` too, without any error, because `V1(x')`, `V2(x')` do not depend on `z`. So at each point `y` of `N1` we have `dG1(V1(y) a) = a`, `dG1(V2(y) c) = 0`, `dG2(V2(y) c) = c`. So the differential of `(G1, G2)` is onto, and `N1` is a smooth submanifold. For `x` in `N0` put

    z = x - V1(x) G1(x),    Psi(x) = z - V2(x) G2(z).

By the equations `G1(Psi(x)) = G1(z) = 0` and `G2(Psi(x)) = 0`. So `Psi : N0 -> N1` is continuous, and it moves points only a little.
*Injective.* Let `y = Psi(x) = x + V1(x) a + V2(x) c`, with `a, c` small. Applying `Phi1` gives `a = Phi1(y)`. Applying `Phi2` to `x = (y - V1(x) a) - V2(x) c` gives `c = Phi2(y - V1(x) a)`. If also `y = Psi(x')`, then `a' = a`, and `|c - c'|`, hence `|x - x'|`, is at most a small constant times `|x - x'|`. So `x = x'`.
*Onto.* Let `y` be in `N1` and `a = Phi1(y)`. The map `x -> y - V1(x) a - V2(x) Phi2(y - V1(x) a)` is a contraction near `y`. Let `x` be its fixed point. The equations give `Phi1(x) = 0`, `Phi2(x) = 0`. Put `c = Phi2(y - V1(x) a)`, so that `y = x + V1(x) a + V2(x) c`. Applying `G1` and `G2` gives `a = -G1(x)` and `c = -G2(x + V1(x) a)`, so `Psi(x) = y`.
`N0` is compact, so `Psi` is a homeomorphism. QED

For one equation this is in our library: `GroupApproximation/HopfDegreeOne/Smooth.lean`, `exists_smooth_structure_of_shift`.

## 3. The application
Take `E x R^W` for `E`, `Phi1 = lam`, and `Phi2 = (mu - 1, |u_i| + t_i - 1)`. The set `A` is compact for `b ≤ 1/16`: the `t_v` and `t_i` are at most `1 + b`, some `t_v` is positive, and by (c) the other rays of the cone of `p` have values of `lam` of one sign, so their coordinates are bounded by a multiple of `|lam(p)|`.

If `V` is empty, both spaces are empty. Otherwise let `n` be the number of elements of `V`, `phi_v = max(t_v - 1/(4n), 0)`, and `psi_v = phi_v / max(1/4, sum of all phi)`. On `A` the sum of the `phi_v` is at least `mu - 1/4 > 1/2`, so the `psi_v` have the sum 1. Let `chi(t)` be 0 for `t ≤ 1/2`, 1 for `t ≥ 3/4` and linear between, and `sigma(r) = max(-1, min(1, 16 r))`. Let `e_i` be the unit vectors of `R^W`. Put

    V1(p, u) a = a sum psi_v(p) y_v,
    V2(p, u) (m, c) = m sum psi_v(p) w_v + sum c_i ( chi(t_i(p)) w_i + (1 - chi(t_i(p))) sigma(u_i) e_i ).

They are bounded and Lipschitz. Where `psi_v > 0`, `t_v` is at least `1/(4n)`, so (2) gives the first equation. In `V2` only vectors `w_v, w_i` with `t_v > 0`, `t_i > 0` occur, so by (1) `lam` does not change, `mu` changes by `m sum psi_v = m`, and `t_i` by `c_i chi(t_i)`. The coefficients are taken at a point `x'` near the point that moves; the bounds `t_v > 1/(4n)`, `t_i > 1/2` at `x'` give `t_v > 0`, `t_i > 0` there. If `chi(t_i) < 1`, then `|u_i| ≥ 1/8`, so `sigma(u_i)` is the sign of `u_i`, and `|u_i|` changes by `c_i (1 - chi(t_i))`. The sum is `c_i`. So Theorem S applies, and the dimension is `6 + |W| - 1 - (1 + |W|) = 4`. QED

**Corollary.** `body K X` is homeomorphic to a closed smooth 4-manifold, a level set in a Euclidean space. The structure is not claimed to be compatible with the piecewise linear one.

## What Lean needs (guess, about 2,800 lines)
| Part | Content | Lines, guess |
|---|---|---|
| A1 | Theorem S, after `HopfDegreeOne/Smooth.lean` | 450 |
| A2 | level sets of codimension `k`, after `HopfDegreeOne/LevelSet.lean` | 200 |
| A3 | Lemma 1: the functions `t_u`, with (1) and (2) (`FanExists`) | 1,500 |
| A4 | Section 3 and the equations of Section 1 (`BodyOfFan`) | 500 |
| A5 | the end: `SmoothGroupTheorem` | 150 |
