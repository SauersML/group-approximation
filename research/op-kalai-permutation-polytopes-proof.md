---
rg: 2
id: op-kalai-permutation-polytopes-proof
kind: route
title: Count the faces over each pair of cones; if one is missing, two profiles of the polytope are proportional, and then the pair with the large part in the middle has a surplus that pays for it
target: op-kalai-permutation-polytopes
requires: []
---
**Conventions.** Faces are nonempty, and `P` is a face of itself. `m >= 2`, `P ⊂ R^m` is a convex polytope with interior points, `P = -P`, and `P` is invariant under the group `W = S_m` of all permutations of the coordinates. So `0` is an interior point. Write `1 = (1,…,1)`. For `1 <= k <= m-1` let `ω_k` be `(1,…,1,0,…,0)` with `k` ones, minus `k/m` in every coordinate. For `v in R^m` let `v_0` be the mean of its coordinates and `v_k` (`1 <= k <= m-1`) the `k`-th coordinate minus the next one. Then `v = v_0 1 + Σ v_k ω_k`. We have `<ω_k,1> = 0`, `<1,1> = m`, and

`<ω_j,ω_k> = min(j,k)(m - max(j,k))/m > 0`. (1)

`D` is the set of the `v` with `v_k >= 0` for `k = 1, …, m-1` (decreasing coordinates). It is a fundamental domain for `W`. Let `w_0` reverse the order of the coordinates. Then `-w_0` maps `P` to `P`, `ω_k` to `ω_{m-k}`, and `1` to `-1`.

For `N ⊂ {1,…,m-1}` let `c_N` be the number of faces of `P` whose centroid `b` has `b_k > 0` for `k in N` and `b_k = 0` for the other `k >= 1`. A permutation that fixes the centroid of a face maps the face to itself, because the relative interiors of the two faces meet; and conversely. So the stabiliser of such a face is the stabiliser of `b`, a product of symmetric groups on the blocks into which `N` cuts `1, …, m`. As every orbit of faces has exactly one member with centroid in `D`, the number of faces is

`Σ_N c_N · m!/(product of the factorials of the block lengths)`. (2)

Only `|N| <= 2` will be used. For `N = {k,j}` with `k < j` the block lengths are `(k, j-k, m-j)`.

## 1. Nearest points

**Lemma 1.** *Let `z in D`, `z not in P`, let `x` be the point of `P` nearest to `z` and `y = z - x`. Then `x, y in D`, `<y,p> <= <y,x>` for all `p in P`, and `<y,x> > 0`.*

*Proof.* The first inequality is the property of the nearest point, and `<y,x> > 0` because `y != 0` and `0` is interior. Let `s` exchange the coordinates `k` and `k+1`. Then `sx in P`, and `<v,x> - <v,sx> = v_k x_k` for all `v`. If `x_k < 0`, then `v = z` gives `<z,sx> >= <z,x>`, so `sx != x` is at least as near to `z` as `x`, a contradiction. So `x_k >= 0`. With `v = y` we get `x_k y_k >= 0`. If `x_k > 0`, then `y_k >= 0`; if `x_k = 0`, then `y_k = z_k >= 0`. ∎

If `z_k = 0` for some `k >= 1`, then `x_k = y_k = 0`, since both are `>= 0` with sum `0`.

Fix `N = {k,j}`, `k < j`, and a radius `R` such that `P` lies inside the open ball of radius `R`. Let `Δ` be the set of the points `z = z_0 1 + z_k ω_k + z_j ω_j` with `z_k, z_j >= 0` and `|z| = R`. This is a closed disc. Its boundary consists of two arcs, `z_k = 0` and `z_j = 0`, with the common end points `p_+` and `p_-`, the positive and the negative multiple of `1`. For `z in Δ` we have `x = x_0 1 + x_kω_k + x_jω_j` and `y = y_0 1 + y_kω_k + y_jω_j`, with nonnegative coefficients of `ω_k`, `ω_j`, depending continuously on `z`. Let

`K_k = {z : x_k y_k = 0}`, `K_j = {z : x_j y_j = 0}`, `O = Δ \ (K_k ∪ K_j)`.

`K_k` is closed and contains the arc `z_k = 0`; the same for `j`.

**Lemma 2.** *For `z in O` let `F_z` be the face of `P` with `x` in its relative interior. Then `F_z` is one of the faces counted by `c_N`.*

*Proof.* Let `b` be the centroid of `F_z`. The functional `y` is constant on `F_z`. For `i not in N`, `i >= 1`, the exchange `s` of the coordinates `i`, `i+1` fixes `x`, so it preserves `F_z` and fixes `b`, and `b_i = 0`. For `i in N`, if a point `p` in the relative interior had `p_i = 0`, then `s` would fix `p`, preserve `F_z`, and `0 = <y,x> - <y,sx> = x_iy_i`, a contradiction. So the sign of `p_i` is constant on the relative interior, and `b_i > 0` because `x_i > 0`. ∎

**The set `K_k ∩ K_j`.** Here `x_ky_k = x_jy_j = 0`, so one of the following holds. Let `t > 0` be the largest number with `t1 in P`. It is also the largest mean of a point of `P`, because the average of `p` over all permutations is `p_0 1`.

* `x_k = x_j = 0`. Then `x = ±t1`, since `x` is on the boundary.
* `y_k = y_j = 0`. Then `y = y_0 1`, and `x_0 = ±t`, with the sign of `y_0`.
* `x_k > 0`, `y_j > 0`, `x_j = y_k = 0`. We say that `z` is in *state* `(k,j)`.
* `x_j > 0`, `y_k > 0`, `x_k = y_j = 0`. State `(j,k)`.

Let `E_+` be the set of the `z` of the first two kinds with the sign `+`, and `E_-` that with the sign `-`. If `x = t1`, then `y_0 > 0` because `<y,x> > 0`. So `x_0 = t` and `y_0 > 0` on `E_+`, and `x_0 = -t` and `y_0 < 0` on `E_-`. These sets are closed and disjoint, `p_+ in E_+` and `p_- in E_-` (for `z = p_±` all coefficients of `ω_k`, `ω_j` vanish).

**Lemma 3 (the ends).** *Either `x = ±t1` everywhere on `E_+ ∪ E_-`, or `y` is a multiple of `1` everywhere on `E_+ ∪ E_-`.*

*Proof.* Let `F_+` be the face of the points of `P` with mean `t`. If `F_+ = {t1}`, we have the first case on `E_+`. Otherwise the differences of points of `F_+` span a nonzero space which is invariant under `W` and lies in `{v_0 = 0}`. This representation is irreducible, so `F_+` is a facet. Its centroid is `t1`, and every normal at this point is a multiple of `1`: the second case. By `P = -P` the same case occurs on `E_-`. ∎

## 2. A topological lemma

**Lemma 4.** *Suppose `K_k ∩ K_j = Σ_+ ∪ Σ_-` with disjoint closed sets, `p_+ in Σ_+`, `p_- in Σ_-`. Then `O` is not empty, and `O` has a connected component whose closure meets both `Σ_+` and `Σ_-`.*

*Proof.* The nearest point map of a polytope is affine on each of finitely many polyhedral pieces, so all sets here are semialgebraic, and `O` has finitely many components. Choose continuous functions `f : K_k -> [0,1/2]` and `g : K_j -> [-1/2,0]` that are `0` on `Σ_+` and equal to `1/2`, `-1/2` on `Σ_-`. Then `φ = exp(2πi f)` on `K_k`, `φ = exp(2πi g)` on `K_j` is a well defined continuous map from `K_k ∪ K_j` to the circle. Going around the boundary of `Δ`, it runs once around the circle (up to homotopy with fixed ends, from `1` to `-1` through one half on one arc and back through the other half on the other arc). So `φ` does not extend continuously to `Δ`.

The components of `O` are open in `Δ`, because `O` is. So for a component `U` the set `cl(U) \ U` is closed and lies in `K_k ∪ K_j`, and the closures of different components meet only in `K_k ∪ K_j`.

Suppose that there is no component as claimed. Let `U` be a component of `O`. Its closure misses `Σ_-` or `Σ_+`. In the first case `f` and `g` agree on the part of `K_k ∩ K_j` in the closure of `U`, and together they give a continuous real function on `cl(U) \ U`, which extends to `cl(U)` by Tietze's theorem; so `φ` extends to `cl(U)`. In the second case use `f` and `g + 1`. As there are finitely many components, `φ` extends to `Δ`, a contradiction. ∎

If `c_N = 0`, then `O` is empty by Lemma 2, so by Lemma 4 the points `p_+` and `p_-` cannot be separated in the compact set `K_k ∩ K_j`; they lie in one connected component of it.

## 3. Profiles

For `|s| <= t` and `1 <= k <= m-1` let `f_k(s)` be the largest `u >= 0` with `s1 + uω_k in P`. By `-w_0`,

`f_{m-k}(s) = f_k(-s)`. (3)

**Lemma 5.** *(a) For `k < j`: `k f_k(s) <= j f_j(s)` and `(m-j) f_j(s) <= (m-k) f_k(s)`.*

*(b) If `z` is in state `(k,j)` for the pair `k < j`, and `s = x_0`, then `f_k(s) = x_k > 0`, and `i f_i(s)` is the same number for all `k <= i <= j`.*

*(c) If `z` is in state `(j,k)` for the pair `k < j`, and `s = x_0`, then `f_j(s) = x_j > 0`, and `(m-i) f_i(s)` is the same number for all `k <= i <= j`.*

*Proof.* (a) The average of `s1 + f_k(s)ω_k` over the permutations that preserve the set of the first `j` coordinates is `s1 + f_k(s)(<ω_k,ω_j>/<ω_j,ω_j>) ω_j`. It lies in `P`, and the factor is `k/j` by (1). The second inequality comes in the same way from `s1 + f_j(s)ω_j` and the first `k` coordinates, with the factor `(m-j)/(m-k)`.

(b) Here `x = s1 + x_kω_k` and `y = y_0 1 + y_jω_j`, `y_j > 0`. As `<y,ω_k> > 0`, `x_k = f_k(s)`. The point `s1 + f_j(s)ω_j` of `P` gives `f_j(s)<ω_j,ω_j> <= f_k(s)<ω_j,ω_k>`, that is, `j f_j(s) <= k f_k(s)`. By (a), `i f_i(s)` is nondecreasing in `i`, so it is constant for `k <= i <= j`. (c) is the same with `x` and `y` exchanged in their roles: `x = s1 + x_jω_j`, `y = y_0 1 + y_kω_k`, and the point `s1 + f_k(s)ω_k` gives `f_k(s) k(m-k) <= f_j(s) k(m-j)`; and `(m-i)f_i(s)` is nonincreasing by (a). ∎

**Lemma 6 (a missing pair).** *Let `c_{{k,j}} = 0` with `k < j`. Then either `k f_k(s) = j f_j(s)` for all `s in [-t,t]`, or `(m-k) f_k(s) = (m-j) f_j(s)` for all `s in [-t,t]`.*

*Proof.* Let `Z` be a connected component of `K_k ∩ K_j` with `p_± in Z`. It is semialgebraic, hence path connected. It is compact and connected and meets the disjoint closed sets `E_+` and `E_-`. So some connected subset `Z'` of `Z \ (E_+ ∪ E_-)` has a closure that meets both (take a path in `Z` from `p_+` to `p_-`, between its last point in `E_+` and the next point in `E_-`). On `Z'` only the states `(k,j)` and `(j,k)` occur. Each of the two is a relatively closed condition on `Δ \ (E_+ ∪ E_-)`: there `(x_k,x_j) != 0` and `(y_k,y_j) != 0`, so state `(k,j)` is the condition `x_j = y_k = 0`. So one state holds on all of `Z'`. On `Z'` the number `x_0` takes all values in `(-t,t)`, because it is `t` on `E_+` and `-t` on `E_-`. Lemma 5(b) or (c) gives the equation for these `s`, and for `s = ±t` it follows by continuity: `f_k` is concave and, `P` being a polytope, continuous on `[-t,t]`. ∎

## 4. Cross pairs

A pair `{k, m-l}` with `1 <= k, l < m/2` is called a *cross pair*. Then `k < m/2 < m-l`.

**Lemma 7.** *For a cross pair, `x_0` and `y_0` are both positive or both negative in the states `(k,m-l)` and `(m-l,k)`. Hence `c_{{k,m-l}} >= 1`.*

*Proof.* Let `x = x_0 1 + uω_k`, `y = y_0 1 + vω_{m-l}` with `u, v > 0`. The point `-w_0 x = -x_0 1 + uω_{m-k}` lies in `P`. So `<y,-w_0x> <= <y,x>`, that is,

`2m x_0y_0 >= uv(<ω_{m-l},ω_{m-k}> - <ω_{m-l},ω_k>) = uv(min(k,l)(m - max(k,l)) - kl)/m > 0`,

as `m - max(k,l) > max(k,l)`. For the state `(m-l,k)` exchange `x` and `y`: `x = x_0 1 + uω_{m-l}`, `y = y_0 1 + vω_k`, `-w_0x = -x_0 1 + uω_l`, with the same difference. So `K_k ∩ K_{m-l}` is the disjoint union of the closed sets `Σ_+` and `Σ_-`, the parts with `x_0, y_0 > 0` and `x_0, y_0 < 0`. (They are closed: `x_0y_0 = 0` does not occur on the closed set `K_k ∩ K_{m-l}`.) By Lemmas 4 and 2, `c_{{k,m-l}} >= 1`. ∎

**Lemma 8 (surplus).** *Let `k, l >= 1` and `k + l <= m/2`.*

*(a) If `c_{{k,k+l}} = 0` or `c_{{l,k+l}} = 0`, then `c_{{k,m-l}} >= 2`.*

*(b) If `c_{{k,k+l}} = 0` and `c_{{l,k+l}} = 0`, then `c_{{k,m-l}} >= 3`.*

*Proof.* Put `j = k + l`. Then `k < j <= m-j < m-l`, and `{k,m-l}` is a cross pair. Let `U` be a component of `O` for this pair as in Lemma 4, with `Σ_±` as in the last proof, and let `(x,y)` belong to a point of `Σ_+` in the closure of `U`, and `(x',y')` to a point of `Σ_-` in the closure of `U`. So `x_0, y_0 > 0` and `x'_0, y'_0 < 0`. For a face `F` let `N(F)` be the closed cone of the vectors `n` with `<n,p> = max_P <n,·>` for all `p in F`. For `z in U` we have `x(z) in F_z` and `y(z) in N(F_z)`.

*Which states exclude each other.* By Lemma 6, `c_{{k,j}} = 0` implies one of

(A1) `k f_k = j f_j` on `[-t,t]`, (A2) `(m-k) f_k = (m-j) f_j` on `[-t,t]`,

and `c_{{l,j}} = 0` implies one of

(B1) `l f_l = j f_j` on `[-t,t]`, (B2) `(m-l) f_l = (m-j) f_j` on `[-t,t]`.

If the state `(k,m-l)` occurs for the cross pair, at `s = x_0`, then by Lemma 5(b) `i f_i(s)` is one positive number for `k <= i <= m-l`. With `i = k, j` this contradicts (A2), as `k != j`. With `i = m-j, m-l` and (3) it says `(m-j) f_j(-s) = (m-l) f_l(-s) > 0`, which contradicts (B1). If the state `(m-l,k)` occurs, then `(m-i) f_i(s)` is one positive number for `k <= i <= m-l`. With `i = k, j` this contradicts (A1), and with `i = m-j, m-l` it says `j f_j(-s) = l f_l(-s) > 0`, which contradicts (B2). So:

(4) Each of (A1), (B2) excludes the state `(m-l,k)`; each of (A2), (B1) excludes the state `(k,m-l)`.

*(a)* Suppose that `c_{{k,m-l}} = 1`, with the face `F`. By Lemma 2, `F_z = F` for all `z in U`, so `x, x' in F` and `y, y' in N(F)`. Hence `<y,x> = <y,x'> > 0` and `<y',x> = <y',x'> > 0`.

* If the point of `Σ_+` is in `E_+`, then by Lemma 3 `x = t1`, and `<y',x> = tm y'_0 < 0`, or `y = y_0 1`, and `<y,x'> = m y_0x'_0 < 0`. Both are impossible. In the same way the point of `Σ_-` is not in `E_-`.
* If both points are in the same state, then `x = x_0 1 + uω_p`, `x' = x'_0 1 + u'ω_p`, `y = y_0 1 + vω_q`, `y' = y'_0 1 + v'ω_q` with `v, v' > 0` and `g = <ω_p,ω_q> > 0`. From `<y,x-x'> = 0` we get `vg(u-u') = -m y_0(x_0 - x'_0) < 0`, and from `<y',x-x'> = 0` we get `v'g(u-u') = -m y'_0(x_0-x'_0) > 0`, a contradiction.
* So both states occur. This contradicts (4), since one of (A1), (A2), (B1), (B2) holds.

*(b)* Now one of (A1), (A2) and one of (B1), (B2) hold. (A1) and (B2) do not hold together. Suppose they do, and take `s = 0`; all `f_i(0)` are positive. If `k <= l`, then `k f_k <= l f_l <= j f_j` by Lemma 5(a), so by (A1) `l f_l = j f_j`, against (B2), as `l != j`. If `k > l`, then `(m-l) f_l >= (m-k) f_k >= (m-j) f_j`, so by (B2) `(m-k) f_k = (m-j) f_j`, against (A1). By exchanging `k` and `l`, (A2) and (B1) do not hold together either. So (A1) and (B1) hold, or (A2) and (B2). By (4) neither of the two states occurs. So `Σ_± = E_±`.

Every `F_z` is a proper face, because `y(z) != 0` is constant on it and `0` is an interior point of `P`. Suppose that there are at most two faces `F_z`, `z in U`. If there are two, then the sets of the `z in U` with `F_z = F` and `F_z = F'` are a partition of the connected set `U` into two nonempty parts, so one of them contains a limit point of the other: there are `x_n` in the relative interior of `F`, say, that converge to a point in the relative interior of `F'`. Then `F' ⊂ F`. So in all cases there are proper faces `F' ⊂ F` (perhaps equal) with `x(z) in F` and `y(z) in N(F')` for all `z in U`, hence `x, x' in F` and `y, y' in N(F')`. By Lemma 3 either `x = t1` and `x' = -t1`, so that the proper face `F` contains the interior point `0`; or `y` and `y'` are a positive and a negative multiple of `1`, and a point `p` of `F'` has `p_0 > 0` and `p_0 < 0`. Both are impossible. So there are at least three faces `F_z`, and `c_{{k,m-l}} >= 3` by Lemma 2. ∎

## 5. The count

**Lemma 9.** *`c_∅ >= 3`, and `c_{{k}} >= 3` for `1 <= k <= m-1`.*

*Proof.* `P` and the two faces on which the mean is `t` and `-t` have their centroids on the line through `1`.

Let `G = {(s,u) : s1 + uω_k in P}`, a centrally symmetric polygon with `0` in its interior. Let `e` be a vertex or an edge of `G` whose relative interior lies in `u > 0`, let `x` be a point in this relative interior, and `F` the face of `P` with `x` in its relative interior. Then `F` is invariant under the permutations that preserve the first `k` coordinates, as `x` is, so its centroid `b` has the form `b_0 1 + b_kω_k`. The section of `F` with this plane is a face of `G`, and its relative interior is the section of the relative interior of `F`, so it contains `x` and `b`; so this face is `e`, and `b_k > 0`. So different `e` give different faces counted by `c_{{k}}`.

It remains to find three such `e`. The boundary of `G` meets the line `u = 0` in `±(t,0)`. If these are vertices, then the boundary part in `u > 0` between them is not one edge, as `0` is an interior point. So it contains at least two edges and a vertex. If they are not vertices, they are interior points of two edges `e_+` and `e_- = -e_+`, which are parallel and not on the line `u = 0`. The end points of `e_+` and `e_-` in `u > 0` are two different vertices, and between them there is at least one more edge. ∎

**Theorem.** *`P` has at least `3^m` faces.*

*Proof.* There are `3^m` words of length `m` in the letters `a, b, c`. Three words use one letter, `3·C(m,k)` words use exactly two letters with one of the three choices of the pair `(first letter, second letter)` from `(a,b), (b,c), (a,c)` and `k` places for the first, summed over `1 <= k <= m-1`, and for `p, q, r >= 1` with `p+q+r = m` there are `M(p,q,r) = m!/(p!q!r!)` words with `p` letters `a`, `q` letters `b` and `r` letters `c`. So

`3^m = 3 + Σ_k 3·C(m,k) + Σ_{p,q,r} M(p,q,r)`.

By (2) the number of faces is at least `c_∅ + Σ_k c_{{k}} C(m,k) + Σ_{p,q,r} c(p,q,r) M(p,q,r)`, where `c(p,q,r) = c_{{p,p+q}}`. By Lemma 9 it suffices to show `Σ c(p,q,r)M(p,q,r) >= Σ M(p,q,r)`. The symmetry `-w_0` gives `c(p,q,r) = c(r,q,p)`.

* If `p, q, r < m/2`, then `{p,p+q} = {p,m-r}` is a cross pair, and `c(p,q,r) >= 1` by Lemma 7.
* Otherwise exactly one of the three numbers is `>= m/2`. Collect the triples that arise from one another by permutation; `M` is the same for all of them. Let `k, l` be the two small numbers and `r = m-k-l >= m/2`, so `k + l <= m/2`. Let `δ = 1` if `c(k,l,r) = c_{{k,k+l}} = 0`, and `δ = 0` otherwise; let `ε = 1` if `c(l,k,r) = c_{{l,k+l}} = 0`, and `ε = 0` otherwise. By Lemmas 7 and 8, `c(k,r,l) = c_{{k,m-l}} >= 1 + δ + ε`. If `k != l`, the six triples are `(k,l,r)`, `(r,l,k)`, `(l,k,r)`, `(r,k,l)`, `(k,r,l)`, `(l,r,k)`, and the sum of `c` over them is at least `2(1-δ) + 2(1-ε) + 2(1+δ+ε) = 6`. If `k = l`, then `δ = ε`, the three triples are `(k,k,r)`, `(r,k,k)`, `(k,r,k)`, and the sum is at least `2(1-δ) + (1+2δ) = 3`.

So in each collection the sum of `c` is at least the number of triples. ∎
