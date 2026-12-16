---
rg: 2
id: op-hadwiger-demicube-symmetry-proof
kind: route
title: One direction per sign vector, weighted on sign changes along a cycle, with one sign vector made redundant when the body is not a cube
target: op-hadwiger-demicube-symmetry
requires: []
---
## 1. Conventions

`W` acts irreducibly on `R^d`, so the centroid of `K` is `0` and `0 in int K`. For `x in ∂K` let `N(x)` be the set of nonzero `n` with `n·z <= n·x` for all `z in K`. A vector `u` illuminates `x` iff `n·u < 0` for all `n in N(x)`: if `x+tu in int K` then `n·(x+tu) < n·x`; if no such `t > 0` exists, separating the open ray from `int K` gives a nonzero `n` with `n·z <= n·(x+tu)` for all `z in int K`, hence for all `z in K`, and all `t > 0`, so `n in N(x)` (let `t -> 0`) and `n·u >= 0` (take `z = x`). We say `y` **serves** `x` if `y·n > 0` for all `n in N(x)`; then `-y` illuminates `x`.

**(1.1)** *Let `r = ±e_i ± e_j`, `i != j`, `x in ∂K`, `n in N(x)`, `r·x > 0`. Then `r·n >= 0`.* The reflection `z -> z-(r·z)r` is in `W`, so `x-(r·x)r in K` and `n·(x-(r·x)r) <= n·x`. ∎

For `x != 0` let `A(x) = {i : |x_i| = max_j |x_j|}`. For `s in {±1}^d` and a weight vector `w` (all `w_i > 0`, `Σw_i = 1`) let `s∘w = (s_iw_i)_i`, and `w(A) = Σ_{i in A} w_i`.

**(1.2)** *Let `x in ∂K`, `A = A(x) != [d]`. If `s_i = sign(x_i)` for `i in A` and `w(A) > 1/2`, then `y = s∘w` serves `x`.* Let `n in N(x)`. For `i in A`, `j not in A` both `s_ie_i ± e_j` have positive product with `x`, so `s_in_i >= |n_j|`. Let `c = min_{i in A} s_in_i >= 0`. Then `|n_j| <= c` off `A` and
`y·n >= Σ_{i in A} w_i(s_in_i - c) + c(w(A) - w([d]\A)) >= 0`.
If this is `0`, then `c = 0` and all `n_i = 0`, impossible. ∎

## 2. Boundary points with A(x) = [d]

These are `x = ρs`, `ρ > 0`, `s in {±1}^d`. Let `Πs = Π_i s_i`. The vectors `s` with a given `Πs` form one `W`-orbit, so there are `ρ_+, ρ_- > 0` such that these points are exactly the `ρ_{Πs}s`. The reflection `e_1 -> -e_1` normalises `W` and exchanges the two classes; so we may assume `ρ_- <= ρ_+`.

Let `x = ρ_{Πs}s`, `n in N(x)`, `m_i = s_in_i`. Since `s_ie_i+s_je_j` has positive product with `x`, `m_i+m_j >= 0` for `i != j`. So at most one `m_i` is negative.

**(2.1)** *If all `w_i < 1/2`, then `s∘w` serves `ρ_{Πs}s`.* If all `m_i >= 0`, `y·n = Σw_im_i > 0`. If `m_1 = -c < 0`, then `m_i >= c` for `i >= 2` and `y·n >= c(1-2w_1) > 0`. ∎

**(2.2)** *If `Πs = -1`, then all `m_i >= 0`, so `s∘w` serves `ρ_-s` for every weight vector `w`.* Suppose `m_1 = -c < 0`. Then `S = Σ_{i>=2}m_i >= (d-1)c > c`. Let `s'` be `s` with the first sign changed; `ρ_+s' in K`, so `ρ_+(S+c) = n·ρ_+s' <= n·x = ρ_-(S-c) <= ρ_+(S-c)`, a contradiction. ∎

**(2.3)** Let `ζ = max{t : te_1 in K} > 0`. *If `ζ <= ρ_-`, then `K` is a cube.* For `x in K` and any `i`, averaging `x` over the even sign changes of the coordinates other than `i` gives `x_ie_i in K` (there are `d-1 >= 2` other coordinates, so their averages are `0`), so `|x_i| <= ζ` (`W` contains the maps taking `e_i` to `±e_1`). So `K ⊆ [-ζ,ζ]^d ⊆ [-ρ_-,ρ_-]^d ⊆ K`, the last since all `ρ_-s in K`. ∎

**From now on `ζ > ρ_-`**; put `δ = (ζ-ρ_-)/ρ_- > 0`.

**(2.4)** *Let `Πs = -1`, `i in [d]`, and let `s'` be `s` with the `i`-th sign changed. If `w_i < δ min_{j != i} w_j`, then `s'∘w` serves `ρ_-s`.* With `m_j = s_jn_j >= 0` as in (2.2), `ζs_ie_i in K` gives `ζm_i <= ρ_-Σ_jm_j`, so `Σ_{j != i}m_j >= δm_i`. Now `(s'∘w)·n = Σ_{j != i}w_jm_j - w_im_i`. If `m_i = 0`, this is positive since `n != 0`. If `m_i > 0`, it is at least `(δ min_{j != i}w_j - w_i)m_i > 0`. ∎

## 3. The weights

Read indices cyclically, `[d] = Z/d`. For `s in {±1}^d` let `E(s) = {i : s_i != s_{i+1}}`; `|E(s)|` is even, and positive if `s` is not constant. For nonconstant `s` let `θ(s)` be the majority sign (`+` in a tie), and `p(s)` the least `i in E(s)` with `s_i = θ(s)`. If `d` is odd put `p(-,...,-) = 2`; if `d` is even the constant vectors have `Πs = +1` and need no `p`; `(+,...,+)` has `Πs = +1` always.

*The special vector `s*` and its partner `s**`.* If `d = 5`, `s* = (+,-,+,-,-)`. If `d >= 6`, `s* = (-,+,-,-,+,...,+)`. In both cases `s*` has exactly three entries `-`, so `Πs* = -1`, and `|E(s*)| = 4`: `E(s*) = {1,2,3,5}` for `d = 5` and `{1,2,4,d}` for `d >= 6`. Let `s**` be `s*` with the first sign changed: `(-,-,+,-,-)`, resp. `(+,+,-,-,+,...,+)`. Then `Πs** = +1`, and `E(s**) = {2,3}`, resp. `{2,4}`; so `1 not in E(s**)`.

Let `0 < ε < 1/10`. For `s != s*` define a weight vector `w^s`:
 - `Πs = -1`: `w^s_{p(s)} = 1-ε`, all others `ε/(d-1)`.
 - `Πs = +1`, `s` constant or `E(s) = [d]`: `w^s_i = 1/d`.
 - `Πs = +1`, otherwise: every `i in E(s)` has the same weight, which is at least `(1-ε)/|E(s)|`; the other weights are positive with sum at most `ε`. For `s = s**` we also require `w_1 < δ min_{j != 1}w_j` (possible: give each index off `E(s**) ∪ {1}` the weight `ε/(2(d-3))`, let `w_1 = min(1,δ)·ε/(4(d-3))`, and share the rest equally between the two elements of `E(s**)`).

If `Πs = +1` then all `w^s_i < 1/2`, as `|E(s)| >= 2` and the other weights are at most `ε`.

**Claim.** The `2^d - 1` vectors `y^s = s∘w^s`, `s != s*`, serve every `x in ∂K`.

*Points `ρ_{Πs}s`.* `y^s` serves it if `s != s*`, by (2.1) for `Πs = +1` and by (2.2) for `Πs = -1`. For `s = s*` use `y^{s**}` and (2.4) with `i = 1`.

*Points with `A(x) != [d]`.* By (1.2), applied with `A = A(x)` and `σ_i = sign(x_i)`, it is enough to show:

**(3.1)** *For every nonempty `A != [d]` and `σ in {±1}^A` there is `s != s*` extending `σ` with `w^s(A) > 1/2`.*

(i) *`σ` is not constant.* For `i not in A` let `s_i` be the value of `σ` at the first element of `A` after `i` in the cyclic order. If `i not in A` then `s_i = s_{i+1}`. So `E(s) ⊆ A`. If `s != s*`: for `Πs = -1` we have `p(s) in A`, and for `Πs = +1`, `w^s(A) >= w^s(E(s)) >= 1-ε` (if `E(s) = [d]` then `A = [d]`, excluded). If `s = s*`: choose `m in [d]\A` and let `s'` be `s*` with the `m`-th sign changed. `s'` extends `σ`, `Πs' = +1`. As `m not in E(s*)`, `E(s')` is `E(s*) ∪ {m-1,m}` if `m-1 not in E(s*)`, and `(E(s*)\{m-1}) ∪ {m}` if `m-1 in E(s*)`. So `E(s')` contains at least 4 of its 6, or at least 3 of its 4, elements in `A`, and `w^{s'}(A) >= (2/3)(1-ε) > 1/2`.

(ii) *`σ` constant `= +`.* Take `a in A` with `a+1 not in A`; `s_{a+1} = -`, all other `s_i = +`. Then `Πs = -1`, `θ(s) = +`, and `a` is the only `i in E(s)` with `s_i = +`. So `p(s) = a in A`. `s != s*` as `s` has only one entry `-`.

(iii) *`σ` constant `= -`, `d` even.* Take `a` as in (ii); `s_{a+1} = +`, all others `-`. There are `d-1` entries `-`, so `Πs = -1`, `θ(s) = -`, `p(s) = a in A`. `s` has `d-1 >= 5` entries `-`, so `s != s*`.

(iv) *`σ` constant `= -`, `d` odd, `[d]\A = {m}`.* `s_m = +`, all others `-`: `Πs = +1` and `w^s(A) = 1-w^s_m > 1/2`.

(v) *`σ` constant `= -`, `d` odd, `|[d]\A| >= 2`.* If `d = 5` and `A = {2,4,5}`, let `s = (-,-,-,-,-)`: `Πs = -1`, `p(s) = 2 in A`. Otherwise choose `T ⊆ [d]\A`, `|T| = 2`: if some maximal cyclic interval of `[d]\A` has length at least 2, `T` consists of its first two elements; if all are single points, there are at least two, and `T` consists of two of them. Let `s = +` on `T`, `-` elsewhere. There are `d-2` entries `-`, an odd number at least 3, so `Πs = -1` and `θ(s) = -`. If `s_i = -` and `s_{i+1} = +`, then `i+1` is the first element of a maximal interval of `[d]\A`, so `i in A`. So `p(s) in A`. Finally `s != s*`: for `d >= 7`, `s` has `d-2 >= 5` entries `-`. For `d = 5`, `s = s*` would mean `T = {1,3}`; these are not cyclically adjacent, so all maximal intervals of `[5]\A` are single points; a set of pairwise non-adjacent points of `Z/5` has at most 2 elements, so `[5]\A = {1,3}` and `A = {2,4,5}`, which was treated separately.

So the `2^d - 1` directions `-y^s`, `s != s*`, illuminate `K`. (They depend on `K` only through `δ` and the choice of sign in `ρ_- <= ρ_+`.) ∎
