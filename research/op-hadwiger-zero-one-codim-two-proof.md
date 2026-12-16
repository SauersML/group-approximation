---
rg: 2
id: op-hadwiger-zero-one-codim-two-proof
kind: route
title: The missing pairs of the largest facets form a graph, and a triangle, two separated edges or a three-colouring of it each give a scheme of length 2^d
target: op-hadwiger-zero-one-codim-two
requires: [op-illumination-equals-covering]
artifacts: [research/artifacts/op-convex/codim_two_check.py]
---
Notation: `V = [d]`, `1_F = Σ_{i in F} e_i`, `Δ = {F ⊆ V : 1_F in K}`. A *facet* is a maximal element of `Δ`.

## 1. Good orders and schemes

(This section repeats what is needed from [[op-hadwiger-zero-one-largest-facet-proof]].)

`K` is closed under decreasing absolute values of coordinates, since the result of such a change is in the convex hull of the sign changes of the point. So `Δ` is a simplicial complex. All `{i} in Δ`, because `K` has interior points, so some extreme point has a nonzero `i`-th coordinate. An extreme point has entries `±1` on its support `F in Δ`; if `F` is not a facet, the point is the midpoint of two other points of `K`. So every extreme point is of the form

`x = Σ_{i in F} σ_ie_i`, `F` a facet of `Δ`, `σ in {±1}^F`. (1)

For `x in ∂K` let `N(x)` be the set of nonzero `n` with `n·z <= n·x` for all `z in K`. The direction `u` illuminates `x` iff `u·n < 0` for all `n in N(x)`. If `x` is a convex combination with positive coefficients of extreme points `x_k`, then `N(x) ⊆ N(x_k)`. So a set of directions that illuminates all points (1) illuminates `∂K`.

Let `π` be a linear order on `V`. A facet `F` is **good for `π`** if for every `j in V\F`

`{i in F : i below j} ∪ {j} in Δ`. (2)

**Lemma 1.** *Let `F` be good for `π`, `x` as in (1), and `s in {±1}^V` with `s = σ` on `F`. Let `w_i = 2^{p(i)}`, `p(i)` the position of `i` in `π` counted from the lowest. Then `-y`, `y = (s_iw_i)_i`, illuminates `x`.*
*Proof.* Let `n in N(x)`. By symmetry assume `σ_i = 1` on `F`. Changing the sign of the `i`-th coordinate of `x` gives a point of `K`, so `n_i >= 0` for `i in F`. For `j not in F` put `L = {i in F : i below j}`. By (2), `1_L ± e_j in K`, so `Σ_{i in L} n_i + |n_j| <= Σ_{i in F} n_i`, that is `|n_j| <= Σ_{i in F, i above j} n_i`. Hence `y·n >= Σ_{i in F} n_i (w_i - Σ_{j not in F, j below i} w_j)`. Each bracket is positive, because `w_i` is larger than the sum of the weights at all lower positions. So `y·n >= 0`, and `y·n = 0` only if `n_i = 0` on `F`, and then `n_j = 0` off `F` too, which is impossible. ∎

From now on we write sign vectors as `s in {0,1}^V`. Let an order `π^s` be given for each `s in {0,1}^V`. For `D ⊆ V` a **`D`-cube** is a set of all `s` with prescribed values off `D`. By Lemma 1, `I(K) <= 2^d` follows from

(∗) *for each facet `F`, with `D = V\F`, every `D`-cube contains an `s` such that `F` is good for `π^s`.*

A family `(π^s)` with (∗) is called a *scheme of length* `2^d`. The covering form of the statement follows from `I(K) <= 2^d` by [[op-illumination-equals-covering]].

## 2. The graph

If `V in Δ`, then `K = [-1,1]^d` and `I(K) = 2^d`. Suppose a facet `N = V\{v}` has `d-1` elements. (This is also case 4 of [[op-hadwiger-zero-one-largest-facet]].) Let `π^s` have `v` at the top if `s` has an even number of ones, and `v` at the bottom otherwise. For `F = N` we have `D = {v}`; choose `s` with an odd number of ones, then the set in (2) is `{v}`. Any other facet `F` contains `v`, so `D` is a nonempty subset of `N`; choose `s` with an even number of ones, then the sets in (2) are subsets of `N`. So (∗) holds. From now on assume that all faces have at most `d-2` elements. Let `𝒢` be the graph on `V` in which `ij` is an edge iff `V\{i,j} in Δ`. By assumption `𝒢` has an edge.

**(2.1)** *Let `F` be a facet and `D = V\F`. Then `|D| >= 2`. If `|D| = 2`, `D` is an edge. If `|D| >= 3`, `D` contains no edge.* (If `D ⊇ {i,j}` for an edge `ij`, then `F ⊆ V\{i,j} in Δ`, so `F = V\{i,j}`.) ∎

For an order `π` let `U_j` be the set of elements above `j`.

**(2.2)** *A facet `F = V\D` is good for `π` if for each `j in D` the set `U_j ∪ (D\{j})` contains an edge.* The set in (2) is disjoint from `U_j ∪ (D\{j})`. So if this contains the edge `e`, the set in (2) is contained in `V\e in Δ`. ∎

If the condition in (2.2) holds we say that **`π` serves `D`**. We write `[v_1,...,v_k]` for any order in which `v_1` is the highest element, `v_2` the next, and so on up to `v_k`.

**(2.3)** *If `vw` is an edge and `D ∩ {v,w} = ∅`, then `[v,w]` serves `D`,* since `U_j ⊇ {v,w}` for all `j in D`. ∎

We show (∗) in three cases that cover all graphs with an edge.

## 3. `𝒢` contains a triangle

Let `1,2,3` be its vertices, and `ω_c = [c,c+1]` with indices modulo 3. Let `D = V\F`, `F` a facet. By (2.1) `D` does not contain all of `1,2,3`.

* If `D ∩ {1,2,3} = ∅`, all `ω_c` serve `D` by (2.3).
* If `D ∩ {1,2,3} = {a}`, then `ω_{a+1} = [a+1,a+2]` serves `D` by (2.3).
* If `D ∩ {1,2,3} = {a,b}`, then `D = {a,b}`. Let `c` be the third element. `ω_c` serves `D`: its second element is one of `a,b`, say `a`. For `j = a`: `U_a = {c}`, and `cb` is an edge. For `j = b`: `U_b ⊇ {c,a}`.

For `s in {0,1}^V` let `w = (s_1,s_2,s_3)`, and let `ε in {0,1}` be the parity of the number of ones among the other coordinates. Let `π^s = ω_{c(s)}` with

* `c(s) = 2` if `w` has an odd number of ones;
* `c(s) = 1` if `w in {000,101}, ε = 0` or `w in {011,110}, ε = 1`;
* `c(s) = 3` if `w in {000,101}, ε = 1` or `w in {011,110}, ε = 0`.

*(∗) holds.* If `D ∩ {1,2,3} = {a}`, then `D` contains some `x not in {1,2,3}`. In a `D`-cube we can change `s_a` and `s_x` independently. So we find `w` with an odd number of ones, where `c(s) = 2`, and `w` with an even number of ones and both values of `ε`, where `c(s) = 1` and `c(s) = 3` occur. So `c(s) = a+1` occurs. If `D = {a,b}`, then `ε` and `s_c` are fixed and `s_a,s_b` are free. We need `c(s) = c`. For `c = 2`: choose `w` with the given `s_2` and an odd number of ones. For `c = 1` and `c = 3`: in each of the sets `{000,101}` and `{011,110}` the first coordinate takes both values, and so does the third. ∎

## 4. There are edges `tu` and `pq` with no edge between `{t,u}` and `{p,q}`

Here `t,u,p,q` are four different elements; put `Q = {t,u,p,q}`. We use the orders

`α = [p,q]`, `β = [t,u]`, `ω_t = [u,p,q]`, `ω_u = [t,p,q]`, `ω_q = [p,t,u]`.

**(4.1)** *`α` serves `D` if `D ∩ {p,q} = ∅`, and `β` serves `D` if `D ∩ {t,u} = ∅`,* by (2.3).

**(4.2)** *`ω_t` serves `D` if `t in D`, `u not in D`; `ω_u` serves `D` if `u in D`, `t not in D`; `ω_q` serves `D` if `q in D`, `p not in D`.* For `ω_t`: let `j in D`. If `j` is not `p` or `q`, then, as `j != u`, `j` is below `p` and `q`, and `U_j ⊇ {p,q}`. If `j = p` or `j = q`, then `u in U_j` and `t in D\{j}`, and `tu` is an edge. The other two are the same with `(t,u)` replaced by `(u,t)`, and with `(t,u,p,q)` replaced by `(q,p,t,u)`. ∎

Call `s` even or odd according to its number of ones. Define `π^s` by

* `s` even: `α` if `s_t = s_p`, and `β` if `s_t != s_p`;
* `s` odd and `s_t != s_p`: `ω_u` if `s_u = s_t`, and `ω_t` otherwise;
* `s` odd and `s_t = s_p`: `ω_q` if `s_q = s_t`, and `ω_t` otherwise.

*(∗) holds.* Let `D = V\F`, `F` a facet, and fix a `D`-cube. By (2.1), `D` contains both `t` and `u` only if `D = {t,u}`, and both `p` and `q` only if `D = {p,q}`.

(a) `D = {t,u}`. The two even `s` in the cube have different values of `s_t`; `s_p` is fixed. So `α` occurs, and it serves `D`.

(b) `D = {p,q}`. The two even `s` have different values of `s_p`; `s_t` is fixed. So `β` occurs, and it serves `D`.

(c) `D ∩ Q = ∅`. Each of the five orders has `p` and `q` or `t` and `u` above all elements of `D`, so all serve `D`.

In the remaining cases `D` contains at most one of `t,u`, at most one of `p,q`, and at least one element of `Q`. If it contains exactly one element of `Q`, then it contains some `x not in Q`, as `|D| >= 2`. If it contains two, these are not joined by an edge, so `|D| >= 3` and `D` again contains some `x not in Q`. By changing `s_x` we can choose the parity of `s` freely, whatever the values at `D ∩ Q` are. (3)

(d) `D ∩ Q = {t}`: choose `s_t = s_p` and `s` even; `α` serves `D`.
`D ∩ Q = {u}`: `s_t, s_p` are fixed. If they are equal, choose `s` even; `α` serves `D`. If not, choose `s_u = s_t` and `s` odd; `ω_u` serves `D`.

(e) `D ∩ Q = {p}`: choose `s_p != s_t` and `s` even; `β` serves `D`.
`D ∩ Q = {q}`: `s_t, s_p` are fixed. If they are different, choose `s` even; `β` serves `D`. If they are equal, choose `s_q = s_t` and `s` odd; `ω_q` serves `D`.

(f) `D ∩ Q = {t,p}`: choose `s_t != s_u`, `s_p = s_u`, `s` odd. Then `s_t != s_p` and `s_u != s_t`, so `π^s = ω_t`, which serves `D`.
`D ∩ Q = {t,q}`: choose `s_t = s_p`, `s_q = s_t`, `s` odd; `π^s = ω_q` serves `D`.
`D ∩ Q = {u,p}`: choose `s_p != s_t`, `s_u = s_t`, `s` odd; `π^s = ω_u` serves `D`.
`D ∩ Q = {u,q}`: if `s_t != s_p`, choose `s_u = s_t` and `s` odd; `π^s = ω_u` serves `D`. If `s_t = s_p`, choose `s_q = s_t` and `s` odd; `π^s = ω_q` serves `D`. ∎

## 5. Neither of these

Now `𝒢` has no triangle, and any two disjoint edges are joined by an edge. (4)

Choose an edge `tu`. Let `R = {t,u}` and `N = V\R in Δ`. Let `X` be the set of `i in N` with `it` an edge, `Y` the set of `i in N` with `iu` an edge, and `W` the rest of `N`. As there is no triangle, `X ∩ Y = ∅`, and `X` and `Y` contain no edge. By (4), `W` contains no edge. (5)

Let `H` be the graph induced by `𝒢` on `N`. For `z in {0,1}^N` let `|z|` be its number of ones. For `D ⊆ N`, a `D`-cube in `{0,1}^N` is a set of all `z` with prescribed values off `D`. An order `β` of `N` *serves* `D ⊆ N` if for each `j in D` the elements of `N` above `j`, together with `D\{j}`, contain an edge.

**(5.1)** *Suppose there are a map `g : {0,1}^N -> {0,1}^R` and orders `β_0,β_1,β_2,β_3` of `N` such that for each facet `F` with `D = V\F ⊆ N`*

(i) *`g` maps every `D`-cube of `{0,1}^N` onto `{0,1}^R`, or*
(ii) *`|D| >= 3` and one of the `β_k` serves `D`.*

*Then there are `π^s` with (∗).*

*Proof.* For each `z` choose a bijection `q_z` from the four subsets of `R` to `{0,1}^R` such that `q_z(R) = g(z)`, the `t`-coordinate of `q_z({t})` is `|z| mod 2`, and the `u`-coordinate of `q_z({u})` is `|z| mod 2`. This is possible: the points allowed for `{t}` form a set of two points, those for `{u}` another one, and the two sets have exactly one point in common, so their union has three points. After removing `g(z)`, each set has at least one point and the union at least two, so two different points can be chosen. The fourth point is `q_z(∅)`.

Write `s = (z,ρ)`, `z in {0,1}^N`, `ρ in {0,1}^R`, and let `S = q_z^{-1}(ρ)`. Let `π^s` have the elements of `S` at the top, then `N` in the order `β_k`, `k = |z| mod 4`, then `R\S` at the bottom. Let `F` be a facet, `D = V\F`, and let the values of `s` on `F` be prescribed.

* `D ⊇ R`. Then `D = R` by (2.1), and `z` is prescribed. Take `ρ = q_z(∅)`. Then `t` and `u` are at the bottom, no element of `F = N` is below them, and the sets in (2) are `{t}` and `{u}`.
* `D ∩ R = {u}`. Then `D ∩ N` is not empty and `t in F`. Choose `z`, with the prescribed values on `F ∩ N`, such that `|z| mod 2` is the prescribed value `s_t`, and take `ρ = q_z({t})`. Then `ρ_t` is as prescribed, and `S = {t}`. So `t` is at the top and `u` at the bottom. For `j = u` the set in (2) is `{u}`; for `j in D ∩ N` it is a subset of `N`. So `F` is good for `π^s`. The case `D ∩ R = {t}` is the same with `t` and `u` exchanged.
* `D ⊆ N`. Then `ρ` is prescribed. If (i) holds, choose `z` with `g(z) = ρ`; then `S = R` is at the top, and for `j in D` the set in (2) is a subset of `N`. If (ii) holds, choose `z` with `|z| mod 4 = k`; this is possible as `|D| >= 3`. For `j in D`, `U_j` contains all elements of `N` that are above `j` in `β_k`. So `π^s` serves `D`, whatever `S` is, and `F` is good by (2.2). ∎

It remains to find `g` and `β_0,...,β_3`. If vectors `φ_i in F_2^2 = {0,1}^R` are given for `i in N`, let `g(z) = Σ_i z_iφ_i`. If the `φ_i`, `i in D`, take two different nonzero values, then (i) holds for `D`. (6)

*H has no edge.* Let `g(z)` be the two binary digits of `|z| mod 4`. By (2.1) every facet complement `D ⊆ N` has at least three elements, so (i) holds.

*H has an edge `ab` such that `a` has a neighbour `b' != b` in `H`, and `b` has a neighbour `a' != a` in `H`.* Let `φ` be the first, second and third nonzero vector of `F_2^2` on `X`, `Y` and `W`. Let `β_0 = [a,b]`, `β_1 = [a,b']`, `β_2 = [b,a]`, `β_3 = [b,a']` (orders of `N`). Let `D ⊆ N` be the complement of a facet. If `D` is an edge, or if `D` is not contained in one of `X`, `Y`, `W`, then (i) holds by (5) and (6). Otherwise `|D| >= 3`, `D` contains no edge, and we show (ii).
 - `a, b not in D`: `β_0` serves `D`.
 - `b in D`; then `a not in D`. If `b' not in D`, `β_1` serves `D`. If `b' in D`, `β_0` serves `D`: for `j = b` use the edge `ab'`, with `a` above `b` and `b' in D\{b}`; all other `j in D` are below `a` and `b`.
 - `a in D`; then `b not in D`. If `a' not in D`, `β_3` serves `D`. If `a' in D`, `β_2` serves `D`: for `j = a` use the edge `ba'`; all other `j in D` are below `b` and `a`.

*H has an edge, but no edge as in the previous case.* Then each edge of `H` has an end that has no other neighbour in `H`. Any two edges of `H` have a common vertex: suppose `ab` and `a'b'` are disjoint edges, named such that `b` has only the neighbour `a` and `b'` only the neighbour `a'` in `H`. By (4) they are joined by an edge, which can only be `aa'`. But both ends of `aa'` have another neighbour, a contradiction. As there is no triangle, all edges of `H` have a common vertex `a`. Let `ab` be one of them. Let `φ_a` and `φ_b` be two different nonzero vectors of `F_2^2`, and let `φ_i` be the third one for all other `i in N`. Let all `β_k` be `[a,b]`. Let `D ⊆ N` be the complement of a facet. If `D` is an edge, it contains `a` and another vertex, and (i) holds by (6). If `|D| >= 3`, then either `D` contains `a` or `b`, hence two elements with different `φ`, and (i) holds; or `D ∩ {a,b} = ∅`, and `[a,b]` serves `D`, so (ii) holds. ∎

This proves (∗) in all cases, so `I(K) <= 2^d`. ∎

## 6. A check by program

`codim_two_check.py` builds the orders `π^s` from the text for random complexes with `4 <= d <= 8` and tests the definition of a scheme directly. All cases of the proof occurred and no failure was found. This is a test of the text, not part of the proof.
