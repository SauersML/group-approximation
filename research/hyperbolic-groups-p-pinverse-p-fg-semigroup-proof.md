---
rg: 2
id: hyperbolic-groups-p-pinverse-p-fg-semigroup-proof
kind: route
title: "Two disjoint closed sets in the boundary such that every pair of points has a frame near every point of the way; late frames differ by contracting elements, and long ways are cut into bounded steps"
target: hyperbolic-groups-p-pinverse-p-fg-semigroup
requires: []
---

## 0. Setting and standard facts

`G` is a non-elementary hyperbolic group, `X` its Cayley graph for a finite generating set, `d` the distance in `X`, `|g| = d(1,g)`, and `M` the boundary of `G`. `M` is compact, metrizable, infinite, and has no isolated points. `X ∪ M` is compact and metrizable, and `G` acts on it by homeomorphisms. `(a|b)_x` is the Gromov product seen from `x`; `(a|b)_x = (ga|gb)_{gx}`, up to a bounded error if boundary points occur. If `a_n -> u in M`, then `b_n -> u` if and only if `(a_n|b_n)_1 -> ∞`. For subsets of `M x M`, *compact* always means compact and disjoint from the diagonal. A *line from `ξ` to `η`* is a geodesic `ℓ : R -> X` with `ℓ(-∞) = ξ` and `ℓ(∞) = η`, with parameters such that `ℓ(j)` is a vertex for each integer `j`. We use:

**(F1)** Any two distinct points of `M` are joined by a line. If `K` is a compact set of pairs, there is `D` such that all lines from `ξ` to `η` with `(ξ,η) in K` pass through the ball of radius `D` around `1`. Conversely, the set of all pairs joined by a line through `1` is contained in a compact set of pairs.

**(F2)** *Let `h_n in G`, `h_n -> u in M` and `h_n^{-1} -> v in M`. Then `h_n -> u` uniformly on each compact subset of `M \ {v}`.* For `z in M` we have `(h_n z|h_n)_1 = (z|1)_{h_n^{-1}}` and `(z|1)_{h_n^{-1}} + (z|h_n^{-1})_1 = |h_n|`, up to a bounded error. If `z` stays in a compact set without `v`, then `(z|h_n^{-1})_1` is bounded, so `(h_n z|h_n)_1 -> ∞` uniformly.

**(F3)** An element `g` of infinite order has two fixed points `g^-`, `g^+` in `M`, and `g^n -> g^+` uniformly on compact subsets of `M \ {g^-}`. The pairs `(g^-, g^+)` are dense in `M x M`. (Gromov, *Hyperbolic groups*, 8.2; Tukia, *Convergence groups and Gromov's metric hyperbolic spaces*, 1994.)

**(F4)** (Used only in Section 5.) An infinite hyperbolic group that is elementary has an infinite cyclic subgroup of finite index. A group with such a subgroup has a finite normal subgroup `K` such that `G/K` is infinite cyclic or infinite dihedral. (Scott and Wall, *Topological methods in group theory*, 1979, Section 5.)

## 1. Two closed sets

**Lemma 1.** *There are disjoint closed sets `U_0, V_0` in `M`, both infinite, with `U_0 ∪ V_0 != M`, and a number `D_1` with the following property. For each line `ℓ`, from `ξ` to `η`, and each vertex `y` of `ℓ` there is `x in G` with `d(x,y) <= D_1`, `x^{-1}ξ in V_0` and `x^{-1}η in U_0`.*

*Proof.* Let `K` be a compact set of pairs that contains all pairs joined by a line through `1`. For each `(ξ,η) in K` choose disjoint closed neighbourhoods `I` of `ξ` and `J` of `η` such that `M \ (I ∪ J)` is not empty; this is possible because `M` has a third point. Finitely many products `I_j x J_j`, `j = 1, ..., m`, cover `K`. Choose distinct points `a_0, a_1, ..., a_m` in `M`, with disjoint closed neighbourhoods `A_0, ..., A_m`. By (F3) there is for each `j >= 1` an element of infinite order whose repelling point lies in the nonempty open set `M \ (I_j ∪ J_j)` and whose attracting point lies in the interior of `A_j`. A high power `γ_j` of it maps `I_j ∪ J_j` into `A_j`. Put

    V_0 = γ_1 I_1 ∪ ... ∪ γ_m I_m,      U_0 = γ_1 J_1 ∪ ... ∪ γ_m J_m.

These sets are closed. They are disjoint: `γ_i I_i` and `γ_j J_j` lie in the disjoint sets `A_i` and `A_j` if `i != j`, and for `i = j` they are disjoint because `I_j` and `J_j` are. They do not contain `a_0`. They are infinite because a neighbourhood in a space without isolated points is infinite.

Let `y` be a vertex of a line `ℓ` from `ξ` to `η`. The line `y^{-1}ℓ` passes through `1`, so `(y^{-1}ξ, y^{-1}η) in I_j x J_j` for some `j`. Put `x = y γ_j^{-1}`. Then `x^{-1}ξ = γ_j y^{-1}ξ in V_0`, `x^{-1}η in U_0`, and `d(x,y) = |γ_j|`. Let `D_1` be the largest of the numbers `|γ_j|`; it is an integer. ∎

## 2. The semigroup of contracting elements

Choose disjoint open sets `U ⊃ U_0` and `V ⊃ V_0` that do not contain `a_0`, a closed neighbourhood `U_1 ⊂ U` of `U_0` and a closed neighbourhood `V_1 ⊂ V` of `V_0`. Put

    P_0 = { g in G : g(M \ V) ⊂ U }.

`P_0` is a semigroup: if `g, h in P_0`, then `h(M \ V) ⊂ U ⊂ M \ V`, so `gh(M \ V) ⊂ g(M \ V) ⊂ U`. It does not contain `1`, because `a_0` lies in `M \ V` and not in `U`. So it does not contain an element together with its inverse.

We call `x in G` a *frame* for the pair `(ξ,η)`, `ξ != η`, if `x^{-1}ξ in V_1` and `x^{-1}η in U_1`, and a *good frame* if even `x^{-1}ξ in V_0` and `x^{-1}η in U_0`. If `x` is a (good) frame for `(ξ,η)`, then `gx` is a (good) frame for `(gξ,gη)`. By (F1), applied to the compact set `V_1 x U_1`, there is `D_2`, which we take to be an integer, such that for every frame `x` for `(ξ,η)` and every line `ℓ` from `ξ` to `η` there is an integer `s` with `d(x,ℓ(s)) <= D_2`. We say then that `x` *is at `s`* on `ℓ`. (There may be several such `s`.)

**Lemma 2.** *There is `L` such that: if `x, x'` are frames for the same pair `(ξ,η)`, at `s` and at `s'` on the same line `ℓ` from `ξ` to `η`, and `s' - s >= L`, then `x^{-1}x' in P_0`.*

*Proof.* If not, there are counterexamples with `s' - s >= n` for each `n`. After a translation the first frame is `1`. So there are lines `ℓ_n` from `ξ_n in V_1` to `η_n in U_1`, and `h_n in G \ P_0` with `h_n^{-1}ξ_n in V_1`, `h_n^{-1}η_n in U_1`, `1` at `s_n` and `h_n` at `s_n'` on `ℓ_n`, and `s_n' - s_n >= n`. Pass to a subsequence with `η_n -> u in U_1` and `h_n^{-1}ξ_n -> v in V_1`. Seen from `1`, the line `ℓ_n` runs past `h_n` to `η_n`, up to an error of at most `D_2`. So `(h_n|η_n)_1 >= s_n' - s_n - const`, and `h_n -> u`. Seen from `h_n`, it runs back past `1` to `ξ_n`. So `(h_n^{-1}|h_n^{-1}ξ_n)_1 = (1|ξ_n)_{h_n} >= s_n' - s_n - const` up to a bounded error, and `h_n^{-1} -> v`. The set `M \ V` is compact and does not contain `v`. By (F2) `h_n -> u` uniformly on `M \ V`, and `U` is a neighbourhood of `u`. So `h_n(M \ V) ⊂ U` for large `n`, that is, `h_n in P_0`, a contradiction. ∎

We take `L` to be a positive integer.

## 3. A finitely generated semigroup

Put `E = D_1 + D_2`, `N = L + 2E`, `R = 2N + E + 2D_2`, and let `P` be the semigroup generated by the finite set `{ g in P_0 : |g| <= R }`. (This set is not empty: take a line `ℓ` and good frames `x`, `x'` within `D_1` of `ℓ(0)` and of `ℓ(N)`. They are at places whose difference lies between `N - 2E = L` and `N + 2E <= 2N`, so `x^{-1}x'` belongs to the set by Lemma 2.) Since `P ⊂ P_0`, `1` is not in `P` and `P ∩ P^{-1}` is empty.

**Lemma 3.** *In the situation of Lemma 2, `x^{-1}x' in P`.*

*Proof.* If `s' - s < 2N`, then `|x^{-1}x'| < 2N + 2D_2 <= R`, and `x^{-1}x' in P_0` by Lemma 2. Let `mN <= s' - s < (m+1)N` with `m >= 2`. For `k = 1, ..., m-1` Lemma 1 gives a good frame `z_k` for `(ξ,η)` with `d(z_k, ℓ(s+kN)) <= D_1`. It is at some `r_k` on `ℓ`, and `|r_k - (s+kN)| <= D_1 + D_2 = E`. Put `z_0 = x`, `r_0 = s`, `z_m = x'`, `r_m = s'`. Then all differences `r_k - r_{k-1}`, `k = 1, ..., m`, are at least `N - 2E = L` and at most `2N + E`: for `1 < k < m` the difference is between `N - 2E` and `N + 2E`, and `N + 2E <= 2N`; for `k = 1` it is between `N - E` and `N + E`; for `k = m` it is between `N - E` and `2N + E`. By Lemma 2 all `z_{k-1}^{-1}z_k` lie in `P_0`, and their length is at most `2N + E + 2D_2 = R`. So they are generators of `P`, and `x^{-1}x'` is their product. ∎

## 4. Three factors

Fix two distinct points `ξ_1, ξ_2 in V_0` and a point `η_0 in U_0`. Let `g in G`. Choose `ξ in {ξ_1, ξ_2}` with `ξ != gη_0`. Also `ξ != η_0`, because `U_0` and `V_0` are disjoint. Let `ℓ_1` be a line from `ξ` to `η_0`, let `ℓ` be a line from `ξ` to `gη_0`, and let `ℓ_2 = gℓ_1`, a line from `gξ` to `gη_0`. Then `1` is a good frame for `(ξ,η_0)`, and `g` is a good frame for `(gξ,gη_0)`.

*Far back.* For `j = 1, 2, ...` let `x_j` be a good frame for `(ξ,gη_0)` with `d(x_j, ℓ(-j)) <= D_1`. The lines `ℓ` and `ℓ_1` have the same end `ξ` at `-∞`, so for large `j` the points `x_j` are within a bounded distance of both. Seen from `x_j`, the lines `ℓ` and `ℓ_1` run together for a length that tends to infinity. So `(x_j^{-1}η_0 | x_j^{-1}gη_0)_1 -> ∞`, and the distance between `x_j^{-1}η_0` and `x_j^{-1}gη_0` in `M` tends to `0`. (If `gη_0 = η_0`, the two points are equal.) The second point lies in `U_0`, so the first lies in `U_1` for large `j`. And `x_j^{-1}ξ in V_0`. So for large `j`, `x_j` is a frame for `(ξ,η_0)`. As `x_j -> ξ`, it is at some `s_j` on `ℓ_1` with `s_j -> -∞`, while `1` is at a fixed place on `ℓ_1`. By Lemma 3, for large `j`,

    x_j^{-1} = x_j^{-1} · 1 in P.

*Far ahead.* In the same way let `x_j'` be a good frame for `(ξ,gη_0)` with `d(x_j', ℓ(j)) <= D_1`. The lines `ℓ` and `ℓ_2` have the same end `gη_0` at `+∞`. As before, `x_j'^{-1}ξ` and `x_j'^{-1}gξ` come arbitrarily close, the first lies in `V_0`, so the second lies in `V_1` for large `j`, and `x_j'` is a frame for `(gξ,gη_0)`. It is arbitrarily late on `ℓ_2`, and `g` is at a fixed place on `ℓ_2`. By Lemma 3, `g^{-1}x_j' in P` for large `j`.

*In between.* `x_j` and `x_j'` are frames for the same pair `(ξ,gη_0)`, near `ℓ(-j)` and `ℓ(j)`. By Lemma 3, `x_j^{-1}x_j' in P` for large `j`.

So with `a = x_j^{-1}`, `b = x_j^{-1}x_j'`, `c = g^{-1}x_j'`, all in `P`,

    g = x_j · (x_j^{-1}x_j') · (x_j'^{-1}g) = a^{-1} b c^{-1}.

Hence `G = P^{-1} P P^{-1}`. Taking inverses of all elements, `G = P P^{-1} P`. ∎

If `1` is added to `P`, then `P ∩ P^{-1} = {1}`, because `ab = 1` with `a, b in P` is impossible. The semigroup stays finitely generated and proper, since `G` is infinite and contains `g != 1` together with `g^{-1}`.

## 5. All hyperbolic groups

(a) implies (b). We show that (b) implies (c) and (c) implies (a).

*(c) implies (a).* If `G` is non-elementary, this is the theorem, with `1` added to `P`. Otherwise `G` has by (F4) a finite normal subgroup `K` such that `G/K` is infinite cyclic or infinite dihedral, and the second is excluded by (c). Let `P` be the preimage in `G` of the numbers `>= 0` in `G/K = Z`. It is generated by `K` and one more element, it is proper and contains `1`, and `G = P ∪ P^{-1}`. So `G = P P^{-1} P`.

*(b) implies (c).* Let `P` be finitely generated and proper, with `k` factors enough. Then `P` generates `G` as a group.

If `G` is finite, each element of `P` has its inverse among its powers. So `P` is a subgroup (it is not empty unless `G = 1`; and if `G = 1`, then the only proper subsemigroup is the empty one, which we do not admit). So `P = G`, a contradiction.

Let `K` be a finite normal subgroup with `G/K = D`, the infinite dihedral group, and let `Q` be the image of `P` in `D`. `Q` generates `D`, so it is not contained in the subgroup of translations, and it contains a reflection `r`. If `t in Q` is a translation, then `rtr = t^{-1} in Q`. Each reflection is its own inverse. So `Q` is a group, and `Q = D`. Let `p in P`. There is `p' in P` with `pp' in K`. So `(pp')^m = 1` for some `m >= 1`, and `p` has the inverse `p'(pp')^{m-1}`, which lies in `P`. So `P` is a group, and `P = G`, a contradiction. ∎
