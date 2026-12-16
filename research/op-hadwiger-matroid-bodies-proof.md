---
rg: 2
id: op-hadwiger-matroid-bodies-proof
kind: route
title: Random orders and the local lemma for large corank; parallel elements and parts of the dual matroid with many disjoint bases can be split off without loss
target: op-hadwiger-matroid-bodies
requires: [op-zero-one-bodies-scheme-lemma, op-hadwiger-zero-one-skeleton-gap, op-illumination-equals-covering]
---
**Conventions.** `M` is a matroid without loops on a finite set `V`, `d = |V|`, `Q = M^*` its dual, `r` the rank of `Q`. `cl` is the closure in `Q`. For an order of `V` and `j in V` let `U_j` be the set of elements above `j`. For a basis `B` of `M` let `D = V\B`, a basis of `Q`.

That `K_M` is the convex hull of the cubes `[-1,1]^B` is Edmonds' description of the independent set polytope, applied in each orthant. So `K_M` is a body as in [[op-zero-one-bodies-scheme-lemma]], `Δ` is the complex of independent sets, and the facets are the bases.

**(1)** *For a basis `B` and an order the following are equivalent: (i) `B` is good in the sense of the scheme lemma; (ii) no `j in D` is the highest element of `C(j,B)`; (iii) `U_j ⊄ cl(D\{j})` for all `j in D`.* The set `{i in B : i below j} ∪ {j}` is independent in `M` iff it does not contain `C(j,B)`, that is, iff some element of `C(j,B)\{j}` is above `j`. This gives (i) iff (ii). For `i in B`: `i in C(j,B)` iff `(B\{i}) ∪ {j}` is a basis of `M`, iff `(D\{j}) ∪ {i}` is a basis of `Q`, iff `i not in cl(D\{j})`. And no element of `D\{j}` is outside `cl(D\{j})`. This gives (ii) iff (iii).

So a full scheme is a scheme of length `2^d`, and it gives `I(K_M) <= 2^d`. The covering form is [[op-illumination-equals-covering]]. The empty matroid has a full scheme. We also use the words "full scheme" for maps into the orders of `V` in terms of `Q`, by (iii).

## Part 1: random orders

Let `M` have no parallel elements, and `n = d - r` its rank. Give the elements of `V` independent labels `x_v`, uniform in `[0,1]`, and order `V` by the labels. Let `B` be a basis and `p_B` the probability that `B` is good. For `j in D` let `C_j = C(j,B)\{j}`, `c_j = |C_j|` and `m_j = max_{v in C_j} x_v`. As `M` has no loops and no parallel elements, `c_j >= 2`. By (1), `B` is good iff `x_j < m_j` for all `j in D`. Given the labels of `B`, these events are independent with probabilities `m_j`. So `p_B = E[Π_{j in D} m_j]`. The `m_j` are nonnegative increasing functions of the independent variables `x_v`, `v in B`. By Harris' inequality

`p_B >= Π_{j in D} E[m_j] = Π_{j in D} c_j/(c_j+1) >= (2/3)^r`. (P)

**The local lemma.** For `s in {0,1}^V` let `1-s` be the opposite vector. Choose a random order for each pair `{s,1-s}`, independently for different pairs, and attach it to both vectors. For a basis `B` and `σ in {0,1}^B` let `A(B,σ)` be the event that `B` is not good for the order of any `s` with `s = σ` on `B`. There are `2^r` such vectors `s`. As `B` is not empty, no two of them are opposite, so their orders are independent, and `A(B,σ)` has probability `(1-p_B)^{2^r} <= exp(-2^r p_B)`.

The event `A(B,σ)` is determined by the orders of the pairs `{s,1-s}` with `s = σ` on `B`. If `A(B',σ')` depends on the order of one of these pairs, then `σ'` agrees on `B ∩ B'` with `σ` or with `1-σ`. For given `B'` this holds for at most `2 · 2^{|B'\B|}` vectors `σ'`. Let

`N = max_B Σ_{B'} 2^{|B'\B|}`,

where `B` and `B'` run through the bases. So all but at most `2N` of the events, `A(B,σ)` itself counted, are determined by the orders of other pairs. By the Lovász local lemma, with positive probability none of the events occurs if `e · exp(-2^r p_B) · 2N <= 1` for all `B`. If the orders for `s` and `1-s` are chosen independently too, the factor 2 is not needed. So there is a full scheme

* with `π^s = π^{1-s}` for all `s`, if `2^r p_B >= 1 + ln 2 + ln N` for all bases `B`; (L)
* if `2^r p_B >= 1 + ln N` for all bases `B`. (L')

**The number `N`.** A basis `B'` with `|B'\B| = k` arises from `B` by removing `k` elements and adding `k` elements of `D`. So

`N <= Del(r,n) := Σ_k C(r,k) C(n,k) 2^k`.

`Del(r,n)` is the Delannoy number: the number of lattice paths from `(0,0)` to `(r,n)` with steps `(1,0)`, `(0,1)`, `(1,1)`. If `x,y > 0` and `x + y + xy = 1`, a random walk with these steps, taken with probabilities `x`, `y`, `xy`, visits `(r,n)` with probability `Del(r,n) x^r y^n`. Hence

`ln Del(r,n) <= r ln(1/x) + n ln(1/y)`. (D)

By (P) and (L), `M` has a full scheme with `π^s = π^{1-s}` if `(4/3)^r >= 2 + ln Del(r,n)`. By part 1 of the scheme lemma, opposite vectors `s` with the same order give opposite directions. This is case 1.

*The two simpler conditions.* With `x = y = √2 - 1` we get `ln Del(r,n) <= d ln(1+√2) <= d`. So `(4/3)^r >= d + 2` is enough. Also `Del(r,n) <= 2^r Σ_k C(r,k) C(n,k) = 2^r C(d,r) <= (2ed/r)^r`. Let `r >= 1` and `(4/3)^r >= r(2 + ln d)`. This is false for `r = 1`; let `r >= 2`. Then `2 + ln Del(r,n) <= 2 + r ln 2 + r + r ln d - r ln r <= r(2 + ln d)`, because `r(1 - ln 2 + ln r)` increases with `r` and is `2` for `r = 2`. ∎

## Two reductions

**Lemma 1 (parallel elements).** *Let `e,f` be parallel in `M`. If `M\f` has a full scheme, so has `M`.*

*Proof.* For `s in {0,1}^V` let `s'' in {0,1}^{V\{f}}` be the vector with `s''_e = s_f` and `s''_i = s_i` for `i != e,f`. Take the order attached to `s''`, and insert `f` directly above or directly below `e`, such that `e` is above `f` if `s_e = s_f`, and `f` above `e` if `s_e != s_f`. Let `B` be a basis of `M` with prescribed values `σ`. It does not contain both `e` and `f`.

*`e in B`.* `B` is a basis of `M\f`. Choose `s''` with `s'' = σ` on `B` for which `B` is good. This defines `s` by `s_f = s''_e = σ_e`, `s_e = σ_e`, and `s_i = s''_i` otherwise. So `e` is above `f`. For `j != f` nothing has changed, and `C(f,B) = {e,f}` has `e` as highest element.

*`f in B`.* Then `B' = (B\{f}) ∪ {e}` is a basis of `M\f`. Let `σ'_e = σ_f`, `σ' = σ` otherwise. Choose `s''` for `(B',σ')`, and `s_f = s''_e = σ_f`, `s_e = 1-σ_f`. So `f` is above `e`. For `j != e` in `V\B`, `C(j,B)` arises from `C(j,B')` by replacing `e` by `f`, if `e` occurs, and `e` and `f` are neighbours in the order. And `C(e,B) = {e,f}` has `f` as highest element.

*`e,f not in B`.* Choose `s''` for `(B,σ)`, `s_f = s''_e`, and `s_e` arbitrary. For `j != f` nothing has changed. And `C(f,B)` arises from `C(e,B)` by replacing `e` by `f`. An element of `B` above `e` is above `f`. ∎

**Definition.** Let `X ⊆ V`. A *strong order map* for `X` is a map from `{0,1}^X` to the linear orders of `X` such that for each set `E ⊆ X` that is independent in `Q`, and each choice of values on `X\E`, there is `s in {0,1}^X` with these values on `X\E` such that `j in cl(U_j ∪ (E\{j}))` for all `j in E`.

**Lemma 2 (splitting off).** *Let `X ⊆ V` have a strong order map. If `M\X`, the restriction of `M` to `V\X`, has a full scheme, so has `M`.*

*Proof.* The dual of `M\X` is the contraction `Q/X`. To `s = (s_X,s')` attach the order with `X` above `V\X`, ordered inside `X` by the strong order map for `s_X`, and inside `V\X` by the full scheme for `s'`. Let `D` be a basis of `Q`, and let values on `V\D` be prescribed. Let `E = D ∩ X`. As `D` spans `Q`, `D\X` spans `Q/X`; let `D'' ⊆ D\X` be a basis of `Q/X`. Choose `s_X` for `E` by the definition, and `s'` with the prescribed values (and arbitrary values on `(D\X)\D''`) such that `D''` satisfies (iii) in `Q/X`. We check (iii) for `j in D`. Put `H = cl(D\{j})`, so `j not in H`.

*`j in E`.* If `U_j ⊆ H`, then `cl(U_j ∪ (E\{j})) ⊆ H`, so `j in H`, a contradiction.

*`j in D\X`.* Then `X ⊆ U_j`, and we may assume `X ⊆ H`. Then `X ∪ (D\{j})` has rank `r-1`, so `D\X\{j}` does not span `Q/X`, and `j in D''`. The set `cl(X ∪ (D''\{j}))` has rank `r-1` and is contained in `H`, so it is equal to `H`. By the choice of `s'`, the elements of `V\X` above `j` are not all in this set. So `U_j ⊄ H`. ∎

Both reductions lead to matroids without loops, with fewer elements, and with corank at most `r`: the corank of `M\f` is `r-1`, and that of `M\X` is `r - rk_Q(X)`.

**Lemma 3.** *Let `X ⊆ V`, `a = rk_Q(X)`. If `X` contains `a+1` pairwise disjoint sets that span `X` in `Q`, then `X` has a strong order map. In particular this holds for `X = {j}` if `j` is a loop of `Q`, and for two elements of `Q` that are parallel, that is, not loops and of rank 1 together.*

*Proof.* Let `T_0,...,T_a` be the sets. To `s in {0,1}^X` attach an order with `T_i` at the top, `i` the number of ones of `s` modulo `a+1`. Let `E ⊆ X` be independent, so `|E| <= a`. With fixed values on `X\E`, the number of ones takes `|E|+1` consecutive values. `E` meets at most `|E|` of the sets `T_i`. So for some `s` it does not meet `T_i`, and then `cl(U_j) ⊇ cl(T_i) ⊇ X` for all `j in E`. (If `a = 0`, take `T_0 = ∅`.) ∎

**Lemma 4.** *Let `X = {1,2,3,4}` have rank 2 in `Q`, and let any two of its elements be independent. Then `X` has a strong order map.*

*Proof.* Let `u = 1` if `s_1 = s_2`, and `u = 2` otherwise. Let `w = 3` if `s_3 = s_4`, and `w = 4` otherwise. The two highest elements are `u` and `w`, with `u` first if `s_1 + s_3` is even, and `w` first if it is odd. Any two elements span `X`. Let `E` be independent, so `|E| <= 2`.

*`E = {j}`.* Changing `s_j` changes whether `j in {u,w}`. For one value `j not in {u,w}`, and `u,w` are above `j`.

*`E` has one element in `{1,2}` and one in `{3,4}`.* In the same way we can choose both values such that `u,w not in E`.

*`E = {1,2}`.* `w` is fixed. Choose `s_1` such that `s_1+s_3` is odd. Then `w` is the highest element, and for `j in E` the set `U_j ∪ (E\{j})` contains `w` and the other element of `E`. *`E = {3,4}`:* `u` is fixed; choose `s_3` such that `s_1+s_3` is even, and argue in the same way. ∎

**Irreducible matroids.** We call `M` *irreducible* if it has no loops and no parallel elements and no nonempty `X ⊆ V` has a strong order map. By induction on the number of elements, Lemmas 1 and 2 give:

**(2)** *If every irreducible matroid of corank at most `r` has a full scheme, so has every matroid of corank at most `r` without loops.*

**(3)** *An irreducible matroid of corank `r` with `V != ∅` has fewer than `r(r+1)` elements.* Let `X ⊆ V` be a set for which `|V\X| + (r+1) rk_Q(X)` is smallest. For `Y ⊆ X`, comparison of `Y` with `X` gives `|X\Y| >= (r+1)(rk_Q(X) - rk_Q(Y))`. By Edmonds' theorem on disjoint bases, `X` contains `r+1` pairwise disjoint bases of `Q|X`, and `r+1 >= rk_Q(X)+1`. So `X` has a strong order map by Lemma 3, and `X = ∅`. As this holds for every `X` with the smallest value, `V` does not have the smallest value, and comparison of `∅` with `V` gives `d < (r+1)r`.

Put `κ(0) = 0`, `κ(1) = 1`, `κ(2) = 3` and `κ(a) = a^2 + a - 1` for `a >= 3`.

**(4)** *Let `M` be irreducible, `Y ⊆ V` and `a = rk_Q(Y)`. Then `|Y| <= κ(a)`.* By Lemma 3, `Q` has no loops and no two parallel elements; this is the case `a <= 1`. By Lemma 4, no four elements of `Q` have rank 2; this is the case `a = 2`. For `a >= 3` repeat the proof of (3) with `Y` in place of `V` and `a` in place of `r`.

**Lemma 5.** *Let `M` be irreducible of corank `r`, `B` a basis, `D = V\B`, and `c_j = |C(j,B)| - 1` for `j in D`. Then `c_j >= 2`, and*

* (i) *`d <= κ(|J|) + Σ_{j in D\J} (c_j + 1)` for every `J ⊆ D`;*
* (ii) *`Σ_{j in D} c_j >= 2(d-r)`.*

*Proof.* `c_j >= 2`, as `M` has no loops and no parallel elements. (i) By (4), `cl(J)` has at most `κ(|J|)` elements. As `D` is a basis of `Q`, `cl(J)` is the intersection of the sets `cl(D\{j})`, `j in D\J`. So an element of `V` outside `cl(J)` is in `D\J`, or it is an element `v` of `B` with `v not in cl(D\{j})` for some `j in D\J`, that is, `v in C(j,B)`. (ii) Let `v in B`. If `v in C(j,B)` for at most one `j in D`, then `v` is a loop of `Q` or parallel to `j` in `Q`, by the same description. This is impossible. So each of the `d-r` elements of `B` is counted at least twice. ∎

## Part 2: corank at most 3

By (2) it is enough to treat an irreducible `M` with `r <= 3` and `V != ∅`. By Lemmas 3 and 4, `Q` has no loops and no two parallel elements, and every line (closed set of rank 2) of `Q` has at most three elements. As `M` has no loops, `Q` has no coloops. So `r = 0` is impossible, and so is `r = 1`, as then `d = 1` and the element is a coloop. If `r = 2`, then `V` is a line, so `d <= 3`, and `d = 3` as there are no coloops. Then `M` has rank 1 and three parallel elements, a contradiction. So `r = 3`. Let `n = d-3` be the rank of `M`. It is not 0, and not 1, as `M` has no parallel elements and `d >= 4`.

*`n = 2`, `d = 5`.* `M` has no parallel elements, so any two elements are a basis and `C(j,B) = {j} ∪ B`. Attach to `s` an order whose highest element is `i in {0,...,4}` (we number `V` in this way), the number of ones of `s` modulo 5. For a basis `B` three values are free, so `i` takes four different values, and one of them is in `B`. Then `B` is good.

*`n = 3`, `d = 6`, or `n >= 4`.* Let `t_1,t_2` be the functions of (3) in [[op-hadwiger-zero-one-skeleton-gap-proof]] for `V` and `n`. Attach to `s` an order with `t_1(s), t_2(s)` at the top. For a basis `B` with prescribed values there is `s` with `t_1(s),t_2(s) in B`. Let `j in D = V\B`. Then `cl(D\{j})` is a line. It has at most three elements and contains the two elements of `D\{j}`, so it does not contain both `t_1(s)` and `t_2(s)`. Both are in `U_j`. By (iii), `B` is good. ∎

## Part 3: rank at most 3, and paving matroids

For rank at most 3 see "Small rank" in part 5; parallel elements are allowed there. Let `M` be paving of rank `n >= 4`. The proof of part 1 of [[op-hadwiger-zero-one-skeleton-gap]] for `n >= 4` attaches one order to each `s in {0,1}^V`, so it gives a full scheme. ∎

## Part 4: almost all matroids

By Section 1.1 of R. Pendavingh and J. van der Pol, *On the number of bases of almost all matroids*, https://arxiv.org/abs/1602.04763, the following holds for asymptotically almost all matroids on `{1,...,d}`: they are 3-connected (a theorem of Oxley, Semple, Warshauer and Welsh), and their rank is at most `d/2 + β√d` for each fixed `β > √(ln(2)/2)`. For `d >= 4` a 3-connected matroid has no loops and no parallel elements. With `β = 1` the corank `r` is at least `d/2 - √d`, and `(4/3)^r >= (4/3)^{d/2-√d} >= d + 2` for large `d`. So part 1 applies. ∎

## Part 5: the finite problem

By (2) it is enough to treat an irreducible `M` with `V != ∅`; let `r` be its corank and `n = d-r` its rank. If `r <= 3`, use part 2. Let `r >= 4`. We have `d < r(r+1)` by (3).

**Small rank.** If `n <= 3`, `M` has a full scheme by parts 3 and 4 of the scheme lemma. Let `N_0` be a basis. For `Y ⊆ V\N_0`, `|Y| = k <= n`, take `g_Y(z) = Σ_{i in N_0} z_iφ_i` with vectors `φ_i in F_2^Y` as follows: all `φ_i = 1` for `k = 1`; a basis of `F_2^Y` for `k = n`; the three nonzero vectors of `F_2^2` for `k = 2`, `n = 3`. If `F` is a basis with `F\N_0 = Y`, then `|N_0\F| = k`, and in each case the `φ_i`, `i in N_0\F`, span `F_2^Y`. The scheme in part 3 of the lemma has one order for each `s in {0,1}^V`. So let `n >= 4`.

**Three lower bounds for `p_B`.** Let `B` be a basis, and `C_j`, `c_j`, `m_j` as in part 1.

(H) `p_B >= Π_{j in D} c_j/(c_j+1)`. This is (P).

(H') *Suppose that there are `t` disjoint pairs `{j,j'} ⊆ D` with `c_j = c_{j'} = 2` and `C_j ∩ C_{j'} != ∅`. Then `p_B >= (21/20)^t Π_{j in D} c_j/(c_j+1)`.* We apply Harris' inequality to the `t` products `m_j m_{j'}` and the other functions `m_j`. If `C_j` and `C_{j'}` have exactly one element `v` in common, then, given `x_v = u`, `m_j` and `m_{j'}` are independent with expectation `(1+u^2)/2`. So `E[m_j m_{j'}] = (1 + 2/3 + 1/5)/4 = 7/15 = (21/20)(2/3)^2`. If `C_j = C_{j'}`, then `E[m_j m_{j'}] = 1/2`, which is more.

*How large is `t`?* Let `m` be the number of `j in D` with `c_j = 2`. The sets `C_j` with `c_j = 2` are the edges of a multigraph on the `n` elements of `B`. In a connected component, all edges, or all but one, can be divided into pairs of edges with a common end: go through the vertices of a spanning tree from the leaves to the root, and at each vertex pair off the edges at this vertex that are not yet used, except for the edge to the parent, which is used only if one other edge is left over. A component with an edge has at least two vertices. So at most `min(m, ⌊n/2⌋)` edges are left over, and their number has the parity of `m`.

(G) *`p_B >= (1 + q/n)^{-n}` with `q = Σ_{j in D} 1/c_j`.* Let `S_v = Σ_{j : v in C_j} 1/c_j^2` and `k_v = 1 + S_v` for `v in B`. Let `y_v` be independent with density `g_v(t) = k_v t^{k_v - 1}` on `[0,1]`. Then

`p_B = E[Π_j m_j(x)] = E[Π_j m_j(y) / Π_v g_v(y_v)] >= exp( Σ_j E[ln m_j(y)] - Σ_v E[ln g_v(y_v)] )`

by Jensen's inequality. If a variable has the distribution function `t^K` on `[0,1]`, the expectation of its logarithm is `-1/K`. This holds for `y_v` with `K = k_v`, and for `m_j(y)` with `K = Σ_{v in C_j} k_v`, and then `1/K <= c_j^{-2} Σ_{v in C_j} 1/k_v`. So the exponent is at least

`-Σ_v ( S_v/k_v + ln k_v - 1 + 1/k_v ) = -Σ_v ln(1 + S_v) >= -n ln(1 + q/n)`,

as `Σ_v S_v = q` and the logarithm is concave.

**The condition.** Let `L(B)` be the larger one of the bounds for `2^r p_B` from (H') and (G). By (L') and `N <= Del(r,n)` there is a full scheme if

`L(B) >= 1 + ln Del(r,n)` for each basis `B`. (5)

**(6)** *If `r >= 11`, then (5) holds.* Let `J = {j in D : c_j >= 3}` and `a = |J|`. By (H), `L(B) >= (4/3)^{r-a} (3/2)^a = (4/3)^r (9/8)^a`.

*`a = 0`.* By Lemma 5 (ii), `n <= r`. By (D) with `x = y = √2-1`, the right side of (5) is at most `1 + 1.763 r`.

*`a >= 1`.* By Lemma 5 (i), `n <= 2r + κ(a) - 3a`. We use (D) with `x = √5 - 2`, `y = (√5-1)/2`; here `x + y + xy = 1`, `ln(1/x) < 1.4437` and `ln(1/y) < 0.4813`. So the right side of (5) is at most `R_a(r) = 1 + 2.4063 r + 0.4813 (κ(a) - 3a)`.

For `r = 11` (the second row is rounded down, the third one up):

| `a` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `(4/3)^11 (9/8)^a` | 23.67 | 26.63 | 29.96 | 33.71 | 37.92 | 42.66 | 47.99 | 53.99 | 60.74 | 68.34 | 76.88 | 86.49 |
| bound for the right side | 20.40 | 26.51 | 26.03 | 28.44 | 30.84 | 34.21 | 38.54 | 43.84 | 50.10 | 57.31 | 65.50 | 74.64 |

Let `r` grow by one. For fixed `a` the left side grows by at least one third of its value, so by more than `7`, and the right side by less than `3`. For `a = r` the left side is `(3/2)^r`; from `(r,r)` to `(r+1,r+1)` it grows by `(3/2)^r/2`, which is more than `43` for `r = 11`, and the right side grows by `2.4063 + 0.4813(2r-1)`, which is less than `13` for `r = 11`. When `r` grows, the first number is multiplied by `3/2` and the second grows by less than 1. ∎

**(7)** *The case `4 <= r <= 10`.* Lemma 5 restricts the numbers `c_j`, `j in D`. If they are ordered, `c_1 <= ... <= c_r`, then `2 <= c_1`, `c_1 + ... + c_r >= 2n`, and `d <= κ(k) + Σ_{i <= r-k} (c_i+1)` for `k = 0,...,r`. For each `r` and each `d` with `r + 4 <= d < r(r+1)` the program `research/artifacts/op-convex/matroid_list.py` computes the smallest value of `L(B)` that these conditions and `c_r <= n` allow, and compares it with the right side of (5). For `n > r` it uses only the bound (H'), which can only make the value smaller.

The result: (5) holds for each `B` if `r = 9` or `r = 10`, and also for `4 <= r <= 8`, except possibly for the sizes in the table of the claim. The smallest difference of the two sides, over all sizes with `4 <= r <= 10`, is more than `0.01` (it occurs for `r = 8`, `d = 22`). So rounding is not a problem.

By (6) and (7), `M` has a full scheme, or its size is in the table. If it is paving, use part 3. In all other cases `M` is in the finite list: as it is irreducible, it has no loops and no parallel elements, and by Lemmas 3 and 4 its dual has no loops, no parallel elements, and no four elements as in Lemma 4. So `M` has a full scheme by assumption. ∎

**Checks by program.** `research/artifacts/op-convex/matroid_recursion.py` runs the reductions of part 2 as a recursion for random matroids of corank at most 3 on at most 8 elements, given by vectors over small fields, and tests the definition of a full scheme. No failure was found; a control with a wrong order in Lemma 1 failed each time. `research/artifacts/op-convex/matroid_num_check.py` checks the numbers in (6), the two simpler conditions of case 1 for `r < 60` and sample values of `d < 3000`, the bounds (H') and (G) against exact values of `p_B` in 120 random cases, and the formula for `N` for uniform matroids with `d <= 8`. These are tests of the text, not part of the proof. The program in (7) is part of the proof.
