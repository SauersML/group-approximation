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

**Lemma 4 (two disjoint bases, rank at most 3).** *Let `X ⊆ V` be nonempty with `rk_Q(X) <= 3`, and let `X` contain two disjoint bases of `Q|X`. Then `X` has a strong order map.*

*Proof.* Whether a map is a strong order map for `X` depends only on `Q|X`.

*Reduction to six elements.* Let `X' ⊆ X` be the union of the two bases. If `X'` has a strong order map, so has `X`: order `X'` by it, according to the values of `s` on `X'`, and put `X\X'` below. For `j in E ∩ X'` use the property for `E ∩ X'`; for `j in E\X'` the set `U_j` contains `X'` and spans `X`. (If the rank is 0, then `X' = ∅` and every map is a strong order map for `X`, as `∅` is the only independent set.) If the rank of `X'` is 1 or 2, take the direct sum of `Q|X'` with one or two pairs of parallel elements. It has rank 3 and is the union of two disjoint bases. From a strong order map for it we get one for `X'`: fix the values of `s` at the added elements, and delete these elements from the orders. So let `X` have rank 3 and be the union of two disjoint bases `T_0`, `T_1`. In this proof, *basis* means basis of `Q|X`.

*An exchange pair.* Let `e in T_0`. By the symmetric exchange property there is `f in T_1` such that `(T_0\{e}) ∪ {f}` and `(T_1\{f}) ∪ {e}` are bases. Let `Z = X\{e,f}`, a set with four elements. For `t in {e,f}` let `R_t` be the restriction of `Q/t` to `Z`. Then `T_0\{e}` and `T_1\{f}` are two disjoint bases of `R_t`, for `t = e` and for `t = f`. So `R_t` has rank 2 and no loops, and no three elements of `Z` are parallel to each other in `R_t`.

*Pairs.* Let `N_t` be the set of the pairs `{c,d} ⊆ Z` that are parallel in `R_t`. These are the pairs for which `{t,c,d}` is not a basis. Any two of them are disjoint. So there is a division `P_t` of `Z` into two pairs that contains `N_t`. If one division contains `N_e ∪ N_f`, we choose `P_e = P_f`. By construction:

(a) *If `c` and `d` are in different pairs of `P_t`, then `{t,c,d}` is a basis.*

For each `t` and each pair in `P_t` we fix a rule that chooses one element of the pair, according to the parity of the sum of the two values of `s` at the pair, and different elements for different parity. Let `D_t(s)` be the set of the two elements chosen from the two pairs of `P_t`. It depends only on the values of `s` on `Z`.

(b) *The rules can be fixed such that for all values of `s` on `Z` at least one of the sets `{f} ∪ D_e(s)` and `{e} ∪ D_f(s)` is a basis.* If `P_e = P_f`, both are bases, by (a). Otherwise we can write `Z = {x,y,z,w}`, `P_e = {xy, zw}`, `P_f = {xw, yz}`. If `{f} ∪ D_e(s)` is not a basis, then `D_e(s) in N_f ⊆ {xw, yz}`. If one value of `s` on `Z` is changed, exactly one of the two chosen elements changes. So whether `D_e(s)` is in `{xw,yz}` depends only on the parity of the sum of the four values, and it changes with this parity. In the same way, if `{e} ∪ D_f(s)` is not a basis, then `D_f(s) in {xy,zw}`, and this depends only on the same parity. If we exchange the two elements in the rule for one pair of `P_f`, the parity for which `D_f(s) in {xy,zw}` changes. So we can fix the rules such that the two cases belong to different parities.

*The orders.* Let `t = e` if `s_e + s_f` is even, and `t = f` if it is odd. The three highest elements of the order for `s` are the elements of `T(s) = {t} ∪ D_t(s)`, which is a basis by (a). The other elements are below, in any order. It remains to say which element of `T(s)` is the lowest of the three. Let `P_t = {{a,a'}, {b,b'}}`, with names fixed for each `t`. Then the lowest is

* `t`, if `s_e + s_a + s_b` is odd;
* the element chosen from `{a,a'}`, if `s_e + s_a + s_b` is even and `s_{a'} + s_{b'}` is even;
* the element chosen from `{b,b'}`, if `s_e + s_a + s_b` is even and `s_{a'} + s_{b'}` is odd.

*The test.* Let `E ⊆ X` be independent, so `|E| <= 3`, and let values on `X\E` be prescribed. If `j in E` is not in `T(s)`, then `U_j` contains the basis `T(s)`. So we only have to look at `j in E ∩ T(s)`.

*Case 1: `E` does not contain both `e` and `f`.* Then we can fix `s_e`, `s_f` such that `t not in E`: if one of `e,f` is in `E`, its value is free. Let `P_t` be as above.

If `E` contains none of the two pairs of `P_t`, we can fix the free values such that no chosen element is in `E`. Then `E ∩ T(s) = ∅`.

If `E` contains `{a,a'}`, it does not contain `{b,b'}`. First fix the values on `{b,b'}` such that the element `d` chosen from this pair is not in `E`. Then choose `s_a` and `s_{a'}` such that `s_e+s_a+s_b` and `s_{a'}+s_{b'}` are even. So `E ∩ T(s) = {j}`, where `j` is the element chosen from `{a,a'}`, and `U_j = {t,d}`. Let `j'` be the other element of `{a,a'}`. By (a), `{t,d,j'}` is a basis, and it is contained in `U_j ∪ (E\{j})`. If `E` contains `{b,b'}`, the argument is the same, with `s_{a'}+s_{b'}` odd.

*Case 2: `E = {e,f}`.* The values on `Z` are prescribed. By (b) there is `t in {e,f}` such that `D_t(s)` together with the other element of `{e,f}` is a basis. Choose `s_e` such that `t` is the lowest element of `T(s)`, and then `s_f` such that the parity of `s_e + s_f` gives this `t`. Then `E ∩ T(s) = {t}`, and `U_t ∪ (E\{t})` is this basis.

*Case 3: `E = {e,f,c}` with `c in Z`.* We take `t = e`. Let `c'` be the partner of `c` in `P_e`. Choose `s_c` such that `c'` is chosen from this pair, then `s_e` such that `e` is the lowest element of `T(s)`, and then `s_f` such that `t = e`. Then `E ∩ T(s) = {e}`. Let `d` be the element chosen from the other pair of `P_e`. The set `U_e ∪ (E\{e})` is `{c',d,f,c}`. The three elements `c,c',d` are not all parallel in `R_f`. So they have rank 2 in `R_f`, and `{f,c,c',d}` has rank 3. ∎

(The graph `K_4` shows why the pairs must depend on `t`: for no division of its six edges into three pairs all choices of one edge from each pair are spanning trees.)

**Lemma 5 (two disjoint bases, rank 4; the proof uses a computer).** *Let `X ⊆ V` have rank 4 in `Q`, and let `X` contain two disjoint bases of `Q|X`. Then `X` has a strong order map.*

*Proof.* As in Lemma 4 we may assume that `X` is the union of two disjoint bases `T_0`, `T_1`, so `|X| = 8`.

*Splitting.* Suppose that some nonempty `Y ⊆ X` of rank `b <= 3` has at least `2b` elements. As `|Y ∩ T_i| <= b`, the sets `Y ∩ T_0` and `Y ∩ T_1` are disjoint bases of `Q|Y`, and `|Y| = 2b`. So `T_0\Y` and `T_1\Y` are disjoint bases of the restriction of `Q/Y` to `X\Y`, which has rank `4-b <= 3` (and `b >= 1`). By Lemma 4 there are strong order maps for `Y` and for `X\Y` in `Q/Y`. Put `Y` above `X\Y`, and order both parts by these maps. This is a strong order map for `X`. For this we note: the condition in the definition holds for all sets `E`, not only for independent ones. Indeed, take a maximal independent `E' ⊆ E` and an `s` for `E'` with the values prescribed on `X\E` and arbitrary ones on `E\E'`. For `j in E'` the condition for `E'` implies the one for `E`, and for `j in E\E'` we have `j in cl(E') ⊆ cl(E\{j})`. Now let `E ⊆ X` be independent. For `j in E ∩ Y` use the map for `Y`. For `j in E\Y` the map for `X\Y` and the set `E\Y` give `j in cl(Y ∪ U_j ∪ (E\{j}))`, and `Y ⊆ U_j`.

So we may assume:

(c) *every `Y ⊆ X` of rank `b in {1,2,3}` has at most `2b-1` elements, and `X` has no loops.*

*The rule for four pairs.* Suppose that `X` can be divided into four pairs `{e_i,f_i}`, `i in Z_4`, such that all 16 sets with one element from each pair are bases. For `s in {0,1}^X` let `x_i = 2s_{e_i} + s_{f_i} in {0,1,2,3}`. Let `t_i = e_i` if `s_{e_i} = s_{f_i}`, and `t_i = f_i` otherwise. The four highest elements are `t_0,...,t_3`, in the following order. Let `i` be the sum of the `x_k` modulo 4. The lowest of the four is `t_i`. The second lowest is `t_{i+1}` if `x_i in {0,1}`, and `t_{i+2}` if `x_i in {2,3}`. The other two are above, in any order.

Let `E` be independent, `|E| <= 4`, with values on `X\E` prescribed. Let `I` be the set of all `i` with `{e_i,f_i} ⊆ E`; so `|I| <= 2`. For `i not in I` we can fix the values such that `t_i not in E`. Then `x_i` is fixed for `i not in I` and free for `i in I`. We can choose these values such that the `t_i`, `i in I`, are the lowest ones of the four. For `|I| = 1` choose `x_i` such that the sum is `i`. For `|I| = 2` we have `I = {i,i+1}` or `I = {i,i+2}` for some `i`; put `x_i = 0` or `x_i = 2`, and choose the other free value such that the sum is `i`. Now let `j in E`. If `j` is none of the `t_k`, then `U_j` contains the basis of all `t_k`. If `j = t_i`, then `i in I`, the `t_k` with `k not in I` are above `j`, and the other `t_k` are in `E`. So `U_j ∪ (E\{j})` contains all `t_k`, `k != i`, and the other element of the pair `{e_i,f_i}`. These four elements are a basis.

*The other matroids.* This is the part by computer. The program `research/artifacts/op-convex/rank4_enum.py` lists all matroids of rank 4 on 8 elements with (c), by adding one element at a time, and tests all 105 divisions into pairs. Up to isomorphism there are 44 matroids with (c) that have no division as above. (The reviewer confirmed this by another method, Burnside's lemma: there are 617 simple matroids of rank 4 on 8 elements, 515 of them satisfy (c), and 44 of these have no such division. These 44 give 213450 different matroids on `{0,...,7}`.) For each of them the file `research/artifacts/op-convex/strong_rank4_orders.txt` contains a strong order map, that is, 256 orders. The program `research/artifacts/op-convex/strong_rank4_check.py` tests the definition for each of them, for every independent `E` and all values on `X\E`. (The orders were found by a random search; only the test matters.) ∎

**Irreducible matroids.** We call `M` *irreducible* if it has no loops and no parallel elements and no nonempty `X ⊆ V` has a strong order map. By induction on the number of elements, Lemmas 1 and 2 give:

**(2)** *If every irreducible matroid of corank at most `r` has a full scheme, so has every matroid of corank at most `r` without loops.*

**(3)** *An irreducible matroid of corank `r` with `V != ∅` has fewer than `r(r+1)` elements.* Let `X ⊆ V` be a set for which `|V\X| + (r+1) rk_Q(X)` is smallest. For `Y ⊆ X`, comparison of `Y` with `X` gives `|X\Y| >= (r+1)(rk_Q(X) - rk_Q(Y))`. By Edmonds' theorem on disjoint bases, `X` contains `r+1` pairwise disjoint bases of `Q|X`, and `r+1 >= rk_Q(X)+1`. So `X` has a strong order map by Lemma 3, and `X = ∅`. As this holds for every `X` with the smallest value, `V` does not have the smallest value, and comparison of `∅` with `V` gives `d < (r+1)r`.

Put `κ(0) = 0`, `κ(a) = 2a - 1` for `a = 1, 2, 3, 4`, and `κ(a) = a^2 + a - 1` for `a >= 5`.

**(4)** *Let `M` be irreducible, `Y ⊆ V` and `a = rk_Q(Y)`. Then `|Y| <= κ(a)`.* We may assume `Y != ∅`. For `a >= 5` repeat the proof of (3) with `Y` in place of `V` and `a` in place of `r`. Let `a <= 4`. Let `X ⊆ Y` be a set for which `|Y\X| + 2 rk_Q(X)` is smallest. As in (3), `X` contains two disjoint bases of `Q|X`. By Lemmas 4 and 5, `X = ∅`. As this holds for every `X` with the smallest value, comparison of `∅` with `Y` gives `|Y| < 2a`.

**Lemma 6.** *Let `M` be irreducible of corank `r`, `B` a basis, `D = V\B`, and `c_j = |C(j,B)| - 1` for `j in D`. Then `c_j >= 2`, and*

* (i) *`d <= κ(|J|) + Σ_{j in D\J} (c_j + 1)` for every `J ⊆ D`;*
* (ii) *`Σ_{j in D} c_j >= 2(d-r)`.*

*Proof.* `c_j >= 2`, as `M` has no loops and no parallel elements. (i) By (4), `cl(J)` has at most `κ(|J|)` elements. As `D` is a basis of `Q`, `cl(J)` is the intersection of the sets `cl(D\{j})`, `j in D\J`. So an element of `V` outside `cl(J)` is in `D\J`, or it is an element `v` of `B` with `v not in cl(D\{j})` for some `j in D\J`, that is, `v in C(j,B)`. (ii) Let `v in B`. If `v in C(j,B)` for at most one `j in D`, then `v` is a loop of `Q` or parallel to `j` in `Q`, by the same description. This is impossible. So each of the `d-r` elements of `B` is counted at least twice. ∎

## Part 2: rank at most 3, and corank at most 4

**Rank at most 3.** *If the rank `n` of `M` is at most 3, `M` has a full scheme.* We use parts 3 and 4 of the scheme lemma. Let `N_0` be a basis. For `Y ⊆ V\N_0`, `|Y| = k <= n`, take `g_Y(z) = Σ_{i in N_0} z_iφ_i` with vectors `φ_i in F_2^Y` as follows: all `φ_i = 1` for `k = 1`; a basis of `F_2^Y` for `k = n`; the three nonzero vectors of `F_2^2` for `k = 2`, `n = 3`. If `F` is a basis with `F\N_0 = Y`, then `|N_0\F| = k`, and in each case the `φ_i`, `i in N_0\F`, span `F_2^Y`. The scheme in part 3 of the lemma has one order for each `s in {0,1}^V`.

**Corank at most 4.** By (2) it is enough to treat an irreducible `M` with `r <= 4` and `V != ∅`. By (4) for `Y = V`, `r >= 1` and `d <= 2r - 1`. So the rank `d - r` is at most `r - 1 <= 3`, and `M` has a full scheme. For `r <= 3` this uses only Lemma 4 and no computer. ∎

## Part 3: paving matroids

Let `M` be paving. If the rank is at most 3, use part 2. If the corank is 0, every map is a full scheme. In all other cases the proof of part 1 of [[op-hadwiger-zero-one-skeleton-gap]] attaches one order to each `s in {0,1}^V`, so it gives a full scheme. ∎

## Part 4: almost all matroids

By Section 1.1 of R. Pendavingh and J. van der Pol, *On the number of bases of almost all matroids*, https://arxiv.org/abs/1602.04763, the following holds for asymptotically almost all matroids on `{1,...,d}`: they are 3-connected (a theorem of Oxley, Semple, Warshauer and Welsh), and their rank is at most `d/2 + β√d` for each fixed `β > √(ln(2)/2)`. For `d >= 4` a 3-connected matroid has no loops and no parallel elements. With `β = 1` the corank `r` is at least `d/2 - √d`, and `(4/3)^r >= (4/3)^{d/2-√d} >= d + 2` for large `d`. So part 1 applies. ∎

## Part 5: the finite problem

By (2) it is enough to treat an irreducible `M` with `V != ∅`; let `r` be its corank and `n = d-r` its rank. If `r <= 4` or `n <= 3`, use part 2. So let `r >= 5` and `n >= 4`. We have `d < r(r+1)` by (3).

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

*`a = 0`.* By Lemma 6 (ii), `n <= r`. By (D) with `x = y = √2-1`, the right side of (5) is at most `1 + 1.763 r`.

*`a >= 1`.* By Lemma 6 (i), `n <= 2r + κ(a) - 3a`. We use (D) with `x = √5 - 2`, `y = (√5-1)/2`; here `x + y + xy = 1`, `ln(1/x) < 1.4437` and `ln(1/y) < 0.4813`. So the right side of (5) is at most `R_a(r) = 1 + 2.4063 r + 0.4813 (κ(a) - 3a)`.

For `r = 11` (the second row is rounded down, the third one up):

| `a` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `(4/3)^11 (9/8)^a` | 23.67 | 26.63 | 29.96 | 33.71 | 37.92 | 42.66 | 48 | 54 | 60.75 | 68.34 | 76.88 | 86.49 |
| bound for the right side | 20.40 | 26.51 | 26.03 | 25.55 | 25.07 | 34.21 | 38.54 | 43.84 | 50.10 | 57.31 | 65.50 | 74.64 |

Let `r` grow by one. For fixed `a` the left side grows by at least one third of its value, so by more than `7`, and the right side by less than `3`. For `a = r` the left side is `(3/2)^r`; from `(r,r)` to `(r+1,r+1)` it grows by `(3/2)^r/2`, which is more than `43` for `r = 11`, and the right side grows by `2.4063 + 0.4813(2r-1)`, which is less than `13` for `r = 11`. When `r` grows, the first number is multiplied by `3/2` and the second grows by less than 1. ∎

**(7)** *The case `5 <= r <= 10`.* Lemma 6 restricts the numbers `c_j`, `j in D`. If they are ordered, `c_1 <= ... <= c_r`, then `2 <= c_1`, `c_1 + ... + c_r >= 2n`, and `d <= κ(k) + Σ_{i <= r-k} (c_i+1)` for `k = 0,...,r`. For each `r` and each `d` with `r + 4 <= d < r(r+1)` the program `research/artifacts/op-convex/matroid_list.py` computes the smallest value of `L(B)` that these conditions and `c_r <= n` allow, and compares it with the right side of (5). For `n > r` it uses only the bound (H'), which can only make the value smaller.

The result: (5) holds for each `B` if `r = 9` or `r = 10`, and also for `5 <= r <= 8`, except possibly for the sizes in the table of the claim. The smallest difference of the two sides, over all sizes with `5 <= r <= 10`, is more than `0.2`. So rounding is not a problem.

By (6) and (7), `M` has a full scheme, or its size is in the table. If it is paving, use part 3. In all other cases `M` is in the finite list: it is irreducible, so it has no loops and no parallel elements, and (4) holds. So `M` has a full scheme by assumption. ∎

**Checks by program.** `research/artifacts/op-convex/strong_rank3_check.py` builds the orders of Lemma 4 and tests the definition of a strong order map. `research/artifacts/op-convex/matroid_num_check.py` checks the numbers in (6), the two simpler conditions of case 1 for `r < 60` and sample values of `d < 3000`, the bounds (H') and (G) against exact values of `p_B` in 120 random cases, and the formula for `N` for uniform matroids with `d <= 8`. `research/artifacts/op-convex/matroid_recursion.py` belongs to an earlier version of part 2, which treated the four-point line and the irreducible matroids of corank 3 one by one; its full schemes were tested without a failure. These are tests of the text, not part of the proof. The program in (7), and the programs and the table named in the proof of Lemma 5, are part of the proof.
