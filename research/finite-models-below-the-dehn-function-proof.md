---
rg: 2
id: finite-models-below-the-dehn-function-proof
kind: route
title: Follow a word through a family of almost commuting maps, one for each reduced word in the letters of the other factor
target: finite-models-fill-loops-below-the-dehn-function
requires: [kazhdan-almost-commutants-repair-linearly]
---

Fix permutations of a finite set `X` with `N` points for the letters in `S` and `T`, and let `e` be the largest `d(r)` for the relators `r` of `G`. Words act from the left: in `w = l_n ... l_1` the letter `l_1` acts first. Letters are elements of `S` and `T` and their inverses. We use the notation `gr(W)`, `P(W)`, `B` of `kazhdan-almost-commutants-repair-linearly` for the group `L`, and its constant `C_0`. As each relator of `L` moves at most `eN` points, `|B| <= |R_L| e N`.

**1. A family of maps.** Let `F` be the free group on `T`. For each `v in F` we construct a bijection `W_v` between two subsets of `X` such that `W_1` is the identity of `X` and, with a constant `C_1` that depends only on `<S | R_L>`,

(a) `P(W_v) <= C_0 |B| <= C_1 e N` for all `v`;

(b) `|gr(t W_v) triangle gr(W_(tv))| <= C_1 e N` for all `v` and all letters `t` in `T` or inverse to one in `T`.

*Perimeter of `tW`.* Let `W` be a bijection between two subsets of `X`. Then

(c) `P(tW) <= P(W) + 2|S| e N`.

Indeed `gr(tW) = (1 x t) gr(W)`. For `s in S` the set `(1 x t)(s x s) gr(W)` has the distance `|gr(W) triangle s gr(W)|` from `gr(tW)`. It consists of the points `(sx, tsWx)`, and `(s x s) gr(tW)` consists of the points `(sx, stWx)`. These are different only if `Wx` is one of the at most `eN` points at which `ts` and `st` differ (for `t` inverse to a letter of `T` this number is the same, since `[s,t^-1]` is conjugate to the inverse of `[s,t]`). This gives at most `2eN` for each `s`.

*Construction.* We use induction on the length of the reduced word `v`. `W_1` is the identity, and `P(W_1) = 0`. If `tv` is longer than `v`, let `W_(tv)` be the bijection that part 1 of the repair lemma gives for `tW_v`. Then (a) holds for `tv`, and by (c)

`|gr(tW_v) triangle gr(W_(tv))| <= C_0 P(tW_v) <= C_0 (C_0 |R_L| + 2|S|) e N`.

This is (b) if `tv` is longer than `v`. If it is shorter, put `v' = tv`; then `v = t^-1 v'` is longer than `v'`, and `|gr(tW_v) triangle gr(W_(v'))| = |gr(W_v) triangle gr(t^-1 W_(v'))|`, since `1 x t` is a permutation of `X x X`. So (b) holds in all cases.

**2. Following a word.** Let `w = l_n ... l_1` be a word. For `x in X` let `(q_0,p_0) = (x,x)` and

- `(q_i,p_i) = (l_i q_(i-1), l_i p_(i-1))` if `l_i` is a letter of the first kind (`S`),
- `(q_i,p_i) = (q_(i-1), l_i p_(i-1))` if `l_i` is a letter of the second kind (`T`).

Then `(q_n,p_n) = (w_S x, w x)`. Let `v_i in F` be the element given by the letters of the second kind among `l_i ... l_1`. We claim that

(d) `(w_S x, w x) in gr(W_(w_T))` for all but at most `n C_1 e N` points `x`.

We have `(q_0,p_0) in gr(W_1)`. If (d) fails for `x`, there is a first `i` such that `(q_i,p_i)` is not in `gr(W_(v_i))`. Then `(q_(i-1),p_(i-1))` is a point of `gr(W_(v_(i-1)))` that is mapped out of `gr(W_(v_i))` by the step `i`. By (a) or (b) there are at most `C_1 e N` such points: for a letter of the first kind `v_i = v_(i-1)`, and we use `|gr(W) \ l^-1 gr(W)| <= P(W)`. Since `q_(i-1)` is the image of `x` under a permutation that depends only on `w` and `i`, each such point comes from at most one `x`. This proves (d).

The word `w_T w_S` has the same length `n`, the same subword `w_S` of letters of the first kind and the same `w_T`. So (d) holds for it too: `(w_S x, w_T w_S x) in gr(W_(w_T))` for all but at most `n C_1 e N` points `x`. The graph of a map has at most one point with a given first coordinate. So `w x = w_T w_S x` for all but at most `2 n C_1 e N` points. This is the first statement, with `C = 2 C_1`.

If `w` is trivial in `G`, then `w_S` is trivial in `L` and `w_T` is trivial in `M`. So `d(w_S) <= A_L(n) e`, `d(w_T) <= A_M(n) e`, and `d(w) <= C n e + d(w_T w_S) <= (C n + A_L(n) + A_M(n)) e`. This is the second statement.

**3. The area of [u, z^n].** Let `u` be a word in the letters of `S`. Suppose that `u z^n u^-1 z^-n` is, in the free group on `S` and `z`, a product of `K` conjugates of relators and their inverses. We show that at least `n |u|_L` of the factors come from the relators `[s,z]`. We may assume that `u` is not trivial in `L`.

Take a diagram over the presentation, a finite planar 2-complex with boundary word `u z^n u^-1 z^-n`, with at most as many cells of each type (van Kampen). Each cell of type `[s,z]` has exactly two edges with the letter `z`, and the cells of type `R_L` have none. So the cells of type `[s,z]` are arranged in strips, which cross edges with the letter `z`. A strip that starts at an edge of the boundary ends at another edge of the boundary, and all edges it crosses point to the same side of the strip. So it joins two edges of the boundary that are read in opposite directions, that is, an edge of the part `z^n` with an edge of the part `z^-n`. So `n` different strips lead from the part `z^n` to the part `z^-n`. (A strip without cells would be an edge that belongs to both parts; the next paragraph shows that this does not occur.)

Map the diagram to the Cayley graph of `G`, with the start of the boundary word at `1`. The vertices of the part `z^n` go to `u z^i`, and those of the part `z^-n` to `z^j`. A side of a strip is a path whose label is a word in the letters of `S`, of length equal to the number of cells in the strip. It leads from some `u z^i` to some `z^j`, so its label is equal to `u^-1` in `L`, and it has length at least `|u|_L`. Different strips have no cell in common. So there are at least `n |u|_L` cells of type `[s,z]`.

If `L` is infinite, for each `n` there is an element of length `n` in `L`. Let `u` be a shortest word for it. The word `[u,z^n]` has length `4n` and area at least `n^2`.

**4. The example.** A lattice in the linear group `Sp(k,1)` is finitely generated and linear, so it is residually finite (Malcev). A cocompact lattice acts properly and cocompactly on the quaternionic hyperbolic space, so it is word-hyperbolic and infinite, and hyperbolic groups are finitely presented with linear Dehn function. `Sp(k,1)`, `k >= 2`, and its lattices have property (T) (Kostant; Kazhdan). Torsion-free cocompact ones exist by Borel and Selberg. The product of two residually finite groups is residually finite. For the upper bound of the Dehn function of `L x Z`: sorting a trivial word of length `n` needs at most `n^2` commutators of letters, and then a trivial word of `L` of length at most `n` is left. The upper bound for `A(n)` is statement 2 with `A_L(n) <= Dehn_L(n) <= C n` and `A_Z(n) = 0`.

**5. The lower bound.** Let `L` be infinite and residually finite. Then `L` has a finite quotient `Q` with at least four elements. Choose a letter or a word `u` whose image in `Q` is not trivial; we write `u` for the image too. Choose `q'` in `Q` different from `1`, `u` and `u^-1`, and put `q = 1`. Then neither `uq` nor `uq'` is in `{q,q'}`. Let `n >= 1`, `X = Q x Z/n`, let `L` act on the first coordinate by multiplication from the left, and let `z` be the transposition of `(q,0)` and `(q',0)`, followed by the shift `(a,i) -> (a,i+1)`.

The relators of `L` hold exactly. A letter `s` of `L` commutes with the shift, so `sz` and `zs` differ at most at the four points that are moved by the transposition or by its conjugate under `s`. So `e <= 4/|X|`. For `0 <= i < n` the word `z^n` maps `(q,-i)` to `(q',n-i)` and `(q',-i)` to `(q,n-i)`, and it maps `(a,-i)` to `(a,n-i)` for all other `a`, since each point meets the level `0` exactly once in `n` steps. So `u z^n` maps `(q,-i)` to `(uq',n-i)`, and `z^n u` maps it to `(uq,n-i)`. These are different points, and in the same way for `(q',-i)`. So `d([u,z^n]) >= 2n/|X| >= (n/2) e`, and `e > 0` because `[u,z^n]` is trivial in `G` and `d([u,z^n]) > 0`. The length of `[u,z^n]` is `2n + 2|u|`, with `u` fixed. This proves statement 3. QED
