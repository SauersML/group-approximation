---
rg: 2
id: expanding-covering-with-nonamenable-monodromy-group-proof
kind: route
title: "Marked copies that move every letter: twenty places see perpendicular parts of a vector, the average over their positions makes it calmer behind one place, again and again"
target: expanding-covering-with-nonamenable-monodromy-group
requires: []
---

Notation as in the target. Elements act from the left, `[a,b] = a b a^-1 b^-1`, and the *section* of `g` at a letter `x` is the automorphism `g|x` with `g(xw) = g(x) g|x(w)`. Letters are triples `(h, i)` with `h in H` and a place `i = (r, c)`. The *kind* of the place `(r,c)` is `r + c in Z/5`. There are 25 places, five of each kind, one of each kind in every row and in every column. `S = K u m(H)`.

`m` is a homomorphism: `m(q)m(q')` and `m(qq')` both take `(h,i)` to `(qq'h, i)`, and their sections there are `b(q)b(q')` and `b(qq')` with the same `b = b_(r+c)`, as the place `i` does not change; use induction on the length of words.

## 1. Work behind a place

For an automorphism `g` of the tree and a place `i` let `g_[i]` be the automorphism that does `g` behind each of the 60 letters `(h,i)`, `h in H`, and nothing elsewhere: `g_[i]((h,i)w) = (h,i)g(w)`. The map `g -> g_[i]` is an injective homomorphism, and for different places the images commute. If `z = (h_0,h_1,h_2) in K` and `z(r,c) = (h_1(r), h_2(c))`, then

    (1)   z g_[i] z^-1 = g_[z(i)].

For `q in H` let `n(q) = m(q) k_0(q)^-1`. This is in `G`. It fixes every letter, since `m(q)` and `k_0(q)` both take `(h,i)` to `(qh,i)`, and it does `b_(r+c)(q)` behind `(h,r,c)`. So

    (2)   n(q) = product over all places i of b_kind(i)(q)_[i],

and `n` is a homomorphism.

## 2. Contracting and regular

*Sections.* All sections of elements of `S` at letters are in `S`. So all sections of elements of `G` are in `G`.

*Contracting.* Write `g in G` as `p_0 m(q_1) p_1 ... m(q_k) p_k` with `p_j in K`, `q_j in H`. In a section of `g` at a letter each `p_j` becomes 1, and each `m(q_j)` becomes `m(q_j)`, an element of `K`, or 1. Join neighbours of the same type to one element of `m(H)` or of `K`. If `l` elements of `m(H)` are left, then at least `l - 1` of the `m(q_j)` have become elements of `K` that stand between them. So `2l - 1 <= k`. For `k >= 2` the number of elements of `m(H)` has become smaller, and for `k = 1` the section is in `S`. So the sections of `g` at all sufficiently long words are in the finite set `S`.

*With word lengths.* Let `l` be the word length for `S = K u m(H)`. In a shortest word for `g` no two neighbours are both in `K` or both in `m(H)`, because these are groups. So at most `(l(g) + 1)/2` of its factors are in `m(H)`. The other factors have trivial sections, and a section of an element of `m(H)` is an element of `S` or 1. So `l(g|x) <= (l(g) + 1)/2` for every letter `x`. This is the definition of contracting in the Kourovka Notebook, Problem 16.73, with `lambda = 1/2` and `C = 1`.

*Regular.* Let `g in G` fix the infinite word `x_1 x_2 ...`. For large `n` the section `s` of `g` at `x_1 ... x_n` is in `S`, and it fixes `x_(n+1) x_(n+2) ...`. If `s = m(q)`, then `q = 1`, since `m(q)` takes `(h,i)` to `(qh,i)`. If `s in K`, then `s` fixes the letter `x_(n+1)`, and its section there is 1. In both cases the section of `g` at `x_1 ... x_(n+1)` is 1, so `g` fixes all words that begin with `x_1 ... x_(n+1)`.

## 3. `G` contains its own copy behind each place

**(3)** *`g_[i] in G` for all `g in G` and all places `i`.*

*Making one place blank.* Let `i` and `i'` be different places and let `t in {0,1,2,3}`. There is `z in 1 x H x H` such that `z^-1(i)` has kind `t` and `z^-1(i')` has kind 4. For this choose first two places `j` of kind `t` and `j'` of kind 4 that lie in the same row, or in the same column, or neither, as `i` and `i'` do. This is possible: every row and every column contains one place of each kind, and at least three of the five places of kind 4 are neither in the row nor in the column of `j`. As `Alt(5)` takes any two different numbers to any two different numbers, there is `z` with `z(j) = i`, `z(j') = i'`.

By (1) and (2) the element `z n(q) z^-1` does `b_t(q)` behind the place `i`, and nothing behind `i'`.

*Iterated commutators.* We have `[(124),(135)] = (123)`, and all 3-cycles are conjugate in `Alt(5)`. So every 3-cycle is a commutator of two 3-cycles, and, replacing the first one again and again, every 3-cycle `q` is an iterated commutator `q = [...[[a_1, a_2], a_3], ..., a_24]` of 3-cycles. Let `i_1, ..., i_24` be the places different from `i`, and choose `z_1, ..., z_24` as above, so that `A_j = z_j n(a_j) z_j^-1` does `b_t(a_j)` behind `i` and nothing behind `i_j`. The `A_j` fix all letters. So the iterated commutator `[...[[A_1, A_2], A_3], ..., A_24]` can be computed behind each place separately. Behind `i` it is `b_t(q)`. Behind `i_j` it is 1, since one of the entries is 1. So `b_t(q)_[i] in G`.

The 3-cycles generate `H`. So `b_t(H)_[i]` is in `G` for `t = 0, 1, 2, 3`. As `m(H)`, `k_0(H)`, `k_1(H)`, `k_2(H)` generate `G`, this proves (3).

For a finite sequence `u = i_1 i_2 ... i_l` of places let `g_[u] = (...((g_[i_l])_[i_(l-1)])...)_[i_1]`, and `g_[u] = g` for the empty sequence. By (3) `g -> g_[u]` is an injective homomorphism from `G` to `G`, and `(g_[i])_[u] = g_[ui]`. The element `g_[u]` does `g` behind all words `(h_1,i_1)...(h_l,i_l)`.

*Transitive and self-replicating.* `K` is transitive on the letters, and `g_[i]` fixes the letter `(h,i)` and has the section `g` there. So every `g in G` is the section at `x` of an element of `G` that fixes `x`, for every letter `x`.

## 4. Behind some place it is calmer

Let `G` act by unitary operators on a Hilbert space. For a finite subgroup `A` of `G` let `e(A)` be the average of its elements. This is the orthogonal projection onto the vectors fixed by `A`. We write `A_[i]` for the group of all `g_[i]`, `g in A`.

**Lemma.** *There is a number `C`, the same for all unitary actions of `G`, with the following property. Let `v` be a vector fixed by `K`, and let `b = |v - e(m(H)) v|` be its distance from the vectors fixed by `m(H)`. Then there are a place `i` and a vector `v'` fixed by `K_[i]` with*

    |v' - v| <= C b      and      |v' - e(m(H)_[i]) v'| <= 0.7 b.

*Proof.* *Perpendicular parts.* As `v` is fixed by `k_0(H)`, we have `m(q)v = n(q)v` for all `q in H`. So `b` is also the distance of `v` from the vectors fixed by `n(H)`. Let `z in L = 1 x H x H`, and `N_z = z n(H) z^-1`. As `zv = v`, again `|v - e(N_z)v| = b`. Let `t = t(z,i)` be the kind of the place `z^-1(i)`. By (1) and (2) the element `z n(q) z^-1` does `b_t(q)` behind `i`. Let `J_z` be the set of the 20 places with `t(z,i) != 4`. For `i in J_z` let `A(z,i) = b_t(H)_[i]`, a finite subgroup of `G` by (3), and let `R(z,i)` be the product of the projections `e(A(z,j))` for all `j in J_z`, `j != i`. These projections commute with each other and with `e(A(z,i))`. Each element `z n(q) z^-1` is an element of `A(z,i)` times elements of the other groups `A(z,j)`, and `R(z,i)` absorbs these. So `R(z,i) e(N_z) = R(z,i) e(A(z,i))`, and so

    R(z,i) (1 - e(A(z,i))) v  =  R(z,i) (1 - e(A(z,i))) (1 - e(N_z)) v.

For fixed `z` the 20 operators `R(z,i)(1 - e(A(z,i)))` are projections onto pairwise perpendicular subspaces, because `R(z,j)` contains the factor `e(A(z,i))` if `j != i`. So, by Pythagoras,

    (4)   sum over i in J_z of |R(z,i) (1 - e(A(z,i))) v|^2  <=  |(1 - e(N_z)) v|^2 = b^2.

*Smoothing.* Fix `i`, and let `T_i` be the average of all `R(z,i)` with `z in L`, `i in J_z`; let `n_i <= 3600` be their number. They act behind other places than `i`. So `T_i` commutes with `g_[i]` for all `g in G`. We have `0 <= T_i <= 1` and `1 - R(z,i) <= n_i (1 - T_i)`. So for every natural number `p` and every vector `x`

    |(1 - R(z,i)) T_i^p x|^2 = <(1 - R(z,i)) T_i^p x, T_i^p x>  <=  n_i <(1 - T_i) T_i^(2p) x, x>  <=  (n_i / 2p) |x|^2,

as `(1 - s) s^(2p) <= 1/(2p)` for `0 <= s <= 1`. So `(1 - R(z,i)) T_i^p` and its adjoint `T_i^p (1 - R(z,i))` have norm at most `(n_i / 2p)^(1/2)`. Let `v_i = T_i^p v`. For `A = A(z,i)`

    (1 - e(A)) v_i = T_i^p (1 - e(A)) v = T_i^p R(z,i) (1 - e(A)) v + T_i^p (1 - R(z,i)) (1 - e(A)) v,

    (5)   |(1 - e(A(z,i))) v_i|  <=  |R(z,i) (1 - e(A(z,i))) v| + (1800/p)^(1/2) |(1 - e(A(z,i))) v|.

Every element of `S` moves `v` by at most `2b`: the elements of `K` fix `v`, and `m(q)` fixes `e(m(H))v`, which has distance `b` from `v`. By (3) there is a number `B` such that all elements of the finite groups `b_t(H)_[i]` are products of at most `B` elements of `S`. So `|(1 - e(A(z,i))) v| <= 2Bb`. So the last term in (5) is at most `(1800/p)^(1/2) 2Bb`. By (4) and the triangle inequality for sequences of 20 numbers we can fix `p`, which depends only on `B`, such that

    (6)   sum over i in J_z of |(1 - e(A(z,i))) v_i|^2  <=  1.02 b^2      for all z in L.

*The average over `z`.* `L` is transitive on the 25 places, and there are five places of each kind. So for every place `i` and every `t` the kind of `z^-1(i)` is `t` for exactly one fifth of all `z in L`. Let `d(i,t) = |(1 - e(b_t(H)_[i])) v_i|` for `t = 0, 1, 2, 3`. The average of (6) over `z in L` is

    (1/5) . sum over all 25 places i and t = 0,1,2,3 of d(i,t)^2  <=  1.02 b^2.

So there is a place `i` with `d(i,0)^2 + d(i,1)^2 + d(i,2)^2 + d(i,3)^2 <= 1.02 b^2 / 5`. Let `a = |(1 - e(K_[i])) v_i|`. The groups `k_0(H)`, `k_1(H)`, `k_2(H)` commute and their product is `K`. So `e(K_[i])` is the product of the three commuting projections `e(b_t(H)_[i])`, `t = 1, 2, 3`, and for commuting projections `1 - e e' e'' <= (1 - e) + (1 - e') + (1 - e'')`. So `a^2 <= d(i,1)^2 + d(i,2)^2 + d(i,3)^2`, and

    a^2 + d(i,0)^2 <= 1.02 b^2 / 5,       a + d(i,0) <= (2 . 1.02 / 5)^(1/2) b < 0.7 b.

Let `v' = e(K_[i]) v_i`. It is fixed by `K_[i]`, and its distance from the vectors fixed by `m(H)_[i]` is at most `|v' - v_i| + d(i,0) = a + d(i,0) < 0.7 b`.

*The distance from `v`.* `v'` comes from `v` by an average of products of at most `19p + 3` projections `e(b_t(H)_[j])`. Each of them moves `v` by at most `2Bb`, and projections do not increase distances. So `|v' - v| <= (19p + 3) 2B b`. QED

## 5. Not amenable

**Proposition.** *There is `d > 0` such that for every unitary action of `G` whose coefficients `<gv,w>` tend to 0 as `g` leaves the finite subsets of `G`, and every vector `v`, some `s in S` moves `v` by at least `d|v|`.*

*Proof.* Let every `s in S` move `v` by at most `E`. Let `v_0 = e(K)v`. Then `|v_0 - v| <= E`, and `v_0` has distance at most `2E` from the vectors fixed by `m(H)`, as `(1 - e(m(H))) v_0 = (1 - e(m(H))) (v_0 - v) + (1 - e(m(H))) v`. For a sequence `u` of places `G` acts on the same space also by letting `g` act as `g_[u]`, and this is again a unitary action. So we can apply the Lemma to `v_0` and the given action. It gives a place `i_1` and a vector `v_1`. Let `u_1 = i_1`. In the action through `g_[u_1]` the group `K` acts as `K_[u_1]`, which fixes `v_1`, and the distance of `v_1` from the vectors fixed by `m(H)` in this action is at most `0.7 . 2E`. So we can apply the Lemma to `v_1` and this action. It gives a place `i_2`; then we go on with `u_2 = i_1 i_2`, and so on. We get sequences `u_k` of length `k` and vectors `v_k`, fixed by `K_[u_k]`, with

    |v_k - v_(k-1)|  <=  C . 0.7^(k-1) . 2E,      so     |v_k - v| <= (1 + 7C) E   for all k.

Fix `s in K`, `s != 1`. As `s_[u_k]` fixes `v_k`, it moves `v` by at most `2(1 + 7C)E`, for every `k`. The elements `s_[u_k]`, `k = 1, 2, ...`, are different from each other, since `s_[u_k]` fixes all words of length `k` and moves some word of length `k + 1`. So `<s_[u_k] v, v>` tends to 0, and `|s_[u_k] v - v|^2 = 2|v|^2 - 2 Re <s_[u_k] v, v>` tends to `2|v|^2`. So `2^(1/2) |v| <= 2(1 + 7C)E`. QED

`G` is infinite. The coefficients of its regular representation on `l^2(G)` tend to 0. If `G` were amenable, there would be unit vectors in `l^2(G)` that all elements of `S` move by as little as one likes. If `G` had the Haagerup property, some unitary representation with coefficients tending to 0 would contain such vectors. Both are excluded by the Proposition.

## 6. The covering

*Sections 6 and 7 use two theorems as they are stated in the papers, and the standard facts on limit spaces in arXiv:2607.13776v2, Section 5.2; we did not check their proofs. Sections 1 to 5 need none of this.*

`G` acts faithfully on the tree, it is finitely generated, contracting and regular. By arXiv:2610.19260v1, Theorem 2.19 (see also arXiv:2607.13776v2, Theorem 5.21), it is (equivalent to) the iterated monodromy group of a locally expanding covering map `f : M -> M`, where `M = X_G / G` is its limit space, which is compact and metrizable. The degree of `f` is the number of letters, 1500. That theorem uses a general definition of the iterated monodromy group. In our case it is the usual one: as `G` is finitely generated and self-replicating, `X_G` is path-connected and locally path-connected (arXiv:2607.13776v2, Proposition 5.8), and so is `M`. `G` acts on `X_G` freely and properly, so `X_G -> M` is a covering with group `G`, and `pi_1(M)` maps onto `G`. The covering `f^n` is `(X_G x X^n)/G -> X_G/G`, where `X^n` is the set of words of length `n`, so a loop whose image in `G` is `g` acts on the fibre `X^n` as `g` does. QED

## 7. The dimension of `M`

*(This argument was found by the reader ga-cite-exist-ref-38.)* The points of `M` are the left-infinite words `... x_3 x_2 x_1` of letters, up to the following equivalence (arXiv:2607.13776v2, p. 17, from Nekrashevych, *Self-similar groups*, Proposition 3.2.6): `... x_2 x_1` and `... y_2 y_1` are equivalent if there are elements `g_1, g_2, ...` of the nucleus, here of `S`, with `g_n(x_n ... x_1) = y_n ... y_1` and `g_n = g_(n+1)|x_(n+1)` for all `n`. The section of an element of `K` at a letter is 1, and the section of `m(q)` at a letter of kind 0 is `m(q)`, at other letters an element of `K` or 1. So if some `g_n` is not 1, then `g_j = m(q)` for all `j > n`, with one `q != 1`, and `x_j` has kind 0 for all `j > n + 1`.

For `v in X^n` let `T_v` be the image in `M` of all words that end in `v`, a *tile* of level `n`. It is compact, there are finitely many tiles of level `n`, they cover `M`, and their diameters tend to 0 as `n` grows. Let `W_n` be the set of all words whose letters `x_j`, `j > n + 1`, have kind 0, and `D_n` its image in `M`. If a point is in two different tiles `T_v`, `T_v'` of level `n`, then it comes from two words with `g_n(v) = v'`, so `g_n != 1`, and the point is in `D_n`.

*`D_n` has dimension 0.* `H` acts on `W_n`: apply `m(q)` to `x_j ... x_1` for large `j`; the results fit together, since the section of `m(q)` at a letter of kind 0 is `m(q)`. This action is continuous, and two words of `W_n` give the same point of `M` exactly if they are in one orbit. So `D_n` is the quotient of a compact space of dimension 0 by a finite group, and this has dimension 0.

*`M` has dimension 1.* Let `y in M`. Let `U_n` be the complement of the union of all tiles of level `n` that do not contain `y`. It is an open neighbourhood of `y`, and it is contained in the union of the tiles that contain `y`. So these neighbourhoods get arbitrarily small. A boundary point of `U_n` is in a tile that contains `y` and in a tile that does not. So the boundary is in `D_n`, and `dim M <= 1`. As `M` is connected and has more than one point (otherwise `X_G`, a connected covering of `M`, would be one point, and the infinite group `G` could not act freely on it), `dim M = 1`. QED

## Remark: the first construction

The first version of this page (commit 48e75682a) had another group with the same properties, of degree `60 . 5^14`. There all generators were copied to `3^9` places by words of at most 135 generators. The average over the positions of the marked places, which makes the present group so much smaller, is due to `three-marked-letters-are-not-amenable` (agent gem-ladder), and so is the idea to use iterated commutators of conjugates with different blank places in Section 3.
