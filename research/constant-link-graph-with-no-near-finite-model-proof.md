---
rg: 2
id: constant-link-graph-with-no-near-finite-model-proof
kind: route
title: Encode a nonsofic group in one neighbourhood by counting triangles and tetrahedra
target: constant-link-graph-with-no-near-finite-model
requires:
  - finitely-presented-nonsofic-group-exists
---

Cayley graphs are `Cay(P,T)` with `T = T^(-1)`, `1` not in `T`, and edges `{g, gt}`; `P` acts by left translation. The *label* from `g` to `h` is
`g^(-1)h`.

## 1. The group and the element

Let `G` be a finitely presented nonsofic group.

**An element that dies.** Some `g_0 != 1` in `G` is killed by every homomorphism from `G` to a metric ultraproduct of finite symmetric groups with
the normalized Hamming distance. Suppose not. Then every `g != 1` has a constant `c_g > 0` such that for every finite `E` in `G` and `eps > 0` there is a
map `s` from `G` to a finite symmetric group with `d(s(e)s(e'), s(ee')) <= eps` on `E` and `d(s(g),1) >= c_g`. Given a finite set `F` of
nontrivial elements, take such maps for all `g` in `F`, replace each set by copies of itself so that all sizes agree, and take the disjoint union. This moves every
`g` in `F` on a fraction at least `c = min c_g/|F|`, a number that depends on `F` only, with error at most `eps`. The diagonal action on the `m`-th power
moves every `g` in `F` on a fraction at least `1-(1-c)^m`, with error at most `m eps`. Choose `m`, then `eps`: `G` is sofic, a contradiction.

**A triangular presentation.** Fix a finite presentation of `G`, without generators that are trivial in `G`, and let `A` be the ball of radius `R >= 1` about `1` in the word metric, without `1`, where `R` is at
least the length of every relator and of `g_0`. Then `A` is finite and symmetric, `g_0` is in `A`, and `G` is presented by the generators `A` and
all relations `ab = c` that hold in `G` with `a,b` in `A` and `c` in `A` or `c = 1`. Indeed the prefixes of a relator and of a geodesic word lie in `A` or are `1`, so
these relations express every element of `A` through the original generators and imply every relator.
Write `A' = A` together with `1`.

## 2. The generating set

Call an unordered pair `{b,c}` of different elements of `A'` *marked* if `b c^(-1)` is in `A`. List the marked pairs as `pi_1, ..., pi_k`. Let `F` be the free group with basis
`{x}`, `Y = Y_1 + ... + Y_k` and `W = sum over b in A' of W_b` (disjoint unions), with sizes `|Y_i| = m_i`, `|W_b| = n_b` chosen below. Let `P = G * F`. For `pi_i = {b,c}` put

`Delta_i = {b^(-1), c^(-1), x}`,  and for `b` in `A'` put `E_b = {1, bx}`.

Let `T_0` consist of `A` and all `bx` and `(bx)^(-1)`, `b` in `A'`. Let `T` consist of `T_0` and, with their inverses, all `u^(-1) y` for `y` in `Y_i`, `u` in `Delta_i`, and all
`u^(-1) w` for `w` in `W_b`, `u` in `E_b`. Then `T` is finite and symmetric, does not contain `1`, and generates `P`, which is finitely presented and infinite.
Let `Gamma = Cay(P,T)` and let `L = Gamma[T]` be the link of `1`. By translation every link is isomorphic to `L`. This is part 1.

The three labels of `Delta_i` are `bx`, `cx`, `bc^(-1)` and inverses, all in `T_0`. The vertex `y` in `Y_i` is adjacent to all of `Delta_i`, and `w` in `W_b` to all of `E_b`.

**Triangles of `Gamma`.** Write the labels around a triangle as `p,q,r` in `T` with `pqr = 1`. Every element of `T` contains at most one letter from `Y` and `W`, once. Exponent sums
vanish, so either no label contains such a letter, or exactly two contain the same letter `z`, with opposite signs, and the third is in `T_0`.

- *A letter `z` in `Y_i` or `W_b` occurs.* Rotate so that `r` is the label in `T_0`. If `p` contains `z^(-1)` and `q` contains `z`, then `p = z^(-1)u`, `q = u'^(-1)z` with `u,u'` in `Delta_i` (or `E_b`), and
  `r^(-1) = z^(-1) u u'^(-1) z` lies in `T_0`, whose elements do not contain `z`. This forces `u = u'` and `r = 1`, impossible. So `p = u^(-1)z` and `q = z^(-1)u'`, with `u != u'` since `r != 1`. The triangle is a translate of `{u, u', z}`, and the edge
  without `z` is the translate of `{u,u'}`.
- *No such letter, `x` occurs.* As the exponent sum of `x` vanishes and each label has at most one `x`, one label is `bx`, one is `(cx)^(-1)` and one is in `A`. In the cyclic order `bx, x^(-1)c^(-1)` the third label gives
  `bc^(-1)` in `A`, and the triangle is a translate of `Delta_i` with `pi_i = {b,c}`. In the other order `x^(-1)c^(-1)bx` would be in `A`, which forces `b = c`; impossible.
- *Otherwise* all labels are in `A`.

Call translates of the `Delta_i` *marked triangles*. In a marked triangle exactly one vertex is on two edges whose labels contain `x`. A translation from `Delta_i` to `Delta_j` therefore fixes `x`, so it is
trivial and `i = j`. In particular the `Delta_i` lie in different orbits and have trivial stabilizers.

**Tetrahedra.** For a triangle `D` let `K(D)` be the number of vertices adjacent to all three vertices of `D`.

- `m_i <= K(Delta_i) <= m_i + |T_0|`. Let `z` be a common neighbour. If one label `u^(-1)z`, `u` in `Delta_i`, contains a letter `l` of `Y` or `W`, then by the description of triangles so do all three, with the same letter
  and the same sign, because the labels inside `Delta_i` contain none. By that description `u^(-1)z = f(u)^(-1) l` for three elements `f(u)` of `Delta_j` or `E_b`. So `t = z l^(-1) = u f(u)^(-1)`
  does not depend on `u`. So `f` is injective, its three values cannot lie in the two-element set `E_b`, and `Delta_i = t Delta_j`. Hence `i = j`, `t = 1` and `z = l` is in `Y_i`. All `m_i` elements of `Y_i` occur. If no label contains such a letter, `z` is one of at most `|T_0|` vertices.
  (The letter `l` occurs with exponent `+1` in `u^(-1)z`: with exponent `-1` two labels `u^(-1)z = l^(-1)f`, `u'^(-1)z = l^(-1)f'` give `u^(-1)u' = l^(-1) f f'^(-1) l`, which is not in `T_0`.)
- If all labels of `D` are in `A`, then `K(D) <= |T_0|`: by the same argument a common neighbour reached through a letter would make `D` a translate of some `Delta_j`.
- If a letter `l` of `Y` or `W` occurs in `D`, then `K(D) <= 2|T_0|`. We may take `D = {u,u',l}`. For a common neighbour `z`, the triangle `{u,l,z}` has a label `u^(-1)l` containing `l`, so exactly one of `l^(-1)z`, `u^(-1)z` is
  outside `T_0`. Hence `z` is in `l T_0` or in `u T_0`.

Take `m_i = 3 i |T_0|`. Then the numbers `K(Delta_1), ..., K(Delta_k)` are different from each other and from `K(D)` for every unmarked triangle `D`. So:

(K) *if `D` is a marked triangle, `D'` any triangle of `Gamma` and `K(D) = K(D')`, then `D'` is a translate of `D`.*

**Edges.** Let `N(e)` be the number of common neighbours of the two ends of an edge `e`. A common neighbour of `1` and `a` in `A` involving a letter of `W` would give a translate of `{1,bx,w}` in which the edge without `w` has label in `A`; there is
none. So `N({1,a})` does not depend on the numbers `n_b`. For the edge `{1,bx}` the common neighbours involving a letter of `W` are exactly the `n_b` elements of `W_b`: if `{1,bx} = t{1,b'x}` then `t = 1` and `b = b'`, or `t = bx` and `bxb'x = 1`,
which is false. So `N({1,bx})` is `n_b` plus a number not depending on the `n`'s. Choose the `n_b` so that the numbers `N({1,bx})`, `b` in `A'`, are pairwise different and larger than all `N({1,a})`, `a` in `A`. Then:

(N) *the three edges of a marked triangle have three different values of `N`.*

## 3. Reading the labels in a finite graph

Let `H` be a finite graph. A vertex `v` is *good* if its link is isomorphic to `L`. Then there is an isomorphism `f_v` from `Gamma[T with 1]` to `H[N(v) with v]` with `f_v(1) = v`. In `H` define `N_H` of an edge and `K_H` of a triangle as the numbers of
common neighbours. If `v` is good, `N_H({v,f_v(t)})` is the degree of `f_v(t)` in the link of `v`, so it equals `N({1,t})`. Likewise `K_H({v,f_v(s),f_v(t)}) = K({1,s,t})` for a triangle `{1,s,t}`.

**Every `t` in `T_0` lies with `1` in a marked triangle `{1,t,t'}`.** For `a` in `A` the pair `{1,a}` is marked, with triangle `Delta = {1, a^(-1), x}`, and `a Delta = {1, a, ax}`. The second serves `a` and `ax`, the first serves `x`. Inverse labels
follow by translating another vertex to `1`.

**Lemma 1.** *`f_v(t)` does not depend on the choice of `f_v`, for `t` in `T_0`.* Let `alpha` be an automorphism of `Gamma[T with 1]` fixing `1`, and `{1,t,t'}` marked. By (K), `{1, alpha t, alpha t'} = h{1,t,t'}` for some `h` in `P`. By (N) and invariance of `N`, the edge `{1,alpha t}` is `h{1,t}` and
`{1,alpha t'}` is `h{1,t'}`. Their common vertex is `1` and also `h`. So `h = 1` and `alpha t = t`.

For good `v` and `t` in `T_0` write `v.t = f_v(t)`.

**Lemma 2.** *Let `{1,s,t}` be a marked triangle, `v` good, and `w = v.s`, `z = v.t` good. Then `w.(s^(-1)) = v` and `w.(s^(-1)t) = z`.*
Seen from `w`, the triangle `{v,w,z}` is `D' = f_w^(-1){v,w,z}`, which contains `1`. As `v` and `w` are good, `K(D') = K_H({v,w,z}) = K({1,s,t})`. By (K), `D' = h{1,s,t}`. Seen from `z` it is also a translate of `{1,s,t}`, so by (N) `N_H(zw) != N_H(zv) = N({1,t})`. In `D'` the edge `{1,f_w^(-1)(v)}` has value `N_H(vw) = N({1,s})`,
so it is `h{1,s}`. The edge `{1,f_w^(-1)(z)}` has a value different from this one and from `N({1,t})`, so it is `h{s,t}`. The common vertex is `1 = hs`. So `h = s^(-1)`, `f_w^(-1)(v) = h = s^(-1)` and `f_w^(-1)(z) = s^(-1)t`.

## 4. The contradiction

Suppose no `delta` works. Then there are nonempty finite graphs `H_n` (their sizes may stay bounded), with sets `X_n` of bad vertices, such that the sum of `1 + deg v` over `X_n` is `o(|V(H_n)|)`. The set of vertices in `X_n` or adjacent to `X_n` has size `o(|V(H_n)|)`. Good vertices have degree `|T|`. So for each fixed `j`
all but `o(|V(H_n)|)` vertices have only good vertices within distance `j`. Call these *`j`-deep*.

1. For `t` in `T_0` and a 1-deep `v`, `(v.t).t^(-1) = v`. This is Lemma 2 for a marked triangle containing `1` and `t`. In particular `v -> v.t` is injective on 1-deep vertices.
2. Let `a` be in `A` and `b, ab` in `A'`. The pair `{ab, b}` is marked, and `ab Delta = {1, a, abx}` for it. So `(v.a).(bx) = v.(abx)` for 1-deep `v`, by Lemma 2.
3. Let `ab = c` with `a,b` in `A`, `c` in `A'`, and let `v` be 3-deep; read `v.1 = v`. By 2 for `v.a` with the pair `(b,1)`, then for `v`, then for `v` with the pair `(c,1)`,
   `((v.a).b).x = (v.a).(bx) = v.(cx) = (v.c).x`; for `c = 1` the last equality is trivial. Both `(v.a).b` and `v.c` are 1-deep, so by 1 `(v.a).b = v.c`.

For `a` in `A` extend the injection `v -> v.a` of the 1-deep vertices to a permutation of `V(H_n)`. By 3 every relation of the presentation in Section 1 holds outside `o(|V(H_n)|)` vertices. So after replacing each permutation by its inverse, to turn a right action into a left one, we get a homomorphism from `G` to a
metric ultraproduct of the groups `Sym(V(H_n))`. For good `v` the vertex `v.g_0` is a neighbour of `v`, so it is not `v`. Hence `g_0` has a nontrivial image. This contradicts the choice of `g_0`. QED

## Checks and limits

- *Where bounded degree enters:* only in the first paragraph of Section 4. In the join of `L` with `M > |V(L)|` independent vertices no vertex is 1-deep.
- *Sofic input:* for residually finite `G` the same `Gamma` has finite quotients with every link equal to `L`, by subgroups of finite index avoiding a finite set. There `g_0` does not exist.
- *Not effective:* `delta` comes from a limit argument.
