---
rg: 2
id: matrix-type-bmw-lattices-are-sofic-proof
kind: route
title: Two height functions, labels that change by translations, and windows on which the lattice is virtually a product
target: matrix-type-bmw-lattices-are-sofic
requires:
  - elek-szabo-sofic-permanence
---

Notation is that of the target. All groups act on the left.

## 0. The square complex

Let `S` be the square complex with one vertex, one directed horizontal loop for each `v_1` in `V_1`, one directed vertical loop for
each `v_2` in `V_2`, and for each `(v_1,v_2)` one square with

```text
bottom v_1,   left v_2,   top a v_1 + b v_2,   right c v_1 + d v_2,                                     (SQ)
```

horizontal edges directed from left to right and vertical edges from bottom to top. Its fundamental group is `Gamma`. Each of the maps

```text
(v_1,v_2) -> (bottom,left),   (bottom,right),   (top,left),   (top,right)
```

is a bijection onto `V_1 x V_2`: the first is the identity, the second because `d` is bijective, the third because `a` is, the fourth is
`M`. So the link of the vertex is the complete bipartite graph on the `2|V_1|` horizontal and `2|V_2|` vertical directions, without double
edges, and the universal cover of `S` is a product `T_1 x T_2` of regular trees of degrees `2|V_1|` and `2|V_2|` (Burger--Mozes; Wise,
*Complete square complexes*). `Gamma` acts on it by deck transformations, simply transitively on vertices. It preserves the factors, the
directions of all edges and the labels in `V_1` and `V_2` of all horizontal and vertical edges.

Opposite edges of a square have the same direction. So the edges of `T_1` and `T_2` are directed, `Gamma` preserves these directions, and
at each vertex of `T_i` there are `|V_i|` outgoing and `|V_i|` incoming edges. As `T_i` is a tree there is a height
`beta_i : V(T_i) -> Z` that grows by 1 along each directed edge. For `g` in `Gamma` the number `h_i(g) = beta_i(g y) - beta_i(y)` does not
depend on the vertex `y`, and `h = (h_1,h_2) : Gamma -> Z^2` is a homomorphism. It is surjective because `Gamma` is transitive on
`V(T_1) x V(T_2)`. Put `N = ker h`.

## 1. Labels change by translations

For `t` in `V(T_1)` and an edge `f` of `T_2` let `l_t(f)` in `V_2` be the label of the vertical edge `{t} x f`. For a vertex `x` of `T_2` and
`m >= 1` let `Up_m(x)` be the set of directed paths of length `m` in `T_2` that start at `x`, and `Down_m(x)` the set of those that end at
`x`. Reading labels edge by edge gives, for each `t`, bijections `l_t : Up_m(x) -> V_2^m` and `l_t : Down_m(x) -> V_2^m`, because the
outgoing (incoming) vertical edges at each vertex of `T_1 x T_2` are labelled bijectively by `V_2`.

**Lemma 1.** For each `m` there is an automorphism `D` of the group `V_2^m`, the same for all `x`, `t`, `t'`, such that for all `x`, all `t,t'` in `V(T_1)` and
`s = beta_1(t') - beta_1(t)`, the maps `l_{t'}` and `D^s l_t` on `Up_m(x)` differ by a constant element of `V_2^m`. The same
holds for `Down_m(x)`, with another automorphism.

*Proof.* First let `t -> t'` be a directed edge of `T_1`. Let `P = (f_1,...,f_m)` be in `Up_m(x)` with vertices `x = x_0,...,x_m`. Write
`u_j = l_t(f_j)`, `u'_j = l_{t'}(f_j)`, and let `w_j` be the label of the horizontal edge `(t -> t') x {x_j}`. The square over `f_j` has bottom
`w_{j-1}`, left `u_j`, top `w_j`, right `u'_j`. By (SQ)

```text
w_j = a w_{j-1} + b u_j,        u'_j = c w_{j-1} + d u_j.
```

So `u'_j = d u_j + (a combination of u_1,...,u_{j-1} through fixed homomorphisms) + c a^{j-1} w_0`. The linear part `D` in `u` is lower
triangular with the automorphism `d` on the diagonal, so it is an automorphism of `V_2^m`, and it depends only on `m`. The rest depends
only on `w_0`, the label of `(t -> t') x {x}`, and not on `P`.

For `Down_m(x)` number the edges so that `f_1` ends at `x`, and let `x_j` be the start of `f_j`. Now the square over `f_j` has top `w_{j-1}`,
left `u_j`, bottom `w_j`, right `u'_j`, so

```text
w_j = a^{-1}(w_{j-1} - b u_j),        u'_j = c w_j + d u_j = c a^{-1} w_{j-1} + (d - c a^{-1} b) u_j.
```

The homomorphism `d - c a^{-1} b` is injective: if it kills `u`, then `M(-a^{-1} b u, u) = 0`, so `u = 0`. Since `V_2` is finite it is
bijective, and the argument ends as before.

For general `t,t'` follow the path from `t` to `t'` in `T_1`. Each step applies `D` or `D^{-1}` and adds a constant that does not depend on
`P`. The total linear part is `D^s`. QED

**Corollary 1.** Let `g` in `Gamma` fix the vertex `x` of `T_2`, let `h_1(g) = 0`, and let `m >= 1`. If `g` fixes one element of `Up_m(x)`, it
fixes every element of `Up_m(x)`. The same holds for `Down_m(x)`.

*Proof.* Choose `t` in `V(T_1)`. Labels are invariant, so `l_{gt}(gQ) = l_t(Q)` for all `Q`. Since `beta_1(gt) = beta_1(t)`, Lemma 1 gives a
constant `e` with `l_{gt} = l_t + e`. So `l_t(gQ) = l_t(Q) - e` for all `Q`. If `gP = P` for one `P`, then `e = 0`, so `l_t(gQ) = l_t(Q)` and
`gQ = Q` for all `Q`. QED

**Symmetry.** Exchanging the roles of the two directions replaces `(V_1,V_2,a,b,c,d)` by `(V_2,V_1,d,c,b,a)`, which satisfies the same
hypotheses. So Corollary 1 also holds for `T_1`: if `g` fixes `t` in `V(T_1)`, `h_2(g) = 0`, and `g` fixes one directed path of length `m`
starting (ending) at `t`, it fixes all of them.

## 2. Windows

Let `k` in `Z`, `m >= 1`, and let `Y` be a connected component of the subgraph of `T_2` spanned by the vertices of height in `[k,k+m]`.

**Lemma 2.** Let `g` in `N` fix a directed path of length `m` in `Y`. Then `g` fixes `Y` pointwise.

*Proof.* Call a directed path of length `m` in `Y` *full*. It starts at height `k` and ends at height `k+m`. A directed path of length `m` that
starts at height `k` and meets `Y` lies in `Y`. Every vertex of `T_2` has outgoing and incoming edges, so every edge of `Y` lies on a full path.
As `Y` is connected and has an edge, any two full paths are joined by a finite sequence of full paths in which consecutive ones share a vertex.

So it is enough to show: if `g` fixes the full path `P` and the full path `Q` shares the vertex `w` with `P`, then `g` fixes `Q`. Write
`P = P_1 P_2` and `Q = Q_1 Q_2`, cut at `w` (one of the two pieces is a single vertex if `w` is an end of the paths). Then `R = Q_1 P_2` is a full path, and `P,R` are both in `Down_m(y)`, where `y` is the end of `P`.
As `g` fixes `y` and `P`, it fixes `R` by Corollary 1. Now `R` and `Q` are both in `Up_m(z)`, where `z` is the start of `Q`. As `g` fixes `z` and
`R`, it fixes `Q`. QED

The same holds for `T_1`, by symmetry.

Fix a vertex `(t_0,x_0)` with both heights 0. For `n >= 1` let `X_n` be the component of `t_0` in the subgraph of `T_1` spanned by the vertices
of height in `[-n,n]`, and `Y_n` the component of `x_0` in the subgraph of `T_2` defined in the same way. All heights in `[-n,n]` occur in
`X_n` and in `Y_n`, because every vertex has outgoing and incoming edges. Put

```text
Lambda_n = { g in N : g X_n = X_n and g Y_n = Y_n }.
```

**The union of the `Lambda_n` is `N`, and `Lambda_n` is contained in `Lambda_{n+1}`.** Elements of `N` preserve heights, so they permute the
components for each `n`. If `g X_n = X_n`, then `g X_{n+1}` is a component that meets `X_{n+1}`, so it equals `X_{n+1}`; the same for `Y`. If `g`
is in `N`, then for large `n` the paths from `t_0` to `g t_0` and from `x_0` to `g x_0` have heights in `[-n,n]`, so `g X_n` meets `X_n` and
`g Y_n` meets `Y_n`, and `g` is in `Lambda_n`.

## 3. `Lambda_n` contains a product of two finitely generated free groups with finite index

*Orbits.* `Lambda_n` acts freely on the vertices of `X_n x Y_n`. If `(t,x)` and `(t',x')` are two such vertices with equal heights, the unique
`g` in `Gamma` with `g(t,x) = (t',x')` is in `N`, and `g X_n` meets `X_n`, `g Y_n` meets `Y_n`, so `g` is in `Lambda_n`. So

```text
two vertices of X_n x Y_n are in one Lambda_n-orbit exactly when their pairs of heights agree.                    (O)
```

*Kernels.* Let `K` be the subgroup of the elements of `Lambda_n` that fix `Y_n` pointwise, and `K'` the subgroup of those that fix `X_n`
pointwise. Both are normal in `Lambda_n`, and `K` and `K'` meet trivially because the action on vertices is free. So they commute and
`K K'` is the direct product `K x K'`.

*`K` is free of finite rank and has finitely many orbits on the vertices of `X_n`.* Let `x` be a vertex of `Y_n` of height `-n`. The stabilizer
`(Lambda_n)_x` acts on the set `Up_{2n}(x)`, which has `|V_2|^{2n}` elements and consists of paths in `Y_n`. The stabilizer of one of these
paths fixes `Y_n` pointwise, by Lemma 2 with `m = 2n`. So `K` has index at most `|V_2|^{2n}` in `(Lambda_n)_x`. The group `(Lambda_n)_x` acts
freely on the vertices of the tree `X_n`, since an element that fixes `t` and `x` is trivial. It inverts no edge, since it preserves heights. By
(O) it has exactly `2n+1` orbits of vertices on `X_n`, one for each height. As `X_n` is locally finite, the quotient graph is finite. So
`(Lambda_n)_x` is free of finite rank, and so is its subgroup `K` of finite index, which has finitely many orbits on the vertices of `X_n`.

*In the same way* `K'` is free of finite rank and has finitely many orbits on the vertices of `Y_n`.

*Finite index.* `K` acts trivially on `Y_n` and `K'` trivially on `X_n`, so `(kk')(t,x) = (kt,k'x)`. So `K K'` has finitely many orbits on the
vertices of `X_n x Y_n`. As `Lambda_n` acts freely on them, `K K'` has finite index in `Lambda_n`.

With section 2 this proves item 1.

## 4. Soficity

A direct product of two free groups is residually finite, and a group with a residually finite subgroup of finite index is residually finite. So
each `Lambda_n` is residually finite, hence sofic. By `elek-szabo-sofic-permanence`, `N` is sofic as a directed union (direct limit) of sofic
groups, and `Gamma` is sofic because `N` is a sofic normal subgroup and `Gamma/N = Z^2` is amenable. This is item 2.

## 5. The two kernels

`L_1` and `L_2` are normal in `Gamma`, and they meet trivially because `Gamma` acts freely on vertices. So `L_1 L_2 = L_1 x L_2`.

*For a vertex `x` of `T_2` let `N_x` be its stabilizer in `N`. Then `N_x/(N_x ∩ L_1)` is an abelian group whose exponent divides that of `V_2`.* Fix `t` in
`V(T_1)`. By the proof of Corollary 1 there is for each `g` in `N_x` and each `m` an element `e_m(g)` of `V_2^m` with `l_t(gQ) = l_t(Q) - e_m(g)` for all `Q` in
`Up_m(x)`. Then `l_t(gg'Q) = l_t(Q) - e_m(g') - e_m(g)`, so `e_m` is a homomorphism from `N_x` to `V_2^m`. The same holds for `Down_m(x)`. Let `g` be a
commutator of two elements of `N_x`, or the `r`-th power of an element, where `r` is the exponent of `V_2`. Then all these homomorphisms kill `g`, so `g` fixes every path in
`Up_m(x)` and in `Down_m(x)`, for every `m`. So it fixes a directed path of length `2m` with midpoint `x`. By Lemma 2, `g` fixes pointwise the component of `x` in the
subgraph of `T_2` spanned by the heights that differ from that of `x` by at most `m`. The union of these components over all `m` is `T_2`, so `g` is in `L_1`.

*Item 3.* Take `K`, `K'` as in section 3. `K` is finitely generated and lies in `N_x` for each vertex `x` of `Y_n`. So `K/(K ∩ L_1)` is a finitely generated abelian group of finite
exponent, hence finite. By symmetry `K'/(K' ∩ L_2)` is finite. `K` is infinite, because it has finitely many orbits on the vertices of the tree `X_n`, which is infinite: as
`|V_1| >= 2`, every vertex of `X_n` has at least two neighbours in `X_n`. So `L_1` is infinite, and so is `L_2`, because `|V_2| >= 2`. The group `(K ∩ L_1)(K' ∩ L_2)` has finite index in `K x K'`, so it has finite index in `Lambda_n`. Hence the image of `Lambda_n` in
`Gamma/(L_1 x L_2)` is finite. The image of `N` is the increasing union of these finite groups, so it is locally finite. It is normal, and the quotient by it is a quotient of
`Gamma/N = Z^2`, so it is abelian. QED

**Remark.** Constants may be added in (SQ): `top = a v_1 + b v_2 + p`, `right = c v_1 + d v_2 + q` with fixed `p` in `V_1` and `q` in `V_2`. The corner maps stay bijective, and in the proof of
Lemma 1 the new terms go into the part that does not depend on the path. The rest of the proof does not change. This remark is not part of the claim.
