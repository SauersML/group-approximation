---
rg: 2
id: contracting-branch-groups-not-fp-above-limit-dim-proof
kind: route
title: Taking sections at a deep vertex pushes a Rips complex into an m-dimensional complex, so it kills homology in degree m+1, but branching gives a section
target: contracting-branch-groups-not-fp-above-limit-dim
requires: []
---
**Conventions.** Left actions. `g(vw) = g(v) g|_v(w)`, so `(gh)|_v = g|_{h(v)} h|_v` and `g|_{vw} = (g|_v)|_w`.
`N` is the nucleus: finite, symmetric, contains 1, and for each finite `S` in `G` there is `n(S)` with `s|_u in N` for all
`s in S`, `|u| >= n(S)`. `D_v` is the stabilizer of `v`, and `psi_v: D_v -> G`, `h -> h|_v`, is a homomorphism.
`Rips(G,S)` for a finite symmetric `S` containing 1: the simplicial complex on the set `G` whose simplices are the finite
sets `F` with `g^-1 g' in S` for all `g, g' in F`. `G` acts from the left.

**Step 1: sections are equivariant.** Put `phi_v(g) = g|_{g^-1(v)}`. For `h in D_v`:
`phi_v(hg) = (hg)|_{g^-1(v)} = h|_v g|_{g^-1(v)} = psi_v(h) phi_v(g)`.
For `s in G`: `phi_v(gs) = g|_{g^-1(v)} . s|_u` with `u = s^-1 g^-1(v)`, `|u| = |v|`.
So for `|v| >= n(S)` the map `phi_v` is a simplicial map `Rips(G,S) -> Rips(G,N)`, equivariant along `psi_v`.

**Step 2: down to dimension m.** `G` acts properly and cocompactly on its limit `G`-space `XX`, a locally compact
metrizable space with `XX/G` = limit space, so `dim XX = m`. (Nekrashevych, *Self-similar groups*, Chapter 3;
used as in arXiv:2304.11232, which writes right actions. These facts need only the finite nucleus.) It is the union of compact tiles `T_g = g T`, `g in G`,
and `T_g` meets `T_h` exactly if `g^-1 h in N`. For each `v` there is a continuous map `Phi_v: XX -> XX` with
`Phi_v(hp) = psi_v(h) Phi_v(p)` for `h in D_v`, and the images of tiles become uniformly small as `|v|` grows.

- *A cover.* Each point `x` has an open neighbourhood `U_x`, relatively compact, invariant under its finite stabilizer
  `G_x`, with `gU_x` disjoint from `U_x` for `g` not in `G_x`. The images in `XX/G` have a finite open refinement `V_j` of
  order at most `m+1`. The translates `g(p^-1(V_j) cap U_{x_j})` form a `G`-invariant open cover `UU` of `XX` of order at
  most `m+1`; two translates with the same `j` are equal or disjoint.
- *Its nerve* `Y` has dimension at most `m`. `G` acts on it simplicially, cocompactly, with finite stabilizers, and an
  element that fixes a simplex fixes its vertices.
- *The map.* The tiles `T_{gn}`, `n in N`, all meet `T_g`, so the image of their union is small too. By
  cocompactness (a Lebesgue number) there is `k` such that for `|v| = k` and every `g` some member of `UU` contains
  `Phi_v(union of T_{gn}, n in N)`. Choose such a member `U(g)` with `U(hg) = psi_v(h) U(g)` for `h in D_v`; this is
  possible because `D_v` acts freely on `G`. If `{g_0,...,g_j}` is a simplex of `Rips(G,N)`, then `g_0 in g_i N` for all
  `i`, so `Phi_v(T_{g_0})` lies in every `U(g_i)`. So they span a simplex of `Y`.

Together: for every finite `S` there is `n_1(S)` such that for every `v` with `|v| >= n_1(S)` there is a simplicial map
`f_v: Rips(G,S) -> Y`, equivariant along `psi_v`. (Write `v = v'v''` with `|v''| = k`, and use `psi_v = psi_v'' psi_v'`.)

**Step 3: a map that vanishes.** Suppose `G` is of type `FP_{m+1}` over `Q`. Let `P_*` be a resolution of `Q` by projective
`QG`-modules with `P_j` finitely generated for `j <= m+1`. A chain map from `P_*` to the chains of the full simplex on the
set `G` carries `P_j`, `j <= m+1`, into the chains of `Rips(G,S)` for one finite `S`. `C_*(Y;Q)` consists of projective
`QG`-modules, since the stabilizers are finite, so there is a chain map `C_*(Y;Q) -> P_*` over the identity of `Q`.
For `|v| >= n_1(S)` compose:

    P_{<=m+1} -> C_*(Rips(G,S)) -> C_*(Y;Q) -> P_*      (the middle map is f_v, semilinear along psi_v).

This is a chain map over the identity of `Q`, and it is zero in degree `m+1`, because `C_{m+1}(Y;Q) = 0`. It extends to all
degrees, because `P_*` is exact and its members are projective over `QD_v`. So it computes `psi_v` in homology, and:

(*) for every `QG`-module `M` the map `H_{m+1}(D_v; psi_v^*M) -> H_{m+1}(G; M)` induced by `psi_v` is zero.

**Step 4: branching gives a section.** `k -> k@v` is a homomorphism `K -> D_v`, and `psi_v(k@v) = k`. So the map
`H_{m+1}(K;M) -> H_{m+1}(G;M)` induced by the inclusion factors through (*), and is zero for every `QG`-module `M`. Let
`M'` be a `QK`-module and `M = Ind_K^G M'`. The composition `H(K;M') -> H(K;M) -> H(G;M) = H(K;M')` (Shapiro) is the
identity. So `H_{m+1}(K;M') = 0` for every `M'`: the homological dimension of `K` over `Q` is at most `m`.

**Step 5: but K contains large powers.** `K` contains a finitely generated infinite group `B`. If `hd_Q(B) = 0`, then the
trivial module `Q` is flat and finitely presented over `QB`, so projective, so `B` is finite. So `H_1(B;L) != 0` for some
`L`. For `q = |X|^l > m` the elements `b@u`, `|u| = l`, generate `B^q` inside `K`. By Künneth
`H_q(B^q; L^{(x)q})` contains `H_1(B;L)^{(x)q} != 0`. So `hd_Q(K) >= q > m`. Contradiction. QED
