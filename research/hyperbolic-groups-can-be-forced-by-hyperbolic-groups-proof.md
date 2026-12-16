---
rg: 2
id: hyperbolic-groups-can-be-forced-by-hyperbolic-groups-proof
kind: route
title: "Fill K by a hyperbolized cone, glue in a hyperbolic group that finite quotients do not see, and put the result into a rigid group"
target: hyperbolic-groups-can-be-forced-by-hyperbolic-groups
requires:
  - every-fg-group-embeds-in-a-qi-rigid-group
  - torsion-free-non-residually-finite-hyperbolic-group
---

External inputs.

(H) *Relative strict hyperbolization* (I. Belegradek, https://arxiv.org/abs/math/0509490, Sections 2 and 4 and Theorem 1.1). Let `C` be a finite connected simplicial complex and `X` a nonempty connected subcomplex. Let `P` be `C` with a cone on `X` attached, with cone point `o`. There are a finite connected complex `H(P)` and a map `h : H(P) -> P`, onto in integral homology (it has degree one on every simplex), such that `h` maps a small open cone neighbourhood `O` of the point `h^(-1)(o)` homeomorphically to a cone neighbourhood of `o`, and `O` is the whole inverse image of `h(O)` (the inverse image of `o` is one point, so this holds for all small neighbourhoods). Put `R = H(P) \ O` and let `dR` be the boundary of `O`. Then `h` maps `dR` homeomorphically to a copy of `X`; the map `pi_1(dR) -> pi_1(R)` is injective; `R` is a finite connected simplicial complex, and it is aspherical if `X` is; and if `pi_1(X)` is infinite, then `pi_1(R)` is hyperbolic relative to `pi_1(dR)`.

(O) A finitely generated group that is hyperbolic relative to a hyperbolic group is hyperbolic (D. Osin, *Relatively hyperbolic groups*, Mem. Amer. Math. Soc. 179 (2006), Corollary 2.41).

(C) Let `A, B` be hyperbolic groups with isomorphic infinite cyclic subgroups, one of which is malnormal in its group. The amalgam over it is hyperbolic (M. Bestvina and M. Feighn; O. Kharlampovich and A. Myasnikov, https://arxiv.org/abs/math/9605205, Theorem 2). In a torsion-free hyperbolic group maximal cyclic subgroups are malnormal.

(D) Let `K` be finitely presented and `G` hyperbolic. Up to conjugacy there are only finitely many subgroups of `G` that are images of `K` under homomorphisms that do not factor through a homomorphism of `K` onto a nontrivial amalgam or an HNN extension over a finite group (M. Gromov, *Hyperbolic groups*, Theorem 5.3.C'; T. Delzant, *L'image d'un groupe dans un groupe hyperbolique*, Comment. Math. Helv. 70 (1995); we quote it from F. Dahmani, https://arxiv.org/abs/math/0210421, page 1).

## 1. A hyperbolic filling

**Lemma 1.** Let `X` be a finite connected aspherical simplicial complex whose fundamental group `K` is infinite and hyperbolic. There is a finite connected aspherical simplicial complex `R` that contains a subdivision of `X` such that `pi_1(X) -> pi_1(R)` is injective, `pi_1(R)` is hyperbolic, and `H_k(X) -> H_k(R)` is zero for all `k >= 1`.

*Proof.* Homology has integer coefficients. Apply (H) to the pair `(C, X)`, where `C` is the cone on `X`. By (O) `pi_1(R)` is hyperbolic. It remains to look at homology. Let `R' = P \ h(O) = h(R)`, with boundary `dR'`, a copy of `X`. Then `R'` deformation retracts to `C`, so it is contractible.

The map `h_* : H_(k+1)(R, dR) -> H_(k+1)(R', dR')` is onto: by excision and because cone neighbourhoods are contractible, it is the map `H_(k+1)(H(P)) -> H_(k+1)(P)`, which is onto. As `R'` is contractible, the boundary map `H_(k+1)(R', dR') -> H_k(dR')` is onto for `k >= 1`. And `h : dR -> dR'` is a homeomorphism. So the boundary map `H_(k+1)(R, dR) -> H_k(dR)` is onto too. By the exact sequence of the pair `H_k(dR) -> H_k(R)` is zero. QED

**Lemma 2.** Let `K` be a nontrivial torsion-free hyperbolic group. There is a torsion-free hyperbolic group `M` that contains `K` such that every central extension of `M` with abelian kernel `A` splits over `K`: if `p : D -> M` is the projection, there is a homomorphism `sigma : K -> D` with `p sigma = id`.

*Proof.* `K` acts freely and cocompactly on a contractible Rips complex, so it is the fundamental group of a finite aspherical simplicial complex `X` (a subdivision of the quotient). Apply Lemma 1 to `X`, giving `R_1`, and then to `R_1`, giving `R_2`. Let `K_1` and `M` be their fundamental groups, so `K < K_1 < M`. They are torsion-free, because `R_1` and `R_2` are finite-dimensional and aspherical. All these complexes are aspherical, so the maps `H_k(K) -> H_k(K_1) -> H_k(M)` in group homology are both zero for `k = 1, 2`.

Let `c` in `H^2(M; A)` be the class of the extension. The sequence `0 -> Ext(H_1, A) -> H^2( ; A) -> Hom(H_2, A) -> 0` is natural. The restriction of `c` to `K_1` goes to `0` in `Hom(H_2(K_1), A)`, because `H_2(K_1) -> H_2(M)` is zero. So it comes from `Ext(H_1(K_1), A)`. Its restriction to `K` comes from the image of this element in `Ext(H_1(K), A)`, which is `0`, because `H_1(K) -> H_1(K_1)` is zero. So `c` restricts to `0` on `K`. QED

## 2. Hidden from finite index

**Lemma 3.** Let `Q` be a torsion-free hyperbolic group that is not residually finite. Every nontrivial torsion-free hyperbolic group `M` is a subgroup of a torsion-free hyperbolic group `S` such that every subgroup of finite index in `S` contains `M`.

*Proof.* Let `q` be a nontrivial element of `Q` that lies in all subgroups of finite index. Let `x_1, ..., x_n` be different nontrivial elements that generate `M`, let `M_0 = M * <t>` with `t` of infinite order, and `y_0 = t`, `y_i = x_i t` for `i >= 1`. The `y_i` generate `M_0`, which is torsion-free and hyperbolic.

(a) *Each `<y_i>` is a maximal cyclic subgroup of `M_0`.* This is clear for `t`. For `i >= 1` the element `y_i` is cyclically reduced of length 2 in the free product. If it is conjugate to `v^k` with `v` cyclically reduced, then `v` does not have length 1, because then `v^k` would lie in a factor. So `v` has length at least 2, `v^k` has length at least `2|k|`, and `|k| = 1`.

(b) *Nontrivial powers of `y_i` and `y_j`, `i` not `j`, are not conjugate in `M_0`.* Powers of `t` have cyclic length 1. If `y_i^a` and `y_j^b` with `i, j >= 1` are conjugate, then their cyclically reduced forms agree up to rotation; the letters `t^(+-1)` give the same sign for `a` and `b`, and the other letters give `x_i = x_j`.

Let `S` be the group that we get from `M_0` by gluing `n+1` copies `Q_0, ..., Q_n` of `Q`, one after the other, where `q` in `Q_i` is identified with `y_i`. We show that each step gives a hyperbolic group. Let `S'` be the group before the step number `j`; it is the fundamental group of a star of groups with centre `M_0` and leaves `Q_i`, `i < j`. Let `T` be its tree and `w` the vertex fixed by `M_0`. A nontrivial power of `y_j` fixes no edge at `w`, because by (b) it is not conjugate in `M_0` into `<y_i>`, `i < j`. So it fixes only `w`. If `g y_j^a g^(-1) = y_j^b`, `a` not `0`, `g` in `S'`, then this element fixes `w` and `gw`, so `gw = w` and `g` is in `M_0`. By (a) and (C) `g` is in `<y_j>`. So `<y_j>` is malnormal in `S'`, and by (C) the next group is hyperbolic. It is torsion-free. So `S` is torsion-free and hyperbolic.

Let `S_1` be a subgroup of finite index in `S`. The group `S_1 n Q_i` has finite index in `Q_i`, so it contains `q`, that is `y_i`. This holds for all `i`. So `M_0`, and hence `M`, lies in `S_1`. QED

## 3. Proof of Theorem 1

We may assume that `K` is not trivial. Take `M` for `K` as in Lemma 2. Let `Q` be a torsion-free hyperbolic group that is not residually finite (`torsion-free-non-residually-finite-hyperbolic-group`), and let `S` be the group of Lemma 3 for `M`. By `every-fg-group-embeds-in-a-qi-rigid-group` there is a torsion-free hyperbolic group `G` that contains `S` and is rigid from far away. (Torsion-free hyperbolic groups have finite classifying spaces.)

Let `H` be a finitely generated group quasi-isometric to `G` and `L = QI(G)`. There are a finite normal subgroup `N` of `H` and an isomorphism of `H/N` with a subgroup of finite index in `L`, by the consequence stated there. Let `H_1` be the centralizer of `N` in `H`. It has finite index in `H`, so its image `H_1'` in `L` has finite index in `L`. As `S < G < L`, the group `S n H_1'` has finite index in `S`. By Lemma 3 it contains `M`. Let `D` be the inverse image of `M` in `H_1`. The kernel of `D -> M` is `N n H_1`, which is central in `H_1`. So `D` is a central extension of `M`, and by Lemma 2 there is a homomorphism `sigma : K -> D < H` with `p sigma = id`. It is injective. QED

## 4. Proof of Theorem 2

As `G` is hyperbolic and residually finite, it has a torsion-free subgroup of finite index, because it has only finitely many conjugacy classes of finite subgroups. If we find the subgroup in there, we are done. So we may assume that `G` is torsion-free.

A one-ended group is not an amalgam or an HNN extension over a finite group in a nontrivial way (this is the easy half of the theorem of Stallings). So an injective homomorphism `K -> G` does not factor through such a splitting: if it did, the first map would be an isomorphism of `K` with an amalgam or HNN extension over a group whose image in `G` is finite, so over a finite group. By (D) the subgroups of `G` isomorphic to `K` form finitely many conjugacy classes. Let `K_1, ..., K_m` be representatives (if there are none, there is nothing to prove), and choose `1 != k_i` in `K_i`. As `G` is residually finite, it has a normal subgroup `H` of finite index that contains none of the `k_i`. If a subgroup of `H` were isomorphic to `K`, it would be `g K_i g^(-1)` for some `g` and `i`, and `g k_i g^(-1)` would lie in `H`, so `k_i` too, a contradiction. QED

## 5. Proof of Theorem 3

From the second statement to the first: a subgroup of finite index in `G` is quasi-isometric to `G`, so by Theorem 2 `G` is not residually finite.

From the first to the second: by I. Kapovich and D. Wise, *The equivalence of some residual properties of word-hyperbolic groups*, J. Algebra 223 (2000), there is then a nontrivial hyperbolic group `Q` without proper subgroups of finite index (we know this theorem from quotations, for instance in G. Niblo and B. Williams, https://arxiv.org/abs/math/0209185). `Q` is infinite, because the trivial subgroup of a finite group has finite index. So `Q` has an element `q` of infinite order, and `q` lies in all subgroups of finite index of `Q`. Take `M` for `K` as in Lemma 2 and repeat the proof of Lemma 3 with this `Q` and `q`. The torsion of `Q` does no harm: (a) and (b) are about the torsion-free group `M_0`; the group `<y_j>` is malnormal in `S'` by the action on the tree and by (a) in `M_0`; and (C) needs malnormality only on this side. So we get a hyperbolic group `S`, perhaps with torsion, such that every subgroup of finite index contains `M`. By `every-fg-group-embeds-in-a-qi-rigid-group` `S` lies in a hyperbolic group `G` that is rigid from far away, and the rest of Section 3 holds word for word: it uses that `K` and `M` are torsion-free, but not that `S` or `G` is. QED

## 6. The remaining statements

*Corollary.* Let `K` be a torsion-free hyperbolic group without `Prop`, and `G` as in Theorem 1.

*No universal hyperbolic group.* A hyperbolic group acts properly and cocompactly on a contractible Rips complex of some finite dimension `n`, so its torsion-free subgroups have cohomological dimension at most `n`. The fundamental groups of closed hyperbolic manifolds of dimension `n + 1` have cohomological dimension `n + 1`. QED
