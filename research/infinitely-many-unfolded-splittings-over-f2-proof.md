---
rg: 2
id: infinitely-many-unfolded-splittings-over-f2-proof
kind: route
title: Arcs across an annulus whose two boundary circles carry two different root extensions of the same free group
target: infinitely-many-unfolded-splittings-over-f2
requires: []
---

All trees are simplicial, and groups act on them without inversions. A group
**splits over** `E` if it acts on a tree with one orbit of edges, no global fixed
point, and `E` as the stabilizer of an edge. Such a tree has no proper invariant
subtree. A group has property FA if each of its actions on a tree has a fixed
point. Quotients of groups with FA have FA.

## 1. The building blocks

Let `D_1 = <A, s, s' | s^2 = s'^2>`, with the subgroups

`P_1 = <A, s>`, `P_1' = <A, s'>`, `N = <A, s^2>`.

Then `D_1` is the amalgam of the free groups `P_1` and `P_1'` over `N`, and `N` is
free of rank 2 and a proper subgroup of both. `D_1` is torsion-free. It is not
free, since it contains the Klein bottle group `<s, s' | s^2 = s'^2>` and hence
`Z^2`.

**Lemma 1.** `D_1` is a subgroup of a finitely presented torsion-free group `V_1` with
property FA such that `D_1 ∩ w D_1 w^{-1} = 1` for all `w ∈ V_1` outside `D_1`.

*Proof.* Let `Δ` be the fundamental group of a closed orientable hyperbolic 3-manifold `M`
that contains no incompressible surface. Such manifolds exist: all but finitely many Dehn
surgeries on the figure-eight knot give one (Thurston, *The geometry and topology of
three-manifolds*, Theorem 4.7 and the corollary of Theorem 4.11). The group `Δ` is hyperbolic and torsion-free. It has FA: if the
fundamental group of a closed orientable irreducible 3-manifold acts on a tree without
inversions and without a global fixed point, the manifold contains an incompressible surface
(Culler and Shalen, *Varieties of group representations and splittings of 3-manifolds*, Annals
117, 1983, Proposition 2.3.1, after Stallings, Epstein and Waldhausen). Every `f ∈ Δ`, `f ≠ 1`,
is a hyperbolic isometry of hyperbolic 3-space. Let `E(f)` be the stabilizer of its axis in
`Δ`. It acts properly on the axis and is torsion-free, so it is infinite cyclic. Two
elements are *commensurable* in a group if nonzero powers of them are conjugate there.

*(a) `Δ` has two nontrivial elements that are not commensurable in `Δ`.* Commensurability is
an equivalence relation on the nontrivial elements. Suppose all of them are commensurable to
one element `f`, which we may take as a generator of `E(f)`. Let `h` be a generator of some
`E(h)`. If `h^k = g f^m g^{-1}` with `k, m` nonzero, the axis of `h` is `g` times the axis of `f`,
so `E(h) = g E(f) g^{-1}` and `h = g f^{±1} g^{-1}`. Then `M` has only one primitive closed
geodesic up to orientation. But a closed hyperbolic manifold has infinitely many: the closed
orbits of its geodesic flow are dense in the unit tangent bundle, and finitely many of them
form a closed set that is not everything.

*(b) For such elements `f_1, f_2` one has `E(f_1) ∩ E(f_2) = 1`.* An element `e ≠ 1` of the
intersection has a nonzero power in common with `f_1` and one in common with `f_2`, since both
groups are infinite cyclic. Then `f_1` and `f_2` have a common nonzero power and are
commensurable.

*(c) `Δ` is a suitable subgroup of `D_1 * Δ`* in the sense of Osin (*Small
cancellations over relatively hyperbolic groups and embedding theorems*, Annals 172,
2010). The group `D_1 * Δ` is hyperbolic relative to `D_1`. As `Δ` is a free factor,
`g Δ g^{-1} ∩ Δ = 1` for `g ∉ Δ`, and no element of `Δ` other than `1` is conjugate
into `D_1`. So `f_1` and `f_2` are hyperbolic in the sense of that paper. If nonzero powers of
them are conjugate in `D_1 * Δ`, they are conjugate in `Δ`, so `f_1` and `f_2` are not
commensurable in `D_1 * Δ`. An element `g` with `g f_i^n g^{-1} = f_i^{±n}` for some
`n >= 1` lies in `Δ`, hence in `E(f_i)`. By (b), `Δ` is suitable.

By Theorem 2.4 of that paper, applied to the generators of `D_1`, there is a
surjection from `D_1 * Δ` onto a group `V_1` that is injective on `D_1`, maps `D_1`
into the image of `Δ`, and makes `V_1` hyperbolic relative to the image of `D_1`. So
`V_1` is a quotient of `Δ` and has FA. By part 5 of the same theorem every element of finite
order in `V_1` is the image of one in `D_1 * Δ`, which is torsion-free. So `V_1` is torsion-free.
It is finitely presented because `D_1` is (Osin, *Relatively hyperbolic groups*, Memoirs
AMS 843, 2006, Corollary 2.41). In a relatively hyperbolic group `D_1 ∩ w D_1 w^{-1}` is finite for `w ∉ D_1` (same place,
Proposition 2.36), and `D_1` is torsion-free. ∎

**Lemma 2.** Let `X ∈ {P_1, P_1'}`, `Y ∈ {P_1, P_1', N}`, `w ∈ V_1`. If
`X ⊂ w Y w^{-1}`, then `Y = X` and `w ∈ X`.

*Proof.* `D_1 ∩ w D_1 w^{-1}` contains `X ≠ 1`, so `w ∈ D_1`. In the Bass–Serre
tree of `D_1 = P_1 *_N P_1'` the group `X` is the stabilizer of a vertex `x`. It
fixes no edge at `x`, since the stabilizers of these edges are the conjugates of
`N` in `X`, and these are proper. So `x` is the only fixed point of `X`. The group
`w Y w^{-1}` fixes an edge if `Y = N`, and otherwise the vertex `wy`, where `y` is
the vertex with stabilizer `Y`. The first is impossible. In the second case
`wy = x`. The two types of vertices are not exchanged, so `Y = X`, `y = x`, and
`w` fixes `x`. ∎

Exchange the roles of the two generators of `N`: let
`D_2 = <u, u', B | u^2 = u'^2>`, `P_2 = <u, B>`, `P_2' = <u', B>`, with the
subgroup `<u^2, B>`. Then `D_2 ≅ D_1`, and there is a group `V_2 ⊃ D_2` as in
Lemma 1, with the analogue of Lemma 2. We identify `<u^2, B>` with `N` by

`A = u^2`, `B = s^2`.

## 2. The group

Let `W = V_1 *_N V_2`. In `W` consider

`C_0 = <P_1, P_2>`, `C' = <P_1', P_2'>`.

Since `P_1` and `P_2` contain `N`, the group `C_0` is the amalgam `P_1 *_N P_2`.
This is `<A, s, u, B | A = u^2, B = s^2>`, the free group on `u` and `s`. In the
same way `C'` is the free group on `u'` and `s'`. Let

`G = <W, c | c s' c^{-1} = s, c u' c^{-1} = u>`.

It is the HNN extension of `W` with `c C' c^{-1} = C_0`. It is finitely
presented. It is torsion-free, because `V_1` and `V_2` are and because amalgams and HNN
extensions of torsion-free groups are torsion-free. We note:

- `c P_1' c^{-1} = P_1` and `c P_2' c^{-1} = P_2`;
- `c` commutes with `A = u^2 = u'^2` and with `B = s^2 = s'^2`, so with all of
  `N`. As `c` has infinite image in `Z`, the subgroup `<A, c>` is `Z^2`.

Let `τ` be the identity on `V_1` and on `c`, and conjugation `v ↦ c v c^{-1}` on
`V_2`. This respects the relations: `c` centralizes `N`, and the relation
`c u' c^{-1} = u` is conjugated by `c`. So `τ` is an endomorphism, and the
analogous map with `c^{-1}` is its inverse. Put

`C_k = τ^k(C_0) = <P_1, c^k P_2 c^{-k}>`.

Then `G` is an HNN extension with associated subgroup `C_k`, and `C_k` is free of
rank 2. This is part 5 and the first half of part 2.

## 3. The tree of the splitting over `C_0`

Let `T_0` be the Bass–Serre tree of `G = W*_{C'}`, `p` the vertex with stabilizer
`W`, and `ε = [p, cp]`. The stabilizer of `ε` is `W ∩ c W c^{-1} = C_0`.

**Lemma 3.** In `T_0` the group `P_1` fixes `ε` and no other edge, and the same
holds for `P_2`.

*Proof.* Let `X ∈ {P_1, P_1'}`, `K ∈ {C_0, C'}` and `w ∈ W` with
`X ⊂ w K w^{-1}`. We show that `w ∈ K` and that `(X, K)` is `(P_1, C_0)` or
`(P_1', C')`. Let `S` be the Bass–Serre tree of `W = V_1 *_N V_2`, `v` the vertex
with stabilizer `V_1`, and `S_K ⊂ S` the Bass–Serre tree of `K`, which contains
`v`. Let `Y = K ∩ V_1`; this is `P_1` for `K = C_0` and `P_1'` for `K = C'`. The
group `X` fixes `v` and maps the subtree `w S_K` to itself. So it fixes the path
from `v` to `w S_K`. If `v` is not in `w S_K`, then `X` fixes an edge at `v` and
lies in a conjugate of `N` in `V_1`, against Lemma 2. So `v ∈ w S_K`. The vertices
of `S_K` of the type of `v` are the `K`-translates of `v`, so `v = w κ v` with
`κ ∈ K`. Put `w' = w κ ∈ V_1`. Then
`X ⊂ V_1 ∩ w' K w'^{-1} = w' Y w'^{-1}`, and Lemma 2 gives `X = Y` and
`w' ∈ X ⊂ K`. Hence `w ∈ K`.

The edges of `T_0` at `p` are the `w ε`, with stabilizer `w C_0 w^{-1}`, and the
`w c^{-1} ε`, with stabilizer `w C' w^{-1}`, for `w ∈ W`. By what we showed, `P_1`
fixes only `ε` among them, and `P_1'` fixes only `c^{-1} ε`. Applying `c` to the
last statement, `P_1` fixes only `ε` among the edges at `cp`. The set of fixed
points of `P_1` is a subtree that contains `ε`, so it is `ε`. For `P_2` exchange
the indices 1 and 2. ∎

**Lemma 4.** If `g C_m g^{-1} ⊂ C_0` for some `g ∈ G` and `m ∈ Z`, then `m = 0` and
`g ∈ C_0`.

*Proof.* `C_m` fixes the edge `g^{-1} ε`. It contains `P_1`, so `g^{-1} ε = ε` and
`g ∈ C_0`. It contains `c^m P_2 c^{-m}`, whose only fixed edge is `c^m ε`. So
`c^m ε = ε` and `m = 0`. ∎

**Part 3.** If `C_k` and `C_l` are conjugate, apply `τ^{-l}`: then `C_{k-l}` and
`C_0` are conjugate, and `k = l` by Lemma 4.

**Part 4.** By `τ` it is enough to treat `C_m` with `|m| >= 2` in the tree `T_0`.
By Lemma 3 the fixed point sets of `P_1` and of `c^m P_2 c^{-m}` are `ε` and
`c^m ε`. These are disjoint, so `C_m` has no fixed point.

## 4. No splitting over virtually abelian groups

Let `G` split over `E`, with tree `T`. By FA there are vertices `p_1, p_2` of `T`
fixed by `V_1` and `V_2`. Every translate of `p_1` by one of the generators in
`V_1`, `V_2`, `c` is joined to `p_1` by translates of the paths `[p_1, p_2]` and
`[p_1, c p_1]`. So the `G`-translates of these two paths form an invariant
subtree, which is all of `T`. The path `[p_1, p_2]` is fixed by `N`. The point
`p_1` is fixed by `P_1` and by `P_1'`, so `c p_1` is fixed by `c P_1' c^{-1} = P_1`.
Hence `[p_1, c p_1]` is fixed by `P_1`, which contains `N`. So the stabilizer of
every edge of `T` contains a conjugate of `N`. As `N` is free of rank 2, `E` is not
virtually abelian. This is part 1.

## 5. The splittings are unfolded

By `τ` it is enough to consider `C_0`. Suppose `G` splits over a proper subgroup
`E` of `C_0`, with tree `T`. All edge stabilizers are conjugates of `E`, so they are
free. Take `p_1, p_2` as in section 4. As there,

- (i) `[p_1, c p_1]` is fixed by `P_1`, and `[p_2, c p_2]` by `P_2`;
- (ii) no edge is fixed by both `P_1` and `P_1'`, since these generate `D_1`,
  which is not free; and no edge is fixed by both `P_2` and `P_2'`;
- (iii) no edge is fixed by both `N` and `c`, since `<A, c>` is `Z^2`.

**Case 1: `c` has a fixed point.** Let `q_i` be the fixed point of `c` that is
closest to `p_i`. Since `N` commutes with `c`, it maps the set of fixed points of
`c` to itself; it fixes `p_i`, so it fixes `q_i`. The path `[p_i, c p_i]` is the
union of `[p_i, q_i]` and `c [p_i, q_i]`, and by (i) both are fixed by `P_i`. So
`[p_i, q_i]` is fixed by `P_i` and by `c^{-1} P_i c = P_i'`, and (ii) gives
`p_i = q_i`. The path `[q_1, q_2]` is fixed by `N` and `c`, and (iii) gives
`q_1 = q_2`. So `V_1`, `V_2` and `c` fix the same point, and `G` does. This is a
contradiction.

**Case 2: `c` has no fixed point.** Then `c` translates an axis `L`. Let `a_i` be
the point of `L` closest to `p_i`. The path `[p_i, c p_i]` is the union of
`[p_i, a_i]`, `[a_i, c a_i]` and `c [a_i, p_i]`. By (i) all three are fixed by
`P_i`. So `[p_i, a_i]` is fixed by `P_i` and by `P_i'`, and (ii) gives
`p_i = a_i ∈ L`. Let `f` be an edge of `L`. The translates of `[p_i, c p_i]` by
powers of `c` cover `L`. So `f` lies in `c^i [p_1, c p_1]` and in
`c^j [p_2, c p_2]` for some `i, j`, and its stabilizer contains `c^i P_1 c^{-i}`
and `c^j P_2 c^{-j}`. These generate `c^i C_{j-i} c^{-i}`. The stabilizer of `f` is
a conjugate of `E`. So for some `g ∈ G` and `m = j - i`

`g C_m g^{-1} ⊂ E ⊂ C_0`, with `E ≠ C_0`.

By Lemma 4, `m = 0` and `g ∈ C_0`, so `g C_m g^{-1} = C_0`. This contradicts
`E ≠ C_0`. ∎

## 6. Without the word "unfolded" it is much easier

This remark is due to the reader. The group `W = V_1 *_N V_2` is finitely presented and
torsion-free. It does not split over a virtually abelian group: in a tree of a splitting,
`V_1` and `V_2` fix vertices `p_1` and `p_2`, the translates of the path `[p_1, p_2]` cover
the tree, and `N` fixes this path. For `n ∈ Z` put `t = s^{-1} s'` and `s_n = s t^n`. Since
`s t s^{-1} = t^{-1}`, we have `s_n^2 = s^2`, so `N ⊂ <A, s_n>`. The map `D_1 → P_1` with
`A ↦ A`, `s ↦ s`, `s' ↦ s` carries `A, s_n` to the free generators `A, s`. So `<A, s_n>` is free
of rank 2, the map is injective on it, and these groups are distinct for distinct `n`. And

`W = V_1 *_{<A, s_n>} (<A, s_n> *_N V_2)`.

So `W` has infinitely many splittings over distinct free groups of rank 2. None of them is
unfolded, because `W` also splits over `N`, a proper subgroup of each `<A, s_n>`.
