---
rg: 2
id: plane-times-tree-lattice-not-virtually-torsion-free-proof
kind: route
title: Finite quotients see no 5 in the plane, one more stable letter turns this into an element of order 5, and over a line a common power is central
target: plane-times-tree-lattice-not-virtually-torsion-free
requires: []
---

Write `Z²` as the Gaussian integers `Z[i]`, with `a = 1` and `b = i`. Put `α = 2 − i` and
`β = 2 + i`, so `αβ = 5`. Let `D = Z[i] × <x>` with `x` of order 5; its elements are written
`(v,c)`, and `x = (0,1)`.

## 1. Two HNN extensions

The relations of `Λ` say that `a, b, x` generate `D` and that

- `t (αw,c) t^{-1} = (βw,c)` for `w ∈ Z[i]`, `c ∈ Z/5`,
- `r (v,0) r^{-1} = (v, ψ(v))` for `v ∈ Z[i]`, with `ψ(v) = Re v mod 5`.

Indeed `α = 2 − i` is `a²b^{-1}`, `αi = 1 + 2i` is `ab²`, `β = 2 + i` is `a²b`, and `βi = −1 + 2i` is
`a^{-1}b²`. The subgroups `αZ[i] × <x>` and `βZ[i] × <x>` have index 5 in `D`, and so have
`Z[i] × 1` and the graph of `ψ`. Both maps are isomorphisms between these subgroups. So `Λ` is
the fundamental group of a graph of groups with one vertex and two loops. In particular `D`
embeds in `Λ`, and `x` has order 5.

## 2. Part 1 of Theorem 1

**The tree.** Every vertex of the Bass–Serre tree `T` has `4 · 5 = 20` edges. The stabilizers of the
vertices are the conjugates of `D`.

**The plane.** Let `(v,c)` act on `C` by `s ↦ s + v`, let `t` act by the rotation `s ↦ (β/α)s`, and
let `r` act trivially. The number `β/α` has absolute value 1, because `β` is the complex conjugate
of `α`. The relations hold: `(β/α)((α/β)s + αw) = s + βw`, and `r` commutes with translations while
`x` acts trivially.

**The product.** `Λ` acts on `T` with one orbit of vertices and two of edges, `T` is locally
finite, and each vertex stabilizer acts on `C` properly and cocompactly. So `Λ` acts properly and
cocompactly on `C × T`.

**The action is faithful.** An element of the kernel fixes every vertex of `T`, so it lies in `D`. It
acts trivially on `C`, so it is `(0,c)`. It also fixes an edge whose stabilizer is `Z[i] × 1`. So
`c = 0`.

Hence `Λ` is a discrete and cocompact subgroup of `Isom(E²) × Aut(T_20)`. ∎

## 3. Part 2 of Theorem 1

**Lemma.** Let `K` be a subgroup of finite index in `Z[i]` such that `αw ∈ K` if and only if
`βw ∈ K`, for every `w ∈ Z[i]`. Then `K` contains an integer `m` prime to 5.

*Proof.* `K` contains `5^k m Z[i]` for some `k ≥ 0` and some `m` prime to 5. Let `w ∈ Z[i]`. Then
`α^k β^k m w = 5^k m w` lies in `K`. By the condition we may replace one factor `α` by `β`, or one
factor `β` by `α`, and stay in `K`. After `k` steps we get `α^{2k} m w ∈ K` and `β^{2k} m w ∈ K`.
The numbers `α` and `β` are coprime in `Z[i]`, so `y α^{2k} + z β^{2k} = 1` with `y, z ∈ Z[i]`. Use
the two statements for `w = y` and `w = z` and add. This gives `m ∈ K`. ∎

A subgroup of finite index in `Λ` contains a normal subgroup `N` of finite index. Let
`K = {v ∈ Z[i] : (v,0) ∈ N}`. This is a subgroup of finite index in `Z[i]`. Conjugation by `t` shows
that `K` satisfies the condition of the lemma. So `(m,0) ∈ N` for an integer `m` prime to 5. Then
`N` also contains `r(m,0)r^{-1} = (m, m)` and the quotient `(0,m) = x^m`. As `m` is prime to 5,
`x ∈ N`. ∎

**Higher dimensions.** Let `Z^{n−2}` act on `E^{n−2}` by translations. Then `Λ × Z^{n−2}` acts
faithfully, properly and cocompactly on `E^n × T_20`. It contains `Λ`, and a subgroup of a virtually
torsion-free group is virtually torsion-free.

## 4. Theorem 2

Passing to a subgroup of index at most 2 we may assume that `G` acts on `E^1` by translations.
This gives a homomorphism `τ : G → R`. We subdivide `T`, so that `G` acts without inversions.

**Stabilizers.** `G` acts cocompactly, so there are finitely many orbits of vertices and edges of
`T`. The stabilizer `G_v` of a vertex `v` acts properly on `E^1`, and also cocompactly: let the
translates of `I × T_0` cover `E^1 × T`, with an interval `I` and a finite subtree `T_0`. For each
vertex `u` of `T_0` in the orbit of `v` choose `γ_u ∈ G` with `γ_u u = v`. Then the translates under
`G_v` of the finitely many intervals `γ_u I` cover `E^1`. So
`F_v = G_v ∩ ker τ` is finite and `τ(G_v)` is infinite cyclic. As `T` is locally finite, the
stabilizer `G_e` of an edge has finite index in the stabilizers of its ends. So all groups `τ(G_v)`
and `τ(G_e)` are commensurable in `R`. As `R` is abelian, `τ(G_v)` depends only on the orbit of
`v`, and the same is true for edges. So these are finitely many groups, and there is a number
`c ≠ 0` that lies in all of them.

**A common power.** Let `M` be a common multiple of the numbers `|F_v| · |Aut(F_v)|`; there are
finitely many of them up to isomorphism. *If `g, h ∈ G_v` and `τ(g) = τ(h)`, then `g^M = h^M`.*
Put `j = |Aut(F_v)|`. Then `g^j` commutes with `F_v`, and `h^j = g^j u` with `u ∈ F_v`. So
`h^{j|F_v|} = g^{j|F_v|} u^{|F_v|} = g^{j|F_v|}`, and `M` is a multiple of `j|F_v|`.

For each vertex `v` choose `g_v ∈ G_v` with `τ(g_v) = c`, and put `z_v = g_v^M`. By the last
statement `z_v` does not depend on the choice. For an edge `e` with ends `v, w` we may choose the
same element of `G_e` for both, so `z_v = z_w`. As `T` is connected, all `z_v` are one element
`z`. It fixes every vertex, and `τ(z) = Mc ≠ 0`. For `γ ∈ G` the element `γ g_v γ^{-1}` lies in
`G_{γv}` and has `τ`-value `c`, so `γzγ^{-1} = z_{γv} = z`. So `z` is central.

**The end.** `<z>` has finite index in each `G_v`. So `G/<z>` acts on `T` with finite stabilizers and
finitely many orbits. Such a group has a free subgroup `L` of finite rank and finite index
(Serre, *Trees*, II.2.6). The preimage of `L` in `G` is a central extension of a
free group by `<z> ≅ Z`. It splits, so it is `Z × L`, which is torsion-free. ∎

## 5. A cheap example when `Aut(T)` is not cocompact

Let `p_1 < p_2 < …` be primes with `p_1 ≥ 5`. Take a ray with vertices `v_1, v_2, …` and join each
`v_k` to one more vertex `w_k`. Put the group `Z/p_k` at `w_k` and trivial groups everywhere else.
The fundamental group is the free product `Γ` of all `Z/p_k`. Its Bass–Serre tree `T` is locally
finite and has no leaves: the lifts of `w_k` have `p_k` edges, those of `v_1` have two, and those of
`v_k` with `k ≥ 2` have three. An automorphism of `T` preserves valences, so it preserves the orbit
of `w_k` under `Γ`. It also preserves the orbit of `v_k`, whose members are the neighbours of the lifts
of `w_k`. So `Aut(T) = Γ · Aut(T)_{v_1}` for a lift `v_1`, and this stabilizer is compact. The
stabilizer of `v_1` in `Γ` is trivial, so `Γ` acts faithfully and is discrete in `Aut(T)`. Hence `Γ`
is a uniform lattice in `Aut(T)`, and `Γ × Z^n` is one in `Isom(E^n) × Aut(T)`. It has elements of
order `p_k` for every `k`. A subgroup of index `j` contains all elements of prime order `p_k > j`, so
`Γ × Z^n` is not virtually torsion-free.

## 6. Which lattices virtually fibre

Let `T` be a locally finite leafless tree that is not a line, with `Aut(T)` acting cocompactly, and let
`G` be a uniform lattice in `Isom(E^n) × Aut(T)`. Such a lattice is
called reducible if it is virtually a direct product of two infinite groups. Theorem A of
arXiv:2201.06525 says: some
subgroup of finite index in `G` has a nontrivial homomorphism to `R` with finitely generated kernel if
and only if `G` is reducible. Its proof says that in this case `G` is virtually `Z × G'` with a CAT(0) group
`G'`.

*`G` virtually fibres if and only if it is reducible and virtually torsion-free.* Let `H` have finite
index in `G`, and let `φ : H → R` be a nontrivial homomorphism whose kernel has a finite classifying
space. Then `ker φ` is finitely generated, so `G` is reducible. Both `ker φ` and `φ(H)` are
torsion-free, so `H` is torsion-free. Conversely, let `G` be reducible and virtually torsion-free.
Then `Z × G'` has finite index in `G` for a CAT(0) group `G'`, and `G'` has a torsion-free subgroup
`G''` of finite index. `G''` acts freely, properly and cocompactly on a CAT(0) space. The quotient is
a compact nonpositively curved space, so it has the homotopy type of a finite simplicial complex
(Bridson and Haefliger, *Metric spaces of non-positive curvature*, II.5.13), and this is a finite
classifying space of `G''`. The group `G''` is the kernel of the
projection `Z × G'' → Z`. ∎
