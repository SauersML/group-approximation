---
rg: 2
id: thin-subgroups-of-sl3z-and-coherence-proof
kind: route
title: Two commuting rational nilpotent 3x3 matrices span a matrix of rank one, so Venkataramana's theorem forbids unipotent Z^2 in thin subgroups; all proper algebraic subgroups of SL(3) have coherent integer points
target: thin-subgroups-of-sl3z-and-coherence
requires: []
---

## 0. What is quoted

- **(V)** T. N. Venkataramana, *Zariski dense subgroups of arithmetic groups*, 1987, Theorem 3.7, as quoted by Long and Reid (*Small subgroups of SL(3,Z)*, 2011, Theorem 3.2) and in arXiv:1511.05767, Theorem 2.8: let `Γ` be a Zariski-dense subgroup of `SL(n,Z)`, `n ≥ 3`. If `Γ` contains unipotent elements `u, v` such that `u - 1` has rank 1 and `⟨u,v⟩ ≅ Z²`, then `Γ` has finite index in `SL(n,Z)`. We have not read the paper of 1987 itself. Both quotations allow that `v - 1` has rank 2, which is used in Section 2, but they do not say how this case is proved.
- **(Mal'cev)** Solvable subgroups of `SL(n,Z)` are polycyclic. **(Tits)** A finitely generated linear group without free subgroup of rank 2 is virtually solvable; for subgroups of `SL(n,Z)` this holds without "finitely generated".
- **(Dirichlet)** The unit theorem. **(Selberg)** `SL(3,Z)` has a torsion-free subgroup of finite index.
- **(Grushko, Stallings)** A finitely generated torsion-free group is a free product of finitely many groups that are infinite cyclic or one-ended.
- **(Kielak)** An infinite finitely generated virtually RFRS group has a subgroup of finite index that maps onto `Z` with finitely generated kernel if and only if its first `L²`-Betti number is 0.

Coherence and finite presentability do not change when one passes to a subgroup of finite index or back.

## 1. Centralizers in SL(3,Z)

**(1.1)** *Let `g ∈ SL(3,Z)` have infinite order. Either `g` has three different eigenvalues, or `g²` is unipotent and not 1.* Suppose the characteristic polynomial has a multiple root `λ`. Then `λ` is rational: a triple root is a third of the trace, and a double root is the only root of the greatest common divisor of the polynomial and its derivative. Since `λ` is an algebraic integer and a unit, `λ = ±1`. The third root is `λ⁻² = 1`. So all eigenvalues of `g²` are 1.

**(1.2)** *If `u ∈ SL(3,Z)` is unipotent and not 1, its centralizer in `SL(3,Z)` has a unipotent subgroup of finite index.* Let `N = u - 1`. If `N` has rank 2, the matrices that commute with `N` are the polynomials in `N`. Such a matrix has one eigenvalue `λ`, and `λ³ = 1`, `λ ∈ Q` give `λ = 1`. If `N` has rank 1, let `L` be its image and `P` its kernel, `L ⊂ P`. A matrix `h` that commutes with `N` preserves `L` and `P`. So its eigenvalues are its integer eigenvalues on `L`, `P/L` and `Q³/P`, which are `±1`. The subgroup where all three are 1 has index at most 8 and is unipotent.

**Proof of Theorem 3.** Let `z` generate the factor `Z` in a subgroup `F₂ × Z`. If `z` has three different eigenvalues, its centralizer is abelian. Otherwise `F₂ × Z` commutes with the unipotent element `z² ≠ 1`, and has a nilpotent subgroup of finite index by (1.2). Both are impossible. ∎

## 2. Theorem 1

Let `Δ` be thin.

**1.** Let `V ≤ Δ` be a unipotent subgroup that is neither trivial nor cyclic. `V` is finitely generated, torsion-free and nilpotent, so it contains commuting elements `u, v` with `⟨u,v⟩ ≅ Z²`. The matrices `X = log u` and `Y = log v` are rational, nilpotent and commute. They are linearly independent over `Q`: from `pX = qY` with integers `p, q` follows `u^p = v^q`.

*`⟨u,v⟩` contains an element `w ≠ 1` with `w - 1` of rank 1.* If `X` has rank 1, then `X² = 0` and `u - 1 = X`. Let `X` have rank 2. Then `Y` is a polynomial in `X`, and since `Y` is nilpotent, `Y = aX + bX²` with `a, b ∈ Q`. Write `a = p/q` with integers `p, q`, `q ≠ 0`. Then `qY - pX = qbX²`, and this is not 0 by linear independence. So `w = v^q u^{-p} = exp(qbX²) = 1 + qbX²`, and `X²` has rank 1.

Since `w` lies in `⟨u,v⟩ ≅ Z²`, one of `u, v` generates with `w` a group `Z²`. By (V) `Δ` has finite index, a contradiction.

**2.** Let `S ≤ Δ` be solvable and infinite. By Mal'cev `S` is polycyclic. By Selberg and Lie-Kolchin it has a torsion-free subgroup `S₀` of finite index that is triangular over some number field. The unipotent elements of `S₀` form a normal subgroup `R`, the kernel of the map to the diagonal.

*Let `R ≠ 1`.* By part 1, `R = ⟨u⟩`. A subgroup of index at most 2 in `S₀` centralizes `u`. By (1.2) it is virtually unipotent, so by part 1 virtually `Z`.

*Let `R = 1`.* Then `S₀` is abelian. Let `1 ≠ g ∈ S₀`. Since `g² ≠ 1` is not unipotent, `g` has three different eigenvalues by (1.1). So `E = Q[g]`, a subalgebra of the matrices, is a product of number fields of total degree 3, and it is its own centralizer. So `S₀` lies in the group of the elements of `E` that preserve the lattice `Z³` together with their inverses. These are the units of an order of `E`. If `E` is `Q³`, or `Q` times an imaginary quadratic field, this group is finite, which is impossible. If `E` is `Q` times a real quadratic field or a cubic field that is not totally real, it is virtually `Z`. If `E` is a totally real cubic field, it is virtually `Z²`. In the last case an element of `S₀` that is not 1 generates `E`, since `E` has no subfield except `Q` and rational units have finite order. So it has three different real eigenvalues.

**3.** Let `g ∈ Δ` have infinite order. If `g` has three different eigenvalues, its centralizer is abelian. Otherwise the centralizer commutes with `g² ≠ 1` and is virtually unipotent by (1.2). In both cases the centralizer is virtually solvable, infinite, and part 2 applies.

**4.** By Tits a subgroup without free subgroup of rank 2 is virtually solvable. Apply part 2 to a solvable subgroup of finite index.

**5.** It is enough to treat a maximal `P`, the stabilizer of a rational line or plane. The elements of `P ∩ SL(3,Z)` that act trivially on the invariant subspace and on the quotient form a unipotent normal subgroup `U ≅ Z²`, and the quotient by `U` is a subgroup of `GL(2,Z) × {±1}`, which is virtually free. Let `D = Δ ∩ P`. If `D ∩ U = 1`, then `D` is isomorphic to a subgroup of this quotient. Otherwise `D ∩ U` is infinite cyclic by part 1 and normal in `D`. A subgroup of index at most 2 in `D` centralizes it, so `D` is virtually unipotent by (1.2), and virtually `Z` by part 1. ∎

## 3. Theorem 2

**(3.1)** *A finitely generated subgroup `H ≤ SL(3,Z)` that is not Zariski-dense in `SL(3)` is finitely presented.* Pass to a subgroup of finite index, so that the Zariski closure `L` of `H` is connected. It is defined over `Q`.

- *`L` preserves a rational line or plane.* After a change of basis of `Z³`, `H` acts on a line and on a quotient lattice of rank 2, or on a lattice of rank 2 and a quotient of rank 1. The kernel of the action on both is isomorphic to `Z²`. So `H` has a normal subgroup `M ≤ Z²` such that `H/M` is a subgroup of `GL(2,Z) × {±1}`, which is virtually free. `M` and `H/M` are finitely presented, so `H` is.
- *`L` is irreducible over `Q` but not over the algebraic closure.* The socle over the algebraic closure is defined over `Q`, so it is everything, and the Galois group permutes its isotypic parts transitively. Since 3 is a prime, there are three isotypic parts of dimension 1, or one isotypic part which is a sum of three isomorphic lines. In both cases `L` is diagonalizable, `H` is abelian and finitely presented.
- *`L` is irreducible over the algebraic closure.* Then `L` is reductive and its centre is finite, so `L` is semisimple. A proper connected semisimple subgroup of `SL(3)` that acts irreducibly has rank 1, and it is the image of `SL(2)` on quadratic forms in two variables, that is `SO(q)` for a quadratic form `q`, which can be chosen rational. `H` is a discrete subgroup of `SO(q)(R)`. This group is compact, and then `H` is finite, or it is locally isomorphic to `SL(2,R)`, and `H` is a Fuchsian group. Finitely generated Fuchsian groups are finitely presented.

Subgroups of finite index in `SL(3,Z)` are finitely presented. So a finitely generated `Δ` that is not finitely presented is thin.

**(3.2)** *Convex sets.* Let `Δ` preserve a nonempty properly convex open set `Ω` in the projective plane. A discrete group acts properly on `Ω`, because of the Hilbert metric. A torsion-free subgroup of finite index is the fundamental group of the surface that is the quotient of `Ω`. If it is finitely generated, it is finitely presented.

**(3.3)** *One end.* Let `Δ` be finitely generated and not finitely presented. We may assume that it is torsion-free. By Grushko and Stallings it is a free product of finitely many infinite cyclic and one-ended groups, which are finitely generated. If all were finitely presented, `Δ` would be. So one of the one-ended factors is not. ∎

## 4. The two criteria

**Criterion A.** *Amalgam.* A product `a₁b₁a₂…b_{k-1}a_k` with `a_i ∈ A∖C`, `b_i ∈ B∖C` maps `X` into `Y`, so it is not the identity. A reduced word that begins in `A∖C` and ends in `B∖C`, or the other way round, begins with some `a₁` or ends with it. Conjugate by an element `a ∈ A∖C` for which `aa₁` (or `a₁a⁻¹`, in the second case) is not in `C`; it exists because the index of `C` in `A` is infinite, since `A` is finitely generated and `C` is not. The result is of the first form. A word that begins and ends in `B∖C` is conjugated by any element of `A∖C`. So the map from `A *_C B` to `⟨A,B⟩` is injective on elements outside `A ∪ B`, and it is injective on `A` and `B`.

*Not finitely presented.* `C` is the union of an increasing sequence of finitely generated subgroups `C_i ≠ C`. The groups `G_i = A *_{C_i} B` are all generated by the same finite set, and their direct limit is `G = A *_C B`. If `G` were finitely presented, its relators would hold in some `G_i`, so `G_i → G` would be an isomorphism. But in `G_i` the subgroups `A` and `B` meet in `C_i`, and in `G` they meet in `C`. ∎

**Criterion B.** By Kielak some subgroup `Λ₀` of finite index maps onto `Z` with finitely generated kernel `N`. Suppose `N` were finitely presented. It has rational cohomological dimension at most 2, so it would be of type `FP` over `Q`, and `χ(Λ₀) = χ(N)χ(Z) = 0`. But `χ(Λ₀)` is a nonzero multiple of `χ(Λ)`. ∎
