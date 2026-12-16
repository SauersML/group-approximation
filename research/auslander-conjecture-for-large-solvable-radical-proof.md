---
rg: 2
id: auslander-conjecture-for-large-solvable-radical-proof
kind: route
title: Affine space is a homogeneous space of the affine group by a maximal reductive subgroup
target: auslander-conjecture-for-large-solvable-radical
requires: [crystallographic-quotients-of-dimension-at-most-five]
---
Take `G = Aff(R^n)` and `H = GL_n(R)`, the stabilizer of the origin. `H` is a maximal reductive subgroup of `G`, and `G/H = R^n`. The first statement is [[crystallographic-quotients-of-dimension-at-most-five]].

**In terms of the group.** Let `N` be virtually polycyclic and normal in `Γ`, with `vcd(Γ/N) <= 5`, and let `Γ` act on `R^n` as in the statement. `Γ` is finitely generated and linear. Let `Γ_0` be a torsion-free subgroup of finite index whose image in `Γ/N` is torsion-free, and `N_0 = N ∩ Γ_0`. Then `cd Γ_0 = n`, because `Γ_0` acts freely with compact quotient on `R^n`. Cohomological dimension is subadditive for extensions, and `cd N_0 = h(N)`. So

`n = cd Γ_0 <= cd N_0 + cd(Γ_0/N_0) <= h(N) + 5`,

and the first statement applies.

(A subgroup `Γ_0` as used here exists: take the intersection of a torsion-free subgroup of finite index of `Γ` with the preimage of a torsion-free subgroup of finite index of `Γ/N`.)

**The picture.** Let `F` be the fibre and `n = dim M`. A complete affine structure on `M` identifies the universal covering of `M` with `R^n`, and `Γ = π_1(M)` with a group of affine maps acting properly discontinuously with compact quotient. As `B` is aspherical, `N = π_1(F)` is a normal subgroup of `Γ` with quotient `π_1(B)`. (If `F` is not connected, replace `B` by a finite covering.) Since `F` is a closed aspherical manifold with virtually polycyclic fundamental group, `h(N) = dim F = n - dim B >= n - 5`. So `Γ` is virtually polycyclic, and so is its quotient `π_1(B)`, a contradiction. ∎
