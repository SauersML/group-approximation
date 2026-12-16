---
rg: 2
id: artin-group-k-pi-1-conjecture
kind: claim
title: "K(π,1) conjecture: for every finite Coxeter graph the hyperplane orbit space of the Artin group is aspherical"
root: true
---

**ESTABLISHED (2026-12-16)** by `artin-k-pi-1-via-openai`. This is a theorem of OpenAI, [*Harmonic heights and the Artin K(π,1) conjecture*](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Harmonic-heights-and-the-Artin-K-pi-1-conjecture-September-23-2026), 23 September 2026. **What this changes for us:** every Artin group with finitely many generators is torsion-free and has a finite classifying space, so Zaremsky's Problem 1.5 has the answer yes (`artin-type-f-infinity-via-k-pi-1-conjecture`). The word problem for all Artin groups does not follow from it; a second paper of OpenAI solves it (`every-artin-group-has-solvable-word-problem`). What follows was written before we knew this.

Let `(W, S)` be a Coxeter system with `S` finite, acting on `V = R^S` by the
geometric representation, with Tits cone `I` and set `𝓗` of reflection hyperplanes.
Put `Ω = (int(I) + iV) − ⋃_{H ∈ 𝓗} H_C`. Then `W` acts freely and properly on `Ω`,
and `π_1(Ω/W) = A_W`, the Artin group of `(W, S)` (H. van der Lek, thesis, 1983).

**Conjecture.** `Ω/W` is a `K(A_W, 1)` for every such `(W, S)`.

Equivalent forms: the Salvetti complex of `(W, S)`, a finite CW complex homotopy
equivalent to `Ω/W`, is aspherical; the modified Deligne complex of `A_W` is
contractible (R. Charney and M. W. Davis, J. Amer. Math. Soc. 8 (1995)).

It is a root because it is a named open problem in its own right. It implies that
every Artin group is torsion-free and of type F (route
`artin-type-f-infinity-via-k-pi-1-conjecture`).

## Attempts

- Known classes (abstract-level check 2026-09-13; see the root
  `zaremsky-1-05-artin-groups-are-type-f-infinity` for citations): spherical, FC, dimension
  ≤ 2, affine, rank three, Huang's tree and cycle classes, every Artin group of dimension 3
  (preprint arXiv:2509.06914).
- Reduction to free-of-infinity parabolic subgroups (Godelle–Paris, arXiv:1007.1365).
- Frontier: dimension 4 diagrams outside the affine, FC and quasi-Lannér classes. Lane
  z1-05-artin-kpi1 is assembling the class the known results give and attacking dimension 4.
- **Top degree reduced to four groups** (sw-043, group-rings transplant, 2026-09-17). The top
  homology of the Artin complex is the ghost ideal `⋂_s ZA(1 − s)`, the kernel of the X-ray
  transform along generator cosets. It slices along cosets of any standard parabolic subgroup
  (`artin-ghost-ideal-localizes-to-standard-parabolics`). So the top-degree part of the
  conjecture holds for every diagram with a minimal non-spherical subdiagram other than
  `[5,3,3,3]`, `[4,3,3,5]`, `[5,3,3,5]`, `[5,3,3^{1,1}]`, and holds for all Artin groups iff
  `H_4` of these four Artin complexes vanishes
  (`artin-ghost-ideals-reduce-to-four-lanner-trees`). Lower degrees do not slice.
- **Four trees reduced to two elements** (sw-043, 2026-09-17). For spherical `T` the ghost ideal
  of `A_T` is free principal, `ZA_T·y_T` (Deligne plus a nerve argument on the Salvetti
  complex). Hence for an Artin group with spherical `A_{S−u}`, `A_{S−v}` the ghost ideal is
  `ZA·y_{S−u} ∩ ZA·y_{S−v}`, and the remaining top-degree case is: for each of the four trees,
  `y_{S−u}` and `y_{S−v}` have no nonzero common left multiple in `ZA`
  (`artin-ghost-ideal-is-intersection-of-two-principal-ideals`). With `m_uv = ∞` they are
  independent, so the question is whether the single relation `uv = vu` creates a relation.
