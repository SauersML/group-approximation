---
rg: 2
id: whitehead-asphericity-conjecture
kind: claim
title: Every connected subcomplex of an aspherical 2-complex is aspherical
root: true
distinct_from:
  eilenberg-ganea-conjecture: that concerns the geometric dimension of groups of cohomological dimension 2; this concerns subcomplexes of aspherical 2-complexes.
  nonaspherical-subcomplex-of-contractible-2-complex-exists: that is a counterexample statement, which refutes this conjecture if established.
refuted_by:
  - nonaspherical-subcomplex-of-contractible-2-complex-exists
artifacts:
  - research/artifacts/hl-whitehead-bestvina-brady-2026-09-13.md
---

**TRUE, by two unrefereed preprints (2026-12-15).** Bartholdi, Ionin, Kuzminskiy
and Mikhailov, arXiv:2612.22493v1 (14 December 2026), prove it from the solvability of nonsingular
systems of equations over arbitrary groups. Their argument was checked line by line here and is
recorded in `b1-zero-2-complexes-map-trivially-via-systems` and
`whitehead-asphericity-via-b1-zero-maps`. The input
`nonsingular-systems-over-groups-are-solvable` is cited from a separate OpenAI preprint of 5 October
2026, read in full here. Neither preprint is refereed. The authors also report a Lean 4
proof (https://github.com/madoka-wizard/whitehead-conjecture). By its README and its statement files, read here at
commit `16729266c77c`, it covers Theorem A and Corollaries B and C, and it proves the case of OpenAI's theorem that
is needed (exponent matrix the identity). So the Lean proof does not depend on the second preprint. It was not run here.
The authors say that ChatGPT 6.3 Astra assisted with the proof and the first draft. The attempts below predate this.

**What it settles in this graph.** `labeled-oriented-trees-are-aspherical`, `lot-groups-are-torsion-free`,
`contractible-2-complex-subcomplexes-have-torsion-free-pi1`,
`contractible-2-complex-minus-a-cell-is-aspherical`, `bestvina-brady-poincare-kernel-has-geometric-dimension-three`
and `ribbon-disc-complements-are-aspherical` (asphericity; that the groups are locally indicable is the other half
of Corollary B in the paper).

Whitehead's asphericity conjecture, in the form recalled by
Bestvina--Brady (Invent. Math. 129 (1997), p. 461, read from the Springer PDF
on MSI): "The Whitehead conjecture states that every connected subcomplex of an
aspherical 2-complex is aspherical."

**Links.** `eilenberg-ganea-or-whitehead-is-false` (Bestvina--Brady
Theorem 8.7): this conjecture or `eilenberg-ganea-conjecture` is false. It is the second.

## Attempts

1. **Bestvina--Brady kernels (2026-09-13).** For every finite flag 2-complex
   `L` that is acyclic but not aspherical,
   `acyclic-nonaspherical-l-refutes-eilenberg-ganea-or-whitehead` shows that a
   2-dimensional `K(H_L,1)` produces a finite connected non-aspherical
   subcomplex of a contractible 2-complex. For the Poincaré-sphere spine this
   is the route `nonaspherical-subcomplex-via-bestvina-brady-kernel`, waiting
   on `bestvina-brady-poincare-kernel-has-geometric-dimension-two`. That claim
   is refuted by now, so nothing comes out of this route.

2. **Pasku's one-relator deletion proof (arXiv:2107.12293v1), 2026-09-17.**
   `pasku-whitehead-proof-gap-relative-exactness-lemma` audits the claimed
   proof at source level. The key relative exactness Lemma `c-rel-ext` applies
   Kobayashi--Otto Theorem 6.6 with the ideal of the trivial group instead of
   `J_1 = ker(ZF → ZG_1)`, and the inference fails for `⟨x,y | x,y⟩` minus `y`.
   The lemma by itself already implies the claimed theorem whenever `G_1 ≠ 1`,
   and it is valid only when `G_1 = 1`, where the theorem is trivial. So the
   paper is not an input to this conjecture, and the Ivanov route stayed open then.

3. **Sylvester rank specialization (2026-09-17).** For a one-cell complement `K = L − e`, `K` is
   aspherical once the square Fox matrix `M` (the relators of `K` plus the boundary word of `e`) has
   full von Neumann rank. `ε(M)` is always unimodular. A single rank comparison `rk_G ≥ rk'` with
   `rk'(M)` full would prove this. `rank-specialization-one-cell-asphericity-only-locally-indicable`
   shows that such a comparison forces the subgroup killed by `rk'` to be locally indicable. So the
   augmentation, abelian characters, locally indicable quotients and universal localization reach
   only Howie's locally indicable class. The Hantzsche--Wendt group and hyperbolic homology spheres
   break dominance explicitly. Dominance transfer across a locally indicable normal subgroup `N`
   is dead as well. Its hypothesis `rk_{G/N}(πM) = g` gives `H₂` of the cover `K_N` equal to 0, so
   Howie applies to `K_N` directly. Still alive: non-faithful rank functions and approximation
   arguments. Obstruction, not a resolution.
