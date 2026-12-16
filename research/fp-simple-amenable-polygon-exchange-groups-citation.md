---
rg: 2
id: fp-simple-amenable-polygon-exchange-groups-citation
kind: route
title: "OpenAI: random polygonal partitions give amenability, and a finitely presented central cover with finitely generated multiplier gives finite presentation"
target: fp-simple-amenable-polygon-exchange-groups
requires: []
---

**By citation.** Checked 2026-12-15.

- OpenAI, *An infinite finitely presented simple amenable group*, 23 September 2026, Theorem 1.1: "There exists an infinite finitely presented simple amenable
  group." https://github.com/openai/math/blob/main/preprints/An-Infinite-Finitely-Presented-Simple-Amenable-Group-September-23-2026/paper.pdf
  Preprint, not refereed. Read at commit `d8a83e95f2784780115951f4e26343f0de305676`; the folder has not changed since the first release on 6 October 2026.
- **Formalised in Lean** by the same source: `OAI.SimpleAmenable.main` in `lean/OAI/GroupTheory/SimpleAmenable/Main.lean` of the same repository, at the same commit. The statement
  is that some infinite, finitely presented, simple group satisfies Følner's condition for finite sets. The checking configuration there permits only the axioms
  `propext`, `Quot.sound` and `Classical.choice`. The group in the Lean proof is `A_m` with `m = 206`. The statement and the last file were read here; nothing was built.

**Where each part is proved in the paper.**

| Part | Source |
|---|---|
| 1. `A_m = [F_m, F_m]`, infinite, perfect, simple | Theorem 3.3 |
| 2. `F_m` amenable | Theorem 4.1 |
| 3. `H_1(F_m)`, `H_2(F_m)` finitely generated for large `m` | Proposition 5.10 |
| 3. `H_2(A_m)` finitely generated for large `m` | Theorem 5.1 |
| 4. `A_m` finitely presented for large `m` | Theorem 8.8, Lemma 9.1 and the proof of Theorem 1.1 |

**Idea of the proof.**
- *Simplicity.* A polygon of smaller area embeds piecewise into one of larger area. This gives room to move supports off each other, and the usual double commutator argument applies.
- *Amenability.* A random partition into polygons is built from correlated random fields on the allowable lines. For a given finite set of exchanges its law is almost
  invariant, and with high probability every cell lies inside one translation piece. Matching cells of the same shape turns the law into almost invariant
  measures on `F_m`.
- *Finite presentation.* Finitely many relations define a group that maps onto `A_m` with central kernel (Theorem 8.8). Since `H_2(A_m)` is finitely generated, the five-term
  sequence shows that this kernel is a finitely generated abelian group, and it is killed by finitely many more relations.

**How far this was read.** Sections 1 to 3 and Section 9 were read in full, together with the statements of Theorems 4.1, 5.1 and 8.8 and of Proposition 5.10. The proofs of those four statements were **not**
checked here. They are the main part of the paper.

**Consistency with this graph.**
- `fp-simple-groups-have-no-rational-polytope-exchange-action` says that such an example needs an edge whose normal is not proportional to an integer vector. The lines `y - lambda x` have
  irrational slope. More is needed: with only the families `x`, `y`, `y - lambda x`, multiplying `x` by the unit `lambda` makes all slopes rational. With all four families this is not possible, and the
  proof in the paper does use both inclined ones.
- `amenable-full-group-forces-invariant-measure` needs an invariant measure. Area is one.
- `amenable-fg-simple-groups-are-not-left-orderable` agrees: `A_m` contains every finite alternating group, so it has torsion and is not left-orderable.

**Search of 2026-12-15.** We found no correction of the paper and no independent human check. Benli and Özdemir, arXiv:2611.09862, mention OpenAI's announcement of the first such group; their own
theorem is about `Z`-subshifts only and does not conflict with it.
