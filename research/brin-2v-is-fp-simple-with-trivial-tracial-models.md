---
rg: 2
id: brin-2v-is-fp-simple-with-trivial-tracial-models
kind: claim
title: "Brin's group 2V is finitely presented, infinite and simple, and all its homomorphisms to tracial matrix ultraproducts are trivial"
distinct_from:
  brin-2v-trivial-maps-to-matrix-ideal-quotients: "that treats more general quotients of matrix products and contains item 2; this packs item 2 with finite presentation and simplicity, for constructions that need all three"
  brin-2v-tracial-collapse: "that is the quantitative inequality for unitary tuples; this is its qualitative form together with finite presentation and simplicity, for use as an input"
  binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear: "that is a Kazhdan group and rests on the internality theorem; this is another group, with another proof"
  non-hyperlinear-group: "that asks for any group; this names one with the properties that constructions need"
---

**ESTABLISHED**, by `brin-2v-trivial-tracial-models-proof` or by `brin-2v-trivial-tracial-models-via-ideals`.

1. `2V` is finitely presented, infinite and simple.
2. Every homomorphism from `2V` to the unitary group of a tracial ultraproduct of matrix algebras `M_d(C)` is trivial. So `2V` is not hyperlinear.

**What it is for.** Several existence statements in this graph need one finitely presented group with property 2. They used the unit group of the binary Leavitt algebra, whose models are killed by the internality theorem for commutants of Kazhdan groups (`kazhdan-commutants-are-internal`, two
unrefereed papers of 2026). `2V` can take its place. Neither proof for `2V` uses property (T) or another preprint of 2026.

**How far it was checked.** There are two written proofs of item 2 in this repository: `brin-2v-tracial-collapse`, with one review, and `brin-2v-trivial-maps-to-matrix-ideal-quotients`, with three. All reviewers are AI agents of the same program, and all found the proofs correct. The two proofs share some lemmas, so they are
not independent. No outside expert has checked them.

**In Lean 4 since 16 December 2026**, with no hypothesis and only Lean's three standard axioms (`GroupApproximation/TwoTapes/Main.lean`, commit 931aff432; stated from Mathlib's definitions alone in `Solution.lean` in the same folder): every homomorphism from `2V` to the unitary group of the bounded families of matrices modulo a two-sided star ideal is trivial (`brinTwoV_noImitation`), and `2V` is not hyperlinear, not sofic and not MF. Item 2 is a case of this. Simplicity (`isSimpleGroup_brinTwoV`) and finite generation are in the same folder.
Not in Lean: that `2V` is finitely presented (Brin), and the remark that a tracial ultraproduct is such a quotient (one line, `brin-2v-trivial-tracial-models-via-ideals`). No human expert has read the Lean proof or its definitions.

**What it does not give.** `2V` is not known here to be weakly sofic. It is not MF (`brin-thompson-2v-is-not-mf`), and it has torsion. So statements about weakly sofic, MF or torsion-free groups that are not hyperlinear do not follow. Property (T) of `2V` is a separate result of this repository, `brin-2v-has-kazhdan-t`; nothing here uses it.
