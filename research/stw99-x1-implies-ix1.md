---
rg: 2
id: stw99-x1-implies-ix1
kind: route
title: Amenable-implies-quasidiagonal for traces gives quasidiagonality of nuclear algebras with a faithful trace
target: stw99-problem-ix1-nuclear-faithful-trace-quasidiagonal
requires: [stw99-problem-x1-amenable-traces-quasidiagonal]
artifacts:
  - GroupApproximation/Manuscript/NinetyNineProblems/ProblemXImpliesIX.lean
  - research/artifacts/nuclear-99-problems-ingestion-2026-08-27.md
---

Let `A` be separable nuclear with faithful trace `τ`.  Nuclearity makes every
trace amenable (Brown, *Invariant means and finite representation theory of
C\*-algebras*, Mem. Amer. Math. Soc. 184 (2006), no. 865, Theorem 4.2.1; proved
in the library, see below).  Under the premise
`τ` is quasidiagonal.  A faithful quasidiagonal trace gives an isometric
`*`-homomorphism into the norm corona `∏M_k/⊕M_k`, so `A` is MF
(`QuasidiagonalTraceModel.toMFTraceModel` and the MF-trace recognition
theorems), and a nuclear MF algebra is NF, i.e. quasidiagonal
(Blackadar--Kirchberg, Math. Ann. 307 (1997), Theorem 5.2.2; Lean
`blackadarKirchberg_isNFAlgebra_of_isNuclear_of_isMFAlgebra`).

STW state the implication in the paragraph before Problem X.  

**The premise is false.** Problem X(1) has the answer no
(`stw99-problem-x1-fails-on-full-group-algebras`).  This page records the
implication; it is not a way to settle Problem IX(1).

**In Lean.** `NinetyNineProblems.problemIX1Statement_of_problemX1Statement`
(`GroupApproximation/Manuscript/NinetyNineProblems/ProblemXImpliesIX.lean`)
deduces `ProblemX1Statement → ProblemIX1Statement` from two assumptions, and both
are proved in the library:

* `NuclearAmenableTraceInput`: every faithful trace on a separable nuclear
  algebra is amenable.  Proved as `nuclearAmenableTraceInput` in
  `GroupApproximation/Manuscript/NonMFNotes/Full/TWWSchafhauser/EmbeddingNuclearInput.lean`.
* `BlackadarKirchbergNFConverseInput`: a separable nuclear MF algebra is NF.
  Proved as `blackadarKirchbergNFConverseInput` in
  `GroupApproximation/Manuscript/NonMF/Full/NM16/BKSentence.lean`.

The step "faithful quasidiagonal trace ⟹ MF" uses neither of them
(`isMFAlgebra_of_isQuasidiagonalTrace`, via injectivity of the MF-trace corona homomorphism).

## Attempts

* *Earlier wording of this page, replaced on 17 December 2026:* "**Formalized:** `NinetyNineProblems.problemIX1Statement_of_problemX1Statement` […]: with `NuclearAmenableTraceInput` and `BlackadarKirchbergNFConverseInput` as the two literature binders, `ProblemX1Statement → ProblemIX1Statement`." It also said that the first assumption is produced in `Analysis.LanceNuclearAmenable`. That file proves something else: the reduced C\*-algebra of an amenable group is nuclear.
* *The first assumption was false until 17 December 2026.* It was stated for every nuclear algebra, however large, and asked for a *sequence* of matrix models of each faithful trace. Such a sequence embeds the algebra into a set of at most continuum many elements, so the continuous functions on `{0,1}^κ`, with `κ` larger than the continuum and the product measure as trace, have none. With the word "separable" it is the known theorem.
