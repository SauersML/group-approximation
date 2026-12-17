# The Toeplitz algebra of the Dixmier–Douady module is properly infinite

This package answers a question of E. Blanchard with a proof checked by Lean 4.

**The question.** *Continuous families of properly infinite C\*-algebras*,
[arXiv:1507.02535v1](https://arxiv.org/abs/1507.02535v1) (J. Operator Theory 75:1 (2016), 151–162),
Question 5.4, p. 9:

> The Pimsner-Toeplitz algebra 𝒯(E_DD) is locally purely infinite ([BK04b, Definition 1.3]) since all
> its simple quotients are isomorphic to the Cuntz algebra O∞ ([BK04b, Proposition 5.1]). But is
> 𝒯(E_DD) properly infinite?

**The answer** is yes: 𝒯(E_DD) contains two isometries with orthogonal range projections.

## Relation to known results

The answer also follows in a few lines from a theorem of 2008, and we have found nobody who says so. In the
notation used below, the Gram matrix of Pe₁, …, Pe₄ depends on four complex coordinates only, so it lives on
a ball of dimension 8, and its rank is at least 3 everywhere. Its tensor square has rank at least 9. As
2 + (8 − 1)/2 ≤ 9, Theorem 4.6 of A. S. Toms, *Comparison theory and smooth minimal C\*-dynamics*
([arXiv:0805.1688](https://arxiv.org/abs/0805.1688)), says that the constant projection of rank two lies
below it in the Cuntz order. This gives two orthonormal sections of E_DD ⊗ E_DD, and so two isometries in
𝒯(E_DD) with orthogonal ranges. Only AI agents have read this short argument. The proof in this package does
not use it: it writes the two sections down and is complete in Lean.

## The statement

[`BlanchardToeplitz/Challenge.lean`](BlanchardToeplitz/Challenge.lean) states the theorem
`BlanchardToeplitz.blanchard_question_5_4`. It imports only Mathlib and defines Blanchard's objects:
the complex Hilbert cube B_∞, the module E_DD, its Fock module and the Toeplitz algebra.
[`BlanchardToeplitz/ModelTests.lean`](BlanchardToeplitz/ModelTests.lean) tries the definitions on
small examples and is not part of the statement.

## The idea of the proof

Every section of E_DD vanishes somewhere on B_∞, so no creation operator of a single section is an
isometry. The tensor square behaves better. Write E_DD = P·F, where 1 − P is the projection onto the
unit section η, and let e₁, e₂, … be the constant sections of F. The sections

    V = Pe₁⊗Pe₁ + Pe₂⊗Pe₂ + Pe₃⊗Pe₃  and  W = Pe₄⊗Pe₄ + Pe₅⊗Pe₅ + Pe₆⊗Pe₆

of E_DD ⊗ E_DD stay linearly independent at every point of B_∞. Orthonormalising them with continuous
coefficients gives θ₁ and θ₂, and the corresponding sums of products of two creation operators are
two isometries in 𝒯(E_DD) with orthogonal ranges.

| File | Content |
|---|---|
| `FockSpace.lean` | creation and annihilation operators on the full Fock space |
| `Sections.lean` | bounded sections and fibrewise operators |
| `FockModule.lean` | the Fock module of a set of sections |
| `Wick.lean` | sums of products of two creation operators and their adjoints |
| `GramScalars.lean` | the scalar identities behind the orthonormalisation |
| `Solution.lean` | the module E_DD and the theorem |

## What is not claimed

- Blanchard also asks about a second module (Remark 5.3 a′). That case is not formalized here.
- The result says nothing about general Hilbert C(X)-modules. In general, properly infinite fibres
  are not enough: see A. G. Ravnanger, M. Rørdam and R. Toyota,
  [arXiv:2612.11305](https://arxiv.org/abs/2612.11305), with Theorem 5.5 of Blanchard, Rohde and
  Rørdam (J. Noncommut. Geom. 2 (2008), 263–282).
- That E_DD is the module of Dixmier and Douady is Blanchard's statement; it is not formalized.
- The answer was first committed to this repository on 13 September 2026. Searches of arXiv, Zenodo,
  papers citing the question, the web and the Palomar registry, repeated on 15 and 16 December 2026, found
  nobody who answers the question. No claim of priority is made.

## Checking it

`comparator-blanchard-toeplitz.json` names the compared theorem. The workflow `Palomar package` builds the package, prints
the axioms of the theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the
commit message asks for it, runs the complete Palomar preflight.

## How it was made

The mathematical argument was found by Astra, an AI system, using a custom proof tool. Claude
(Anthropic) wrote the Lean development and all text. Other AI agents compared the statement with the
paper. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
