# A simple C*-algebra that is not K_1-injective

For a C*-algebra A with unit, let U(A) be its unitary group with the norm topology and U_0(A) the path component of 1.
Stabilizing by diag(u, 1) gives a homomorphism from U(A)/U_0(A) to K_1(A); A is called K_1-injective if it is injective.
Whether every simple C*-algebra with unit is K_1-injective is one half of a question printed in 1998, and was printed by
itself in 2025. The answer is no: there is a separable simple C*-algebra A with unit and a unitary u of A that cannot be
connected to 1 in U(A), although diag(u, 1) can be connected to 1 in the unitary group of the 2 x 2 matrices over A.

## What this builds on

* **The question.** Bruce Blackadar's *K-Theory for Operator Algebras* (second edition, 1998, after 8.1.3) asks, as
  Andrew Toms reports, whether the map from U(A)/U_0(A) to K_1(A) is bijective for every simple C*-algebra with unit.
  Jesper Villadsen ([2002](https://doi.org/10.1515/crll.2002.065)) showed that it need not be surjective; a question of
  this sort was asked by Klaus Thomsen in 1995. The other half, injectivity, is Problem LIX of *Nuclear C\*-algebras: 99
  problems* by Christopher Schafhauser, Aaron Tikuisis and Stuart White (arXiv:2506.10902, 2025). We did not see the
  first edition of Blackadar's book (1986), so the question may be older.
* **What was known.** K_1-injectivity holds for simple purely infinite algebras (Joachim Cuntz, 1981), for stable rank
  one (Marc Rieffel, 1987), for real rank zero (Huaxin Lin, 1996) and for algebras that absorb the Jiang-Su algebra
  (Xinhui Jiang, 1997). That it can fail when the algebra is not simple was well known. The 2 x 2 matrices over the
  continuous functions on the 4-sphere are an example, with the unitary that we use too.
* **Shape of the algebra.** Jesper Villadsen's inductive limits (1998, 1999), in which a topological obstruction
  survives in a simple algebra. That a Chern class is this obstruction is Villadsen's idea as well; Toms and Wilhelm
  Winter ([2009](https://arxiv.org/abs/math/0611059), Section 4) explain the argument. Our algebra is a limit of this
  kind, over the 4-sphere times products of complex projective spaces. George Elliott, Toan Ho and Andrew Toms (2009)
  proved that simple diagonal limits have stable rank one, and Rieffel's theorem then gives K_1-injectivity; this is why
  our point evaluations are twisted by line bundles.
* **The unitary.** The suspension of the Hopf map, as a map from the 4-sphere to U(2). That the suspension is the
  nonzero element of a homotopy group with two elements is due to Hans Freudenthal
  ([1938](http://www.numdam.org/item?id=CM_1938__5__299_0), page 301). That it dies in U(3) follows from the periodicity
  theorem of Raoul Bott (1959).
* **The obstruction.** Clutching of vector bundles; Chern classes modulo two, defined through the projective bundle as
  by Alexander Grothendieck (1958); the Thom class; the squares of Norman Steenrod; the formula of Wu Wen-Tsün (1950).
  The books are Milnor and Stasheff, *Characteristic Classes* (1974), and Steenrod and Epstein, *Cohomology Operations*
  (1962).
* **An independent solution.** Andrew S. Toms, *A simple C\*-algebra which is not K_1-injective* (arXiv:2609.09535),
  posted 2026-09-08, from the same homotopy class and with a similar inductive limit; the obstruction is proved
  differently, by spin bordism and an extension of a method of Villadsen that Toms calls matrix trapping. Toms's theorem
  also gives a nuclear algebra with K_1(A) = 0 and an element of order two. Our written proof of 2026-09-05 states these
  too; they are not part of the Lean theorems here. Neither work uses the other.
* **The neighbouring question,** whether properly infinite C*-algebras with unit are K_1-injective, was asked by Étienne
  Blanchard, Randi Rohde and Mikael Rørdam (2008) and is Problem LXI of the same list. Alexander Ravnanger, Rørdam and
  Ryo Toyota answered it in the negative ([7 December 2026](https://arxiv.org/abs/2612.11305)), by another method.
* **Singular homology in Lean.** The files in `K1Injectivity/Singular` are adapted from `akopjan/HamSandwich` (Apache
  License 2.0), commit `76202dbbb6610ffcebbccfbf7a56f833a4c2a376`.
* **Lean 4 and Mathlib,** with the work of all their contributors.

For this package we read Problem LIX and the text around it in arXiv:2506.10902, pages 1 to 4 of arXiv:2609.09535, the
introduction of arXiv:2612.11305, Section 4.1 of the paper by Toms and Winter, and the first pages of Freudenthal's.
What is said about Blackadar's question, Thomsen, Cuntz, Lin, Jiang and Villadsen's paper of 2002 comes from the first
two of these. The other works were not opened again; what is said about them comes from the notes of an earlier version
of this work. We claim no approval by anybody cited here.

## The question

C. Schafhauser, A. Tikuisis, S. White, *Nuclear C\*-algebras: 99 problems*, arXiv:2506.10902, Problem LIX:

> Are all unital simple C*-algebras K_1-injective?

The first version is of 12 June 2025. The second, of 8 May 2026, still says: "To the best of our knowledge, the
corresponding question for K_1-injectivity is open."

Our [written proof](https://github.com/SauersML/group-approximation/blob/fb38f13adeabc140f2895d100ec588ef44ff6e92/research/artifacts/stw59-simple-ah-k1-counterexample-manuscript-2026-09-05.md)
has been public in this repository since 2026-09-05 (commit `fb38f13ad`, public by 05:08 UTC). No earlier answer was found; we do not claim that the search was complete.

## The statement

[`K1Injectivity/Challenge.lean`](K1Injectivity/Challenge.lean) uses only Mathlib and two definitions. `cornerDiag A n a`
is the matrix diag(a, 1, ..., 1). `IsK1Injective A` says: if diag(u, 1, ..., 1) is connected to 1 in the unitary group
of the n x n matrices for some n > 0, then u is connected to 1 in U(A). The three theorems are

1. `ProblemLIX.not_all_simple_unital_k1Injective`: not every nontrivial simple C*-algebra with unit is K_1-injective;
2. `ProblemLIX.exists_separable_simple_not_k1Injective`: there is a separable counterexample;
3. `ProblemLIX.exists_separable_simple_stage_two_witness`: in it, n = 2 is enough.

Differences from the printed question:

* The group K_1(A) is not constructed; the kernel of the map to it is described by the direct limit.
* Simple means that there are no two-sided ideals at all besides 0 and A. The question means closed ideals. With a unit
  the two agree, and the package proves this.
* All algebras live in Lean's lowest universe `Type`.
* That the algebra is nuclear, that K_1(A) = 0 and that the element has order two is not stated in Lean.

## The proof

1. **The unitary.** `Analysis/LIXGeneratorUnitary` writes the map from the 4-sphere to U(2) by a formula.
2. **The stages.** The i-th algebra consists of the sections of the endomorphisms of a vector bundle over the 4-sphere
   times a product of complex projective spaces: a trivial plane plus tautological line bundles. The connecting maps are
   a pullback plus point evaluations twisted by line bundles.
3. **The limit** is separable by construction. It is simple because a nonzero element of a stage becomes full at a later
   stage: a point evaluation does not kill it (`Analysis/LIXSimplicity`, `Analysis/LIXLimitSimple`).
4. **diag(u, 1) is connected to 1,** already at the first stage.
5. **u is not.** A path in the limit gives a path at a finite stage (`Analysis/LIXFiniteStageNullHomotopy`). Such a path
   would give an isomorphism between two complements in a vector bundle over the 5-sphere times projective spaces, and
   so a bundle over a mapping torus. Its top Chern class modulo two would be nonzero, because a section of it has
   exactly one zero, and zero, by Steenrod squares and one case of Wu's formula (`CharClass/LemmaTwoOfHsqHresHclass`).

The written proof of 2026-09-05 does the last step with integral K-theory instead: there the top Chern number would be
odd and even.

## Checking it

`comparator-k1-injectivity.json` names the compared theorems. The workflow `Palomar package` builds the package, prints
the axioms of the compared theorems (only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the
commit message asks for it, runs the complete Palomar preflight. `K1Injectivity/ModelTests.lean` tries the definitions
on known examples and is not part of the statement.

This is a port to Lean and Mathlib 4.37 of a proof written for 4.32. **It has not been compiled with 4.37 yet.**

## What could come next

The written proof says more than the Lean theorems: the algebra is nuclear, K_1(A) = 0 and the element has order two.
Stating and proving these in Lean as well would be the next step. It has not been started.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. The AI systems used are not
named here. No human expert has reviewed this work, neither the written proof nor the statement in Lean.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
