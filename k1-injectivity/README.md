# A simple C*-algebra that is not K_1-injective

For a C*-algebra A with unit, let U(A) be its unitary group with the norm topology and U_0(A) the path component of 1.
Stabilizing by diag(u, 1) gives a homomorphism from U(A)/U_0(A) to K_1(A); A is called K_1-injective if it is injective.
The question, printed in 1998 and again in 2025, is whether every simple C*-algebra with unit is K_1-injective. The
answer is no: there is a separable simple C*-algebra A with unit and a unitary u of A that cannot be connected to 1 in
U(A), although diag(u, 1) can be connected to 1 in the unitary group of the 2 x 2 matrices over A.

## What this builds on

* **The question.** Bruce Blackadar's *K-Theory for Operator Algebras* (second edition, 1998, after 8.1.3) records it as
  open. Christopher Schafhauser, Aaron Tikuisis and Stuart White print it as Problem LIX of *Nuclear C\*-algebras: 99
  problems* (arXiv:2506.10902, 2025).
* **Shape of the algebra.** Jesper Villadsen's inductive limits (1998, 1999), in which a topological obstruction survives
  in a simple algebra. Our algebra is a limit of this kind, over the 4-sphere times products of complex projective
  spaces. George Elliott, Toan Ho and Andrew Toms (2009) proved that simple diagonal limits have stable rank one, and
  Marc Rieffel (1987) that stable rank one implies K_1-injectivity; this is why our point evaluations are twisted by line
  bundles.
* **The unitary.** The suspension of the Hopf map, as a map from the 4-sphere to U(2). That it is the nonzero element of
  a homotopy group with two elements, and dies in U(3), is classical; see Raoul Bott (1959).
* **The obstruction.** Clutching of vector bundles; Chern classes modulo two, defined through the projective bundle as by
  Alexander Grothendieck; the Thom class; the squares of Norman Steenrod; the formula of Wu Wen-Tsün (1950). The books are
  Milnor and Stasheff, *Characteristic Classes* (1974), and Steenrod and Epstein, *Cohomology Operations* (1962).
* **An independent solution.** Andrew S. Toms, *A simple C\*-algebra which is not K_1-injective* (arXiv:2609.09535),
  posted 2026-09-08, from the same homotopy class and with a similar inductive limit; the obstruction is proved
  differently, by spin bordism. Toms's theorem also gives a nuclear algebra with K_1(A) = 0 and an element of order two.
  Our written proof of 2026-09-05 states these too; they are not part of the Lean theorems here. Neither work uses the
  other.
* **Singular homology in Lean.** The files in `K1Injectivity/Singular` are adapted from `akopjan/HamSandwich` (Apache
  License 2.0), commit `76202dbbb6610ffcebbccfbf7a56f833a4c2a376`.
* **Lean 4 and Mathlib,** with the work of all their contributors.

For this package we read Problem LIX and the text around it in arXiv:2506.10902, and pages 1 to 4 of arXiv:2609.09535. The
other works were not opened again; what is said about them comes from the notes of an earlier version of this work. We
claim no approval by anybody cited here.

## The question

C. Schafhauser, A. Tikuisis, S. White, *Nuclear C\*-algebras: 99 problems*, arXiv:2506.10902, Problem LIX:

> Are all unital simple C*-algebras K_1-injective?

The first version is of 12 June 2025. The second, of 8 May 2026, still says: "To the best of our knowledge, the
corresponding question for K_1-injectivity is open."

Our written proof has been public in this repository since 2026-09-05 (commit `fb38f13ad`, public by 05:08 UTC). No
earlier answer was found; we do not claim that the search was complete.

## The statement

[`K1Injectivity/Challenge.lean`](K1Injectivity/Challenge.lean) uses only Mathlib and two definitions. `cornerDiag A n a` is
the matrix diag(a, 1, ..., 1). `IsK1Injective A` says: if diag(u, 1, ..., 1) is connected to 1 in the unitary group of the
n x n matrices for some n > 0, then u is connected to 1 in U(A). The three theorems are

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
   would give an isomorphism between two complements in a vector bundle over the 5-sphere times projective spaces, and so
   a bundle over a mapping torus. Its top Chern class modulo two would be nonzero, because a section of it has exactly
   one zero, and zero, by Steenrod squares and one case of Wu's formula (`CharClass/LemmaTwoOfHsqHresHclass`).

The written proof of 2026-09-05 does the last step with integral K-theory instead: there the top Chern number would be
odd and even.

## Checking it

`comparator-k1-injectivity.json` names the compared theorems. The workflow `Palomar package` builds the package, prints
the axioms of the compared theorems (only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the commit
message asks for it, runs the complete Palomar preflight. `K1Injectivity/ModelTests.lean` tries the definitions on known
examples and is not part of the statement.

This is a port to Lean and Mathlib 4.37 of a proof written for 4.32. **It has not been compiled with 4.37 yet.**

## What could come next

The written proof says more than the Lean theorems: the algebra is nuclear, K_1(A) = 0 and the element has order two.
Stating and proving these in Lean as well would be the next step. It has not been started.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. The AI systems used are not named
here. No human expert has reviewed this work, neither the written proof nor the statement in Lean.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
