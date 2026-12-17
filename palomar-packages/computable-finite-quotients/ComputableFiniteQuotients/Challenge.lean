/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.Partrec
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Finite quotients that no program can compute

**E. Rauzy, *Computability of finite quotients of finitely generated groups*, arXiv:2002.02541v2
(Definition 1 on page 2, Problem 19 on page 10).**

> Definition 1.  A finitely generated group `G`, together with a generating set `S`, is said to have
> *Computable Finite Quotients* (CFQ) if there is an algorithm that, given a pair `(F, f)`, where
> `F` is a finite group (given by a finite presentation) and `f` is a function from `S` to `F`,
> determines whether the function `f` extends to a group morphism, that is whether there exists a
> group homomorphism `f̂ : G → F` such that for any `s` in `S`, `f(s) = f̂(s)`.

> Problem 19.  Find a finitely presented residually finite group with a finitely generated subgroup
> that does not have CFQ.

**R. Dong and E. Rauzy, *Torsion-freeness problem for matrix groups*, arXiv:2609.15378v1
(Section 5 on page 6, Problem 6 on page 2).**

> A group `G` with generating family `S` has *computable marked finite quotients* if there is an
> algorithm which, on input a finite group `F` and a function `f` from `S` to `F`, decides whether
> or not `f` can be extended to a group homomorphism.  This property is in fact independent of the
> choice of `S` [22].

> Problem 6.  Is there a finitely generated linear group with non-computable marked finite
> quotients?

The theorem below answers both.  For Problem 19 the group is `F₂ × F₂`.  The answer to Problem 6 is
yes: there is such a group of integer matrices of size four and determinant one.

## Vocabulary

`Partrec`, `Group.IsFinitelyPresented`, `Group.ResiduallyFinite`, `PresentedGroup`, `FreeGroup` and
`Matrix.SpecialLinearGroup` are Mathlib's.  The definitions made here put Definition 1 and the
sentence from Section 5 into Lean.  They differ in the inputs for which an answer is required:

* `ByPresentations`: the finite group is given by a finite presentation, as in Definition 1;
* `ByTables`: it is given by its multiplication table;
* `ByMarkedTables`: it is given by its table, and the values of `f` generate it.  This is
  the form with *marked finite groups* in Section 1.1 of Rauzy's paper.

## Scope, mismatches and limitations

* An algorithm is a partial recursive function.  On every input of the kind described above it has
  to stop with the right answer; on all other inputs it may give any answer or run for ever.
* A generating set is a finite family `g : Fin r → P`, and repetitions are allowed.  The definitions
  make sense for every family; the theorem is about those that generate.
* For a presentation, the values of `f` are given as words in its generators.  Definition 1 does not
  say how they are given.
* The printed properties do not depend on the finite generating family.  This is not stated here;
  instead the theorem denies them for *every* finite generating family.
* All three properties are denied, for both problems.  Problem 19 asks for the first one.  In the
  paper with Problem 6, the sentence that defines the property does not say how the finite group is
  given; for lists of finite quotients that paper uses Cayley tables.
* The answer to Problem 6 is stronger than what is asked: the group consists of integer matrices of
  size four and determinant one.
* "Find" in Problem 19: the group `F₂ × F₂` is explicit, but of the subgroup only the existence is
  stated.
* The groups are in the lowest universe.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `ComputableFiniteQuotients/Challenge.lean` and `ComputableFiniteQuotients/Defs.lean`)

set_option autoImplicit false

namespace ComputableFiniteQuotients

/-- The function `g i ↦ f i` extends to a homomorphism from `P` to `F`. -/
def Extends {P F : Type} [Group P] [Group F] {r : ℕ} (g : Fin r → P) (f : Fin r → F) : Prop :=
  ∃ φ : P →* F, ∀ i, φ (g i) = f i

/-- The relators of a presentation with generators `0, …, k - 1`, given as a list of words.  A word
is a list of letters; the letter `(x, true)` is `x` and the letter `(x, false)` is `x⁻¹`. -/
def relators {k : ℕ} (R : List (List (Fin k × Bool))) : Set (FreeGroup (Fin k)) :=
  {s | ∃ u ∈ R, FreeGroup.mk u = s}

/-- A word as an input for a program: its letters with the numbers of the generators. -/
def wordCode {k : ℕ} (u : List (Fin k × Bool)) : List (ℕ × Bool) :=
  u.map fun p => ((p.1 : ℕ), p.2)

/-- The input for a finite presentation and a choice of `r` elements of the presented group: the
number of generators, the list of relators, and one word for each chosen element. -/
def presentationCode {r k : ℕ} (R : List (List (Fin k × Bool)))
    (f : Fin r → List (Fin k × Bool)) : ℕ × List (List (ℕ × Bool)) × List (List (ℕ × Bool)) :=
  (k, R.map wordCode, List.ofFn fun i => wordCode (f i))

/-- The input for a choice of `r` elements in a finite group on the set `0, …, n - 1`: the
multiplication table, row by row, and the list of the chosen elements. -/
def tableCode {r n : ℕ} (D : Group (Fin n)) (d : Fin r → Fin n) : List (List ℕ) × List ℕ :=
  (List.ofFn fun x => List.ofFn fun y => (D.mul x y : ℕ), List.ofFn fun i => (d i : ℕ))

/-- **Computable finite quotients**, for a group with the generating family `g` (Rauzy,
Definition 1).  The finite group is given by a finite presentation. -/
def ByPresentations {P : Type} [Group P] {r : ℕ} (g : Fin r → P) : Prop :=
  ∃ A : ℕ × List (List (ℕ × Bool)) × List (List (ℕ × Bool)) →. Bool, Partrec A ∧
    ∀ (k : ℕ) (R : List (List (Fin k × Bool))) (f : Fin r → List (Fin k × Bool)),
      Finite (PresentedGroup (relators R)) →
        ∃ b ∈ A (presentationCode R f),
          (b = true ↔ Extends g fun i => PresentedGroup.mk (relators R) (FreeGroup.mk (f i)))

/-- **Computable marked finite quotients**, for a group with the generating family `g` (Dong and
Rauzy, Section 5).  The finite group is given by its multiplication table. -/
def ByTables {P : Type} [Group P] {r : ℕ} (g : Fin r → P) : Prop :=
  ∃ A : List (List ℕ) × List ℕ →. Bool, Partrec A ∧
    ∀ (n : ℕ) [D : Group (Fin n)] (f : Fin r → Fin n),
      ∃ b ∈ A (tableCode D f), (b = true ↔ Extends g f)

/-- The same, where only *marked* finite groups are given: the values of `f` generate the finite
group (Rauzy, Section 1.1). -/
def ByMarkedTables {P : Type} [Group P] {r : ℕ} (g : Fin r → P) : Prop :=
  ∃ A : List (List ℕ) × List ℕ →. Bool, Partrec A ∧
    ∀ (n : ℕ) [D : Group (Fin n)] (f : Fin r → Fin n), Subgroup.closure (Set.range f) = ⊤ →
      ∃ b ∈ A (tableCode D f), (b = true ↔ Extends g f)

-- END SHARED BLOCK

/-- **Both questions.**  *Rauzy, Problem 19:* the group `F₂ × F₂` is finitely presented and
residually finite, and it has a finitely generated subgroup that does not have computable finite
quotients.  *Dong and Rauzy, Problem 6:* there is a finitely generated group of integer matrices of
size four and determinant one that does not have computable marked finite quotients.  In both parts
each of the three properties defined above fails, for every finite generating family. -/
theorem main_result :
    (Group.IsFinitelyPresented (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
      Group.ResiduallyFinite (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
        ∃ P : Subgroup (FreeGroup (Fin 2) × FreeGroup (Fin 2)), P.FG ∧
          ∀ (r : ℕ) (g : Fin r → P), Subgroup.closure (Set.range g) = ⊤ →
            ¬ ByPresentations g ∧ ¬ ByTables g ∧ ¬ ByMarkedTables g) ∧
      ∃ P : Subgroup (Matrix.SpecialLinearGroup (Fin 4) ℤ), P.FG ∧
        ∀ (r : ℕ) (g : Fin r → P), Subgroup.closure (Set.range g) = ⊤ →
          ¬ ByPresentations g ∧ ¬ ByTables g ∧ ¬ ByMarkedTables g := by
  sorry

end ComputableFiniteQuotients
