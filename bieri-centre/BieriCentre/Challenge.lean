/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Bieri's question: does a group of type (FP)_∞ have a finitely generated centre?

R. Bieri, *A connection between the integral homology and the centre of a
rational linear group*, Math. Z. 170 (1980), 263-266, page 264, first comment
after Corollary 2, verbatim:

> 1) It would be highly interesting to know whether in fact every group of
> type (FP)_∞ has finitely generated centre.

(Corollary 2, just above it: "Every Q-linear group of type (FP)_∞ has finitely
generated centre.")

The theorem below answers it: no. For every prime number `p` there is a group
of type (FP)_∞ whose centre is isomorphic to the additive group `ℤ[1/p]`, and
this centre is not finitely generated.

## Vocabulary

`Group`, `Subgroup.center`, `Subgroup.FG` (finitely generated), the group ring
`MonoidAlgebra ℤ G`, `Representation.trivial`, `Module.Finite` (a finitely
generated module), `CategoryTheory.ProjectiveResolution` and
`Localization.Away` are Mathlib's. Only the following notion is defined here.

* `IsFPInfinity G`: the trivial `ℤ[G]`-module `ℤ` has a resolution by finitely
  generated projective `ℤ[G]`-modules. This is the definition in the same
  paper, page 264, first lines of Section 2, verbatim:

  > A group G is called of type (FP)_n, n being a natural number or = ∞, if the
  > trivial G-module ℤ admits a projective resolution which is finitely
  > generated in all dimensions < n+1, [3].

## Scope, mismatches and limitations

* The question is about type (FP)_∞, and so is the answer. The questions
  whether a group of type FP or of type F can have a centre that is not
  finitely generated are not touched. For type F this is Question 2.5 in
  I. Belegradek, arXiv:1208.5220. Our searches up to 2026-12-16 found no
  answer to either.
* The group lives in the lowest universe `Type`. This loses nothing: a group of
  type (FP)_∞ is finitely generated, so it is countable and has a copy there.
* Nothing is assumed from the literature.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and
  `formalization.yaml` for how it was made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `BieriCentre/Challenge.lean` and `BieriCentre/Defs.lean`)

set_option autoImplicit false

namespace BieriCentre

open CategoryTheory

/-- The integers as a module over the group ring `ℤ[G]`, where every element of
`G` acts as the identity: the trivial `G`-module `ℤ`. -/
noncomputable abbrev trivialModule (G : Type) [Group G] :
    ModuleCat.{0} (MonoidAlgebra ℤ G) :=
  ModuleCat.of (MonoidAlgebra ℤ G) (Representation.trivial ℤ G ℤ).asModule

/-- A group `G` is of type (FP)_∞: the trivial `G`-module `ℤ` has a projective
resolution `⋯ → P₂ → P₁ → P₀ → ℤ → 0` over the group ring `ℤ[G]` in which every
`Pₙ` is finitely generated. (`ProjectiveResolution` says that every `Pₙ` is
projective and that the sequence is exact.) -/
def IsFPInfinity (G : Type) [Group G] : Prop :=
  ∃ P : ProjectiveResolution (trivialModule G),
    ∀ n : ℕ, Module.Finite (MonoidAlgebra ℤ G) (P.complex.X n)

-- END SHARED BLOCK

/-- **Answer to Bieri's question of 1980: no.** It is not true that every group
of type (FP)_∞ has a finitely generated centre. More exactly, for every prime
number `p` there is a group of type (FP)_∞ whose centre is isomorphic to the
additive group of the ring `ℤ[1/p]`, and this centre is not finitely
generated. -/
theorem main_result :
    (¬ ∀ (G : Type) [Group G], IsFPInfinity G → (Subgroup.center G).FG) ∧
    ∀ p : ℕ, p.Prime → ∃ (G : Type) (_ : Group G),
      IsFPInfinity G ∧
      Nonempty (Subgroup.center G ≃* Multiplicative (Localization.Away (p : ℤ))) ∧
      ¬ (Subgroup.center G).FG := by
  sorry

end BieriCentre
