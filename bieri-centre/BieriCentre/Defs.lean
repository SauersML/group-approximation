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
# Groups of type (FP)_∞

The definition used in the statement about Bieri's question (1980).
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `BieriCentre/Challenge.lean` and `BieriCentre/Solution.lean`)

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

end BieriCentre
