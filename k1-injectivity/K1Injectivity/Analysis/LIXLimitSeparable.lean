/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXLimitCompletion

/-! # The inductive limit of separable C⋆-algebras is separable -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity

namespace LIX

namespace CStarTower

open TopologicalSpace

universe u

noncomputable section

variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)] (T : CStarTower A)

/-- The algebraic colimit of a tower of separable C⋆-algebras is separable: the union of the
images of countable dense subsets of the levels is countable, and dense because every element of
the colimit comes from a level. -/
theorem separableSpace_colim [∀ n, SeparableSpace (A n)] : SeparableSpace T.Colim := by
  choose D hDcount hDdense using fun n : ℕ => exists_countable_dense (A n)
  refine ⟨⟨⋃ n, T.iota n '' D n, Set.countable_iUnion fun n => (hDcount n).image _, ?_⟩⟩
  intro z
  obtain ⟨i, a, rfl⟩ := T.exists_mkAt z
  have hmem : T.iota i a ∈ T.iota i '' closure (D i) := ⟨a, hDdense i a, rfl⟩
  have h₂ := image_closure_subset_closure_image (T.iota_isometry i).continuous hmem
  exact closure_mono (Set.subset_iUnion (fun n => T.iota n '' D n) i) h₂

/-- The inductive limit of a tower of separable C⋆-algebras is separable. -/
instance separableSpace_limit [∀ n, SeparableSpace (A n)] : SeparableSpace T.Limit := by
  have := T.separableSpace_colim
  have hcont : Continuous (CStarCompletion.coeStarAlgHom T.Colim) :=
    (AddMonoidHomClass.isometry_of_norm _
      (CStarCompletion.norm_coeStarAlgHom T.Colim)).continuous
  exact (CStarCompletion.denseRange_coeStarAlgHom T.Colim).separableSpace hcont

end

end CStarTower

end LIX

end K1Injectivity
