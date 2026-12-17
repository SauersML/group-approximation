/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.AcyclicModels

/-! # Over a field, positive-degree acyclicity is a contraction -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace K1Injectivity.CharClass

open CategoryTheory CategoryTheory.Limits

variable {F : Type} [Field F] (K : ChainComplex (ModuleCat.{0} F) ℕ)

/-! ## 1. A complement of the boundaries in each degree -/

/-- A chosen complement of the boundaries `im d_{j+1}` inside `K_j`. -/
noncomputable def bdryCompl (j : ℕ) : Submodule F (K.X j) :=
  (LinearMap.range (K.d (j + 1) j).hom).exists_isCompl.choose

lemma bdryCompl_isCompl (j : ℕ) :
    IsCompl (LinearMap.range (K.d (j + 1) j).hom) (bdryCompl K j) :=
  (LinearMap.range (K.d (j + 1) j).hom).exists_isCompl.choose_spec

/-- The projection onto the boundaries, along the chosen complement. -/
noncomputable def bdryProj (j : ℕ) : K.X j →ₗ[F] K.X j :=
  (LinearMap.range (K.d (j + 1) j).hom).projection (bdryCompl K j) (bdryCompl_isCompl K j)

/-- The projection onto the chosen complement, along the boundaries. -/
noncomputable def complProj (j : ℕ) : K.X j →ₗ[F] K.X j :=
  (bdryCompl K j).projection (LinearMap.range (K.d (j + 1) j).hom)
    (bdryCompl_isCompl K j).symm

lemma bdryProj_add_complProj (j : ℕ) (x : K.X j) :
    bdryProj K j x + complProj K j x = x :=
  Submodule.projection_add_projection_eq_self (bdryCompl_isCompl K j) x

lemma bdryProj_mem (j : ℕ) (x : K.X j) :
    bdryProj K j x ∈ LinearMap.range (K.d (j + 1) j).hom :=
  Submodule.projection_apply_mem _ _

lemma complProj_mem (j : ℕ) (x : K.X j) : complProj K j x ∈ bdryCompl K j :=
  Submodule.projection_apply_mem _ _

lemma bdryProj_of_mem (j : ℕ) {y : K.X j}
    (hy : y ∈ LinearMap.range (K.d (j + 1) j).hom) : bdryProj K j y = y :=
  Submodule.projection_apply_of_mem_left _ hy

lemma complProj_of_mem_range (j : ℕ) {y : K.X j}
    (hy : y ∈ LinearMap.range (K.d (j + 1) j).hom) : complProj K j y = 0 :=
  (Submodule.projection_apply_eq_zero_iff _).2 hy

/-- The boundaries are cycles: `d` kills the image of the projection. -/
lemma d_bdryProj (j : ℕ) (x : K.X (j + 1)) :
    (K.d (j + 1) j).hom (bdryProj K (j + 1) x) = 0 := by
  obtain ⟨z, hz⟩ := bdryProj_mem K (j + 1) x
  rw [← hz, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d,
    ModuleCat.hom_zero, LinearMap.zero_apply]

/-! ## 2. The differential restricted to the complement -/

/-- The differential restricted to the chosen complement in the source. -/
noncomputable def dOnCompl (j : ℕ) : bdryCompl K (j + 1) →ₗ[F] K.X j :=
  (K.d (j + 1) j).hom.comp (bdryCompl K (j + 1)).subtype

/-- **Injectivity**, the only use of acyclicity: a cycle in the complement lies
in the boundaries, which meet the complement trivially. -/
lemma dOnCompl_ker (hK : ∀ k : ℕ, LinearMap.ker (K.d (k + 1) k).hom
      ≤ LinearMap.range (K.d (k + 2) (k + 1)).hom) (j : ℕ) :
    LinearMap.ker (dOnCompl K j) = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  rw [← Submodule.coe_eq_zero]
  have hc0 : (K.d (j + 1) j).hom (c : K.X (j + 1)) = 0 := hc
  have h1 : (c : K.X (j + 1)) ∈ LinearMap.range (K.d (j + 2) (j + 1)).hom := hK j hc0
  have h2 : (c : K.X (j + 1)) ∈ bdryCompl K (j + 1) := c.2
  have hbot := (bdryCompl_isCompl K (j + 1)).inf_eq_bot
  have hmem : (c : K.X (j + 1)) ∈
      LinearMap.range (K.d (j + 2) (j + 1)).hom ⊓ bdryCompl K (j + 1) := ⟨h1, h2⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

/-- **Surjectivity onto the boundaries**: the boundary part of any preimage is
killed by `d`, so the complement part already hits the target. -/
lemma exists_compl_preimage (j : ℕ) {y : K.X j}
    (hy : y ∈ LinearMap.range (K.d (j + 1) j).hom) :
    ∃ c : bdryCompl K (j + 1), (K.d (j + 1) j).hom (c : K.X (j + 1)) = y := by
  obtain ⟨w, rfl⟩ := hy
  refine ⟨⟨complProj K (j + 1) w, complProj_mem K (j + 1) w⟩, ?_⟩
  have hsum := bdryProj_add_complProj K (j + 1) w
  calc (K.d (j + 1) j).hom (complProj K (j + 1) w)
      = (K.d (j + 1) j).hom (bdryProj K (j + 1) w)
          + (K.d (j + 1) j).hom (complProj K (j + 1) w) := by
        rw [d_bdryProj K j w, zero_add]
    _ = (K.d (j + 1) j).hom (bdryProj K (j + 1) w + complProj K (j + 1) w) := by
        rw [map_add]
    _ = (K.d (j + 1) j).hom w := by rw [hsum]

/-- A left inverse of the restricted differential. -/
noncomputable def dSection (j : ℕ) : K.X j →ₗ[F] bdryCompl K (j + 1) :=
  (dOnCompl K j).leftInverse

lemma dSection_d (hK : ∀ k : ℕ, LinearMap.ker (K.d (k + 1) k).hom
      ≤ LinearMap.range (K.d (k + 2) (k + 1)).hom) (j : ℕ) (c : bdryCompl K (j + 1)) :
    dSection K j ((K.d (j + 1) j).hom (c : K.X (j + 1))) = c :=
  LinearMap.leftInverse_apply_of_inj (dOnCompl_ker K hK j) c

/-! ## 3. The contracting operator -/

/-- The contracting operator: project onto the boundaries, then invert the
differential on the complement. -/
noncomputable def splitHom (j : ℕ) : K.X j →ₗ[F] K.X (j + 1) :=
  (bdryCompl K (j + 1)).subtype.comp ((dSection K j).comp (bdryProj K j))

lemma splitHom_apply (j : ℕ) (x : K.X j) :
    splitHom K j x = (dSection K j (bdryProj K j x) : K.X (j + 1)) := rfl

/-- `d ∘ s` is the projection onto the boundaries. -/
lemma d_splitHom (hK : ∀ k : ℕ, LinearMap.ker (K.d (k + 1) k).hom
      ≤ LinearMap.range (K.d (k + 2) (k + 1)).hom) (j : ℕ) (x : K.X j) :
    (K.d (j + 1) j).hom (splitHom K j x) = bdryProj K j x := by
  obtain ⟨c, hc⟩ := exists_compl_preimage K j (bdryProj_mem K j x)
  rw [splitHom_apply, ← hc, dSection_d K hK j c]

/-- `s ∘ d` is the identity on the chosen complement. -/
lemma splitHom_d (hK : ∀ k : ℕ, LinearMap.ker (K.d (k + 1) k).hom
      ≤ LinearMap.range (K.d (k + 2) (k + 1)).hom) (j : ℕ) (c : bdryCompl K (j + 1)) :
    splitHom K j ((K.d (j + 1) j).hom (c : K.X (j + 1))) = (c : K.X (j + 1)) := by
  rw [splitHom_apply, bdryProj_of_mem K j ⟨(c : K.X (j + 1)), rfl⟩, dSection_d K hK j c]

/-- **The contraction identity in positive degrees.** -/
lemma splitHom_comm (hK : ∀ k : ℕ, LinearMap.ker (K.d (k + 1) k).hom
      ≤ LinearMap.range (K.d (k + 2) (k + 1)).hom) (k : ℕ) (x : K.X (k + 1)) :
    (K.d (k + 2) (k + 1)).hom (splitHom K (k + 1) x)
      + splitHom K k ((K.d (k + 1) k).hom x) = x := by
  have hsum := bdryProj_add_complProj K (k + 1) x
  have h1 : (K.d (k + 2) (k + 1)).hom (splitHom K (k + 1) x) = bdryProj K (k + 1) x :=
    d_splitHom K hK (k + 1) x
  have hdx : (K.d (k + 1) k).hom x = (K.d (k + 1) k).hom (complProj K (k + 1) x) := by
    conv_lhs => rw [← hsum]
    rw [map_add, d_bdryProj K k x, zero_add]
  have h2 : splitHom K k ((K.d (k + 1) k).hom x) = complProj K (k + 1) x := by
    rw [hdx]
    exact splitHom_d K hK k ⟨complProj K (k + 1) x, complProj_mem K (k + 1) x⟩
  rw [h1, h2, hsum]

end K1Injectivity.CharClass
