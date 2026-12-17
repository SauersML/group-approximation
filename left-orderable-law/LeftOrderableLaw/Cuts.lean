/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeftOrderableLaw.TopOrder
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

/-!
# A left-ordered group acts on its lower sets

The lower sets of a left-ordered group `K` form a complete chain, and `K` acts on it by translation
and preserves its order (`cutAction`).  A lower set that is fixed by all of `K` is empty or
everything. So the theorem on actions on complete chains applies, and `K` maps onto the integers if
it is finitely generated, not trivial, and has short relations
(`exists_surjective_int_of_leftOrder`).
-/

@[expose] public section

set_option autoImplicit false

namespace LeftOrderableLaw

variable {K : Type*} [Group K] [LinearOrder K]

/-- A left-ordered group acts on its lower sets by translation. -/
abbrev cutAction (hK : ∀ a b c : K, b ≤ c → a * b ≤ a * c) : MulAction K (LowerSet K) where
  smul g S := ⟨{x | g⁻¹ * x ∈ S}, fun a b hba ha ↦ by
    have h1 : g⁻¹ * a ∈ S := ha
    exact S.lower (hK g⁻¹ b a hba) h1⟩
  one_smul S := SetLike.ext fun x ↦ by
    change (1 : K)⁻¹ * x ∈ S ↔ x ∈ S
    rw [inv_one, one_mul]
  mul_smul g h S := SetLike.ext fun x ↦ by
    change (g * h)⁻¹ * x ∈ S ↔ h⁻¹ * (g⁻¹ * x) ∈ S
    rw [mul_inv_rev, mul_assoc]

/-- **Left-ordered groups with short relations.** -/
theorem exists_surjective_int_of_leftOrder [Group.FG K] [Nontrivial K]
    (hK : ∀ a b c : K, b ≤ c → a * b ≤ a * c) (hrel : HasShortRelations K) :
    ∃ φ : K →* Multiplicative ℤ, Function.Surjective φ := by
  letI : MulAction K (LowerSet K) := cutAction hK
  have hmem : ∀ (g x : K) (S : LowerSet K), x ∈ g • S ↔ g⁻¹ * x ∈ S := fun _ _ _ ↦ Iff.rfl
  have hsub : ∀ {S S' : LowerSet K}, S ≤ S' → ∀ {x : K}, x ∈ S → x ∈ S' := fun h _ hx ↦
    LowerSet.coe_subset_coe.mpr h hx
  have hm : Monotonic K (LowerSet K) := fun g S S' h ↦
    LowerSet.coe_subset_coe.mp fun x hx ↦ hsub h ((hmem g x S).mp hx)
  have hT : LowerSet.Iic (1 : K) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h ↦ ?_
    have h1 : ∀ x : K, x ≤ 1 := by
      intro x
      have h2 : x ∈ LowerSet.Iic (1 : K) := by
        rw [h]
        exact SetLike.mem_coe.mp (Set.mem_univ x)
      exact LowerSet.mem_Iic_iff.mp h2
    obtain ⟨x, hx⟩ := exists_ne (1 : K)
    have h2 := hK x _ _ (h1 x⁻¹)
    rw [mul_inv_cancel, mul_one] at h2
    exact hx (le_antisymm (h1 x) h2)
  refine exists_surjective_int_of_action hm hrel hT fun z h1 h2 h3 ↦ h2.ne ?_
  refine top_le_iff.mp (LowerSet.coe_subset_coe.mp fun x _ ↦ ?_)
  have h4 : (1 : K) ∈ z := hsub h1 (LowerSet.mem_Iic_iff.mpr le_rfl)
  have h5 : x ∈ x • z := (hmem x x z).mpr (by rwa [inv_mul_cancel])
  rw [h3 x (Subgroup.mem_top x)] at h5
  exact h5

end LeftOrderableLaw
