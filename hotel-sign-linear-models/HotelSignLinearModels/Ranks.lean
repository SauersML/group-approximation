/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Counting broken ranks
-/

@[expose] public section

set_option autoImplicit false

namespace HotelSignLinearModels

open Module

section Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The rank of `a - 1`. -/
noncomputable def broken (a : End K V) : ℕ := finrank K (LinearMap.range (a - 1))

theorem broken_one : broken (1 : End K V) = 0 := by
  simp [broken]

theorem broken_mul_le (a b : End K V) : broken (a * b) ≤ broken a + broken b := by
  have h : LinearMap.range (a * b - 1) ≤ LinearMap.range (a - 1) ⊔ LinearMap.range (b - 1) := by
    rintro _ ⟨v, rfl⟩
    have e : (a * b - 1) v = (a - 1) (b v) + (b - 1) v := by
      simp only [LinearMap.sub_apply, End.mul_apply, End.one_apply]
      abel
    rw [e]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem broken_inv_le {a b : End K V} (h1 : a * b = 1) (h2 : b * a = 1) : broken b ≤ broken a := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨-(b v), ?_⟩
  have e1 : a (b v) = v := by rw [← End.mul_apply, h1, End.one_apply]
  simp only [LinearMap.sub_apply, End.one_apply, map_neg, e1]
  abel

theorem broken_conj_le {a b b' : End K V} (h1 : b * b' = 1) : broken (b * a * b') ≤ broken a := by
  have h : LinearMap.range (b * a * b' - 1) ≤ (LinearMap.range (a - 1)).map b := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(a - 1) (b' v), LinearMap.mem_range_self _ _, ?_⟩
    have e1 : b (b' v) = v := by rw [← End.mul_apply, h1, End.one_apply]
    simp only [LinearMap.sub_apply, End.mul_apply, End.one_apply, map_sub, e1]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

/-- If `f` maps `W` into `F'`, then the vectors of `W` that `f` maps into `F` have codimension in `W`
at most the codimension of `F` in `F'`. -/
theorem cut (W F F' : Submodule K V) (f : End K V) (hF : F ≤ F') (hW : ∀ v ∈ W, f v ∈ F') :
    finrank K W + finrank K F ≤ finrank K ↥(W ⊓ F.comap f) + finrank K F' := by
  let g : W →ₗ[K] V ⧸ F := F.mkQ ∘ₗ f ∘ₗ W.subtype
  have h1 := g.finrank_range_add_finrank_ker
  have h2 : LinearMap.range g ≤ F'.map F.mkQ := by
    rintro _ ⟨w, rfl⟩
    exact ⟨f w, hW w w.2, rfl⟩
  have h3 : finrank K (F'.map F.mkQ) + finrank K F = finrank K F' := by
    have h4 := (F.mkQ ∘ₗ F'.subtype).finrank_range_add_finrank_ker
    have h5 : LinearMap.range (F.mkQ ∘ₗ F'.subtype) = F'.map F.mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have h6 : LinearMap.ker (F.mkQ ∘ₗ F'.subtype) = F.comap F'.subtype := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rw [h5, h6, (Submodule.comapSubtypeEquivOfLe hF).finrank_eq] at h4
    exact h4
  have h7 : finrank K (LinearMap.ker g) = finrank K ↥(W ⊓ F.comap f) := by
    have h8 : LinearMap.ker g = (W ⊓ F.comap f).comap W.subtype := by
      ext w
      simp [g]
    rw [h8]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have h9 := Submodule.finrank_mono h2
  omega

/-- The vectors fixed by `a` have codimension `broken a`. -/
theorem finrank_ker_add (a : End K V) :
    finrank K (LinearMap.ker (a - 1)) + broken a = finrank K V := by
  rw [add_comm]
  exact (a - 1).finrank_range_add_finrank_ker

theorem cut_ker (W : Submodule K V) (a f : End K V) :
    finrank K W ≤ finrank K ↥(W ⊓ (LinearMap.ker (a - 1)).comap f) + broken a := by
  have h1 := cut W (LinearMap.ker (a - 1)) ⊤ f le_top fun _ _ => trivial
  have h2 := finrank_ker_add a
  rw [finrank_top] at h1
  omega

/-- Cutting by finitely many conditions. -/
theorem cut_list (l : List (End K V × End K V)) (W : Submodule K V) :
    ∃ W' ≤ W, (∀ v ∈ W', ∀ q ∈ l, q.1 (q.2 v) = q.2 v) ∧
      finrank K W ≤ finrank K W' + (l.map fun q => broken q.1).sum := by
  induction l with
  | nil => exact ⟨W, le_rfl, by simp, by simp⟩
  | cons q l ih =>
    obtain ⟨W', hle, hfix, hdim⟩ := ih
    refine ⟨W' ⊓ (LinearMap.ker (q.1 - 1)).comap q.2, inf_le_left.trans hle, ?_, ?_⟩
    · intro v hv r hr
      rcases List.mem_cons.1 hr with e | hr
      · have h : q.2 v ∈ LinearMap.ker (q.1 - 1) := hv.2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
        rw [e]
        exact h
      · exact hfix v hv.1 r hr
    · have := cut_ker W' q.1 q.2
      simp only [List.map_cons, List.sum_cons]
      omega

end Linear

section Words

variable {α : Type*} (l : List (FreeGroup α))

/-- A consequence of the relations breaks at most a fixed multiple of the ranks that the
relations break. -/
theorem broken_le (w : FreeGroup α) (hw : w ∈ Subgroup.normalClosure {r | r ∈ l}) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : FreeGroup α →* End K V), broken (ρ w) ≤ N * (l.map fun r => broken (ρ r)).sum := by
  let Bounded (w : FreeGroup α) : Prop :=
    ∃ N : ℕ, ∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : FreeGroup α →* End K V), broken (ρ w) ≤ N * (l.map fun r => broken (ρ r)).sum
  have hinv : ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] (ρ : FreeGroup α →* End K V)
      (u : FreeGroup α), ρ u * ρ u⁻¹ = 1 := fun ρ u => by rw [← map_mul, mul_inv_cancel, map_one]
  have hinv' : ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] (ρ : FreeGroup α →* End K V)
      (u : FreeGroup α), ρ u⁻¹ * ρ u = 1 := fun ρ u => by rw [← map_mul, inv_mul_cancel, map_one]
  let H : Subgroup (FreeGroup α) :=
    { carrier := {w | Bounded w}
      one_mem' := ⟨0, fun K _ V _ _ _ ρ => by simp [broken_one]⟩
      mul_mem' := by
        rintro a b ⟨M, hM⟩ ⟨N, hN⟩
        refine ⟨M + N, fun K _ V _ _ _ ρ => ?_⟩
        rw [map_mul, add_mul]
        exact (broken_mul_le _ _).trans (add_le_add (hM K V ρ) (hN K V ρ))
      inv_mem' := by
        rintro a ⟨M, hM⟩
        exact ⟨M, fun K _ V _ _ _ ρ => (broken_inv_le (hinv ρ a) (hinv' ρ a)).trans (hM K V ρ)⟩ }
  have hn : H.Normal := ⟨by
    rintro a ⟨M, hM⟩ g
    refine ⟨M, fun K _ V _ _ _ ρ => ?_⟩
    rw [map_mul, map_mul]
    exact (broken_conj_le (hinv ρ g)).trans (hM K V ρ)⟩
  have hsub : {r | r ∈ l} ⊆ (H : Set (FreeGroup α)) := by
    intro r hr
    refine ⟨1, fun K _ V _ _ _ ρ => ?_⟩
    rw [one_mul]
    exact List.le_sum_of_mem (List.mem_map_of_mem hr)
  exact Subgroup.normalClosure_le_normal hsub hw

end Words

end HotelSignLinearModels
