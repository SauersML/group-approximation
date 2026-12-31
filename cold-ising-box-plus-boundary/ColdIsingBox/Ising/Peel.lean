/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Families of parts that can be removed one at a time

A finite set `J` of states is given, with weights `v`.  Each state `U` has a finite set `grp U` of
parts, and it is determined by them.  Each part `G` can be removed alone; the result is again in
`J`, and the weight of `U` is at most `exp (-(α * m G))` times the weight of the result.

* `Peels.sum_with_le`: the states that contain all parts in `T` have together at most
  `exp (-(α * ∑ G ∈ T, m G))` times the weight of all states.
* `Peels.sum_big_le`: the states that have some part with a property `p`.
* `Peels.sum_high_le`: the states whose parts with a property `p` have together a size `m` larger
  than `r`.

In the application the states are interfaces of the Ising model, the parts are the groups of their
walls, and `m` is the excess.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Peel

variable {Ω Γ : Type*} [DecidableEq Γ]

/-- The parts of the states in `J` can be removed one at a time. -/
structure Peels (J : Finset Ω) (v : Ω → ℝ) (grp : Ω → Finset Γ) (m : Γ → ℝ) (α : ℝ) : Prop where
  nonneg : ∀ U ∈ J, 0 ≤ v U
  inj : ∀ U ∈ J, ∀ V ∈ J, grp U = grp V → U = V
  step : ∀ U ∈ J, ∀ G ∈ grp U, ∃ V ∈ J, grp V = (grp U).erase G ∧
    v U ≤ Real.exp (-(α * m G)) * v V

variable {J : Finset Ω} {v : Ω → ℝ} {grp : Ω → Finset Γ} {m : Γ → ℝ} {α : ℝ}

/-- Several parts are removed one after the other. -/
theorem Peels.remove_all (h : Peels J v grp m α) {U : Ω} (hU : U ∈ J) (T : Finset Γ) :
    T ⊆ grp U → ∃ V ∈ J, grp V = grp U \ T ∧
      v U ≤ Real.exp (-(α * ∑ G ∈ T, m G)) * v V := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨U, hU, Finset.sdiff_empty.symm, ?_⟩
    rw [Finset.sum_empty, mul_zero, neg_zero, Real.exp_zero, one_mul]
  | insert G T hG ih =>
    intro hT
    obtain ⟨V, hV, e, hle⟩ := ih fun x hx ↦ hT (Finset.mem_insert_of_mem hx)
    have hGV : G ∈ grp V := by
      rw [e]
      exact Finset.mem_sdiff.2 ⟨hT (Finset.mem_insert_self G T), hG⟩
    obtain ⟨V', hV', e', hle'⟩ := h.step V hV G hGV
    refine ⟨V', hV', ?_, ?_⟩
    · rw [e', e, Finset.sdiff_insert]
    · have h₁ := hle.trans (mul_le_mul_of_nonneg_left hle' (Real.exp_pos _).le)
      rw [← mul_assoc, ← Real.exp_add] at h₁
      rw [Finset.sum_insert hG]
      have e₂ : -(α * (m G + ∑ x ∈ T, m x)) = -(α * ∑ x ∈ T, m x) + -(α * m G) := by ring
      rw [e₂]
      exact h₁

/-- **The states that contain given parts.** -/
theorem Peels.sum_with_le (h : Peels J v grp m α) (T : Finset Γ) :
    ∑ U ∈ J.filter (fun U ↦ T ⊆ grp U), v U ≤
      Real.exp (-(α * ∑ G ∈ T, m G)) * ∑ U ∈ J, v U := by
  classical
  have hex : ∀ U, ∃ V, (U ∈ J ∧ T ⊆ grp U) → V ∈ J ∧ grp V = grp U \ T ∧
      v U ≤ Real.exp (-(α * ∑ G ∈ T, m G)) * v V := by
    intro U
    by_cases hU : U ∈ J ∧ T ⊆ grp U
    · obtain ⟨V, hV⟩ := h.remove_all hU.1 T hU.2
      exact ⟨V, fun _ ↦ hV⟩
    · exact ⟨U, fun h' ↦ absurd h' hU⟩
  choose f hf using hex
  have hinj : Set.InjOn f (↑(J.filter fun U ↦ T ⊆ grp U) : Set Ω) := by
    intro U hU U' hU' e
    have h₁ := Finset.mem_filter.1 (Finset.mem_coe.1 hU)
    have h₂ := Finset.mem_filter.1 (Finset.mem_coe.1 hU')
    refine h.inj U h₁.1 U' h₂.1 ?_
    rw [← Finset.sdiff_union_of_subset h₁.2, ← Finset.sdiff_union_of_subset h₂.2,
      ← (hf U h₁).2.1, ← (hf U' h₂).2.1, e]
  calc ∑ U ∈ J.filter (fun U ↦ T ⊆ grp U), v U
      ≤ ∑ U ∈ J.filter (fun U ↦ T ⊆ grp U), Real.exp (-(α * ∑ G ∈ T, m G)) * v (f U) :=
        Finset.sum_le_sum fun U hU ↦ (hf U (Finset.mem_filter.1 hU)).2.2
    _ = Real.exp (-(α * ∑ G ∈ T, m G)) * ∑ U ∈ J.filter (fun U ↦ T ⊆ grp U), v (f U) :=
        (Finset.mul_sum _ _ _).symm
    _ = Real.exp (-(α * ∑ G ∈ T, m G)) * ∑ V ∈ (J.filter fun U ↦ T ⊆ grp U).image f, v V := by
        rw [Finset.sum_image hinj]
    _ ≤ Real.exp (-(α * ∑ G ∈ T, m G)) * ∑ U ∈ J, v U := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun V hV ↦ ?_)
          fun V hV _ ↦ h.nonneg V hV) (Real.exp_pos _).le
        obtain ⟨U, hU, e⟩ := Finset.mem_image.1 hV
        rw [← e]
        exact (hf U (Finset.mem_filter.1 hU)).1

omit [DecidableEq Γ] in
/-- A union bound. -/
theorem sum_filter_le_of_cover {ι : Type*} (hv : ∀ U ∈ J, 0 ≤ v U) (A : Finset ι)
    (p : Ω → Prop) (q : ι → Ω → Prop) [DecidablePred p] [∀ a, DecidablePred (q a)]
    (h : ∀ U ∈ J, p U → ∃ a ∈ A, q a U) :
    ∑ U ∈ J.filter p, v U ≤ ∑ a ∈ A, ∑ U ∈ J.filter (q a), v U := by
  have e : ∑ a ∈ A, ∑ U ∈ J.filter (q a), v U = ∑ U ∈ J, ∑ a ∈ A, if q a U then v U else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_filter _ _
  rw [e, Finset.sum_filter]
  refine Finset.sum_le_sum fun U hU ↦ ?_
  have hnn : ∀ a ∈ A, 0 ≤ if q a U then v U else 0 := fun a _ ↦ by
    by_cases h' : q a U
    · rw [ite_eq_left h']
      exact hv U hU
    · rw [ite_eq_right h']
  by_cases hp : p U
  · obtain ⟨a, ha, hq⟩ := h U hU hp
    have h₁ := Finset.single_le_sum hnn ha
    rw [ite_eq_left hq] at h₁
    rw [ite_eq_left hp]
    exact h₁
  · rw [ite_eq_right hp]
    exact Finset.sum_nonneg hnn

/-- **The states with a part that has the property `p`.** -/
theorem Peels.sum_big_le (h : Peels J v grp m α) (𝒢 : Finset Γ) {p : Γ → Prop} [DecidablePred p]
    (h𝒢 : ∀ U ∈ J, ∀ G ∈ grp U, p G → G ∈ 𝒢) :
    ∑ U ∈ J.filter (fun U ↦ ∃ G ∈ grp U, p G), v U ≤
      (∑ G ∈ 𝒢.filter p, Real.exp (-(α * m G))) * ∑ U ∈ J, v U := by
  have hcover : ∀ U ∈ J, (∃ G ∈ grp U, p G) → ∃ G ∈ 𝒢.filter p, ({G} : Finset Γ) ⊆ grp U := by
    rintro U hU ⟨G, hG, hp⟩
    exact ⟨G, Finset.mem_filter.2 ⟨h𝒢 U hU G hG hp, hp⟩, Finset.singleton_subset_iff.2 hG⟩
  refine (sum_filter_le_of_cover h.nonneg (𝒢.filter p) (fun U ↦ ∃ G ∈ grp U, p G)
    (fun G U ↦ ({G} : Finset Γ) ⊆ grp U) hcover).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun G _ ↦ ?_
  have h₁ := h.sum_with_le {G}
  rw [Finset.sum_singleton] at h₁
  exact h₁

/-- **The states whose parts with the property `p` have together a size larger than `r`.** -/
theorem Peels.sum_high_le (h : Peels J v grp m α) (𝒢 : Finset Γ) {p : Γ → Prop} [DecidablePred p]
    (h𝒢 : ∀ U ∈ J, ∀ G ∈ grp U, p G → G ∈ 𝒢) {μ r : ℝ} (hμ : μ ≤ α) :
    ∑ U ∈ J.filter (fun U ↦ r < ∑ G ∈ (grp U).filter p, m G), v U ≤
      Real.exp (-((α - μ) * r)) * Real.exp (∑ G ∈ 𝒢.filter p, Real.exp (-(μ * m G))) *
        ∑ U ∈ J, v U := by
  have hZ : 0 ≤ ∑ U ∈ J, v U := Finset.sum_nonneg h.nonneg
  have hcover : ∀ U ∈ J, r < ∑ G ∈ (grp U).filter p, m G →
      ∃ T ∈ (𝒢.filter p).powerset.filter (fun T ↦ r < ∑ G ∈ T, m G), T ⊆ grp U := by
    intro U hU hr
    refine ⟨(grp U).filter p, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun G hG ↦ ?_, hr⟩,
      Finset.filter_subset _ _⟩
    have hG' := Finset.mem_filter.1 hG
    exact Finset.mem_filter.2 ⟨h𝒢 U hU G hG'.1 hG'.2, hG'.2⟩
  refine (sum_filter_le_of_cover h.nonneg
    ((𝒢.filter p).powerset.filter fun T ↦ r < ∑ G ∈ T, m G)
    (fun U ↦ r < ∑ G ∈ (grp U).filter p, m G) (fun T U ↦ T ⊆ grp U) hcover).trans ?_
  have h₁ : ∀ T ∈ (𝒢.filter p).powerset.filter (fun T ↦ r < ∑ G ∈ T, m G),
      ∑ U ∈ J.filter (fun U ↦ T ⊆ grp U), v U ≤
        Real.exp (-((α - μ) * r)) * (∏ G ∈ T, Real.exp (-(μ * m G))) * ∑ U ∈ J, v U := by
    intro T hT
    have hr := (Finset.mem_filter.1 hT).2
    refine (h.sum_with_le T).trans (mul_le_mul_of_nonneg_right ?_ hZ)
    rw [← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h₂ := mul_le_mul_of_nonneg_left hr.le (sub_nonneg.2 hμ)
    have h₃ : ∑ G ∈ T, -(μ * m G) = -(μ * ∑ G ∈ T, m G) := by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    rw [h₃]
    linarith
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hZ
  calc ∑ T ∈ (𝒢.filter p).powerset.filter (fun T ↦ r < ∑ G ∈ T, m G),
          ∏ G ∈ T, Real.exp (-(μ * m G))
      ≤ ∑ T ∈ (𝒢.filter p).powerset, ∏ G ∈ T, Real.exp (-(μ * m G)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun T _ _ ↦ Finset.prod_nonneg fun G _ ↦ (Real.exp_pos _).le
    _ = ∏ G ∈ 𝒢.filter p, (1 + Real.exp (-(μ * m G))) := (Finset.prod_one_add _).symm
    _ ≤ ∏ G ∈ 𝒢.filter p, Real.exp (Real.exp (-(μ * m G))) :=
        Finset.prod_le_prod₀ (fun G _ ↦ add_nonneg zero_le_one (Real.exp_pos _).le)
          fun G _ ↦ by
            rw [add_comm]
            exact Real.add_one_le_exp _
    _ = Real.exp (∑ G ∈ 𝒢.filter p, Real.exp (-(μ * m G))) := (Real.exp_sum _ _).symm

end ColdIsing.Peel
