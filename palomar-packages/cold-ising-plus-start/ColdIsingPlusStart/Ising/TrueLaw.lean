/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.FarClusters
public import ColdIsingPlusStart.Ising.Frozen

/-!
# From a long cylinder to the true law

Let `D ⊆ C`, and freeze the spins in `C \ D`.  They have the value `0` far above the interface and
the value `1` far below it.  If the interface in `C` seldom leaves a slab, then the same holds in
`D` for a slab of twice the height, and in this slab the two laws of the interface differ by a
factor of at most `2`.

First the upper spins are frozen, then the lower ones.  Freezing the upper spins makes high
interfaces rarer (`Frozen`), and for all others it hardly changes the law (`FarClusters`).

* `law_compare`: two laws with nearly proportional weights are nearly equal.
* `freeze_up`, `freeze_down`: one step, with one kind of spins.
* `true_law`: the comparison of the laws in `C` and in `D`.
* `variance_compare`: a variance under one of two such laws is bounded by one under the other.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.TrueLaw

open Contours LinkedSets

variable {d : ℕ}

/-! ## 1. Two laws with nearly proportional weights -/

section Compare

variable {η : Site d → ZMod 2} {C Λ Λ' P : Finset (Site d)} {β : ℝ}

theorem lawOf_nonneg (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ)
    (B : Finset (Site d) → Prop) : 0 ≤ lawOf η C Λ β B :=
  Finset.sum_nonneg fun U _ ↦ law_nonneg η C Λ β U

open scoped Classical in
theorem lawOf_add_not (hd : 2 ≤ d) (hΛ : Escapes η Λ) (C : Finset (Site d)) (β : ℝ)
    (B : Finset (Site d) → Prop) :
    lawOf η C Λ β B + lawOf η C Λ β (fun U ↦ ¬ B U) = 1 := by
  refine Eq.trans ?_ (sum_law hd hΛ C β)
  unfold lawOf
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases h : B U
  · rw [ite_eq_left h, ite_eq_right (not_not.2 h), add_zero]
  · rw [ite_eq_right h, ite_eq_left h, zero_add]

open scoped Classical in
theorem lawOf_eq (η : Site d → ZMod 2) (C Λ : Finset (Site d)) (β : ℝ)
    (B : Finset (Site d) → Prop) :
    lawOf η C Λ β B = (∑ U ∈ (interfaces η Λ).filter B, mass η C Λ β U) / total η C Λ β := by
  unfold lawOf law
  rw [Finset.sum_div]

open scoped Classical in
/-- **Two laws with nearly proportional weights.**  If the weights of the interfaces in the class
`B` are proportional up to a factor `E`, then the probabilities agree up to the factor `E ^ 2`,
divided by the probability of `B`. -/
theorem law_compare (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛ' : Escapes η Λ') (hsub : Λ' ⊆ Λ)
    {B : Finset (Site d) → Prop} {a E : ℝ} (hE : 0 ≤ E) (hin : ∀ U ⊆ Λ, B U → U ⊆ Λ')
    (h : ∀ U, B U → mass η C Λ β U ≤ a * E * mass η C Λ' β U ∧
      a * mass η C Λ' β U ≤ E * mass η C Λ β U) {U : Finset (Site d)} (hU : B U) :
    law η C Λ' β U * lawOf η C Λ β B ≤ E ^ 2 * law η C Λ β U ∧
      law η C Λ β U * lawOf η C Λ' β B ≤ E ^ 2 * law η C Λ' β U := by
  have hT := total_pos η C Λ β
  have hT' := total_pos η C Λ' β
  have hm := mass_nonneg η C Λ β U
  have hm' := mass_nonneg η C Λ' β U
  have e : (interfaces η Λ).filter B = (interfaces η Λ').filter B := by
    refine Finset.ext fun V ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter, mem_interfaces, mem_interfaces]
    exact ⟨fun h' ↦ ⟨⟨hin V h'.1.1 h'.2, h'.1.2⟩, h'.2⟩,
      fun h' ↦ ⟨⟨h'.1.1.trans hsub, h'.1.2⟩, h'.2⟩⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ V ∈ (interfaces η Λ).filter B, mass η C Λ β V := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = ∑ V ∈ (interfaces η Λ').filter B, mass η C Λ' β V := ⟨_, rfl⟩
  have hS₀' : 0 ≤ S' := by
    rw [hS']
    exact Finset.sum_nonneg fun V _ ↦ mass_nonneg η C Λ' β V
  have hST : S ≤ total η C Λ β := by
    rw [hS, total_eq hd hΛ C β]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun V _ _ ↦ mass_nonneg η C Λ β V
  have hST' : S' ≤ total η C Λ' β := by
    rw [hS', total_eq hd hΛ' C β]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun V _ _ ↦ mass_nonneg η C Λ' β V
  have h₁ : S ≤ a * E * S' := by
    rw [hS, hS', e, Finset.mul_sum]
    exact Finset.sum_le_sum fun V hV ↦ (h V (Finset.mem_filter.1 hV).2).1
  have h₂ : a * S' ≤ E * S := by
    rw [hS, hS', e, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun V hV ↦ (h V (Finset.mem_filter.1 hV).2).2
  obtain ⟨h₃, h₄⟩ := h U hU
  rw [lawOf_eq η C Λ β B, lawOf_eq η C Λ' β B, ← hS, ← hS']
  unfold law
  constructor
  · have h₅ : mass η C Λ' β U * S ≤ E ^ 2 * mass η C Λ β U * total η C Λ' β := by
      calc mass η C Λ' β U * S ≤ mass η C Λ' β U * (a * E * S') :=
            mul_le_mul_of_nonneg_left h₁ hm'
        _ = a * mass η C Λ' β U * (E * S') := by ring
        _ ≤ E * mass η C Λ β U * (E * total η C Λ' β) :=
            mul_le_mul h₄ (mul_le_mul_of_nonneg_left hST' hE) (mul_nonneg hE hS₀')
              (mul_nonneg hE hm)
        _ = E ^ 2 * mass η C Λ β U * total η C Λ' β := by ring
    rw [div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hT' hT) hT]
    calc mass η C Λ' β U * S * total η C Λ β
        ≤ E ^ 2 * mass η C Λ β U * total η C Λ' β * total η C Λ β :=
          mul_le_mul_of_nonneg_right h₅ hT.le
      _ = E ^ 2 * mass η C Λ β U * (total η C Λ' β * total η C Λ β) := by ring
  · have h₅ : mass η C Λ β U * S' ≤ E ^ 2 * mass η C Λ' β U * total η C Λ β := by
      calc mass η C Λ β U * S' ≤ a * E * mass η C Λ' β U * S' :=
            mul_le_mul_of_nonneg_right h₃ hS₀'
        _ = E * mass η C Λ' β U * (a * S') := by ring
        _ ≤ E * mass η C Λ' β U * (E * total η C Λ β) :=
            mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left hST hE))
              (mul_nonneg hE hm')
        _ = E ^ 2 * mass η C Λ' β U * total η C Λ β := by ring
    rw [div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hT hT') hT']
    calc mass η C Λ β U * S' * total η C Λ' β
        ≤ E ^ 2 * mass η C Λ' β U * total η C Λ β * total η C Λ' β :=
          mul_le_mul_of_nonneg_right h₅ hT'.le
      _ = E ^ 2 * mass η C Λ' β U * (total η C Λ β * total η C Λ' β) := by ring

theorem exp_sq_le {x : ℝ} (hx : x ≤ 1 / 30) : Real.exp x ^ 2 ≤ 6 / 5 := by
  have h₁ := Real.one_sub_le_exp_neg (1 / 15 : ℝ)
  have h₂ : Real.exp (1 / 15) * Real.exp (-(1 / 15)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₃ : Real.exp (1 / 15) * (1 - 1 / 15) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans h₂.le
  have h₄ : Real.exp x ^ 2 ≤ Real.exp (1 / 15) := by
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith
  linarith

/-- The same for a class `N` of exceptions, with numbers. -/
theorem law_compare_not (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛ' : Escapes η Λ') (hsub : Λ' ⊆ Λ)
    {N : Finset (Site d) → Prop} {a x : ℝ} (hx : x ≤ 1 / 30) (hin : ∀ U ⊆ Λ, ¬ N U → U ⊆ Λ')
    (h : ∀ U, ¬ N U → mass η C Λ β U ≤ a * Real.exp x * mass η C Λ' β U ∧
      a * mass η C Λ' β U ≤ Real.exp x * mass η C Λ β U) {U : Finset (Site d)} (hU : ¬ N U) :
    law η C Λ' β U * (1 - lawOf η C Λ β N) ≤ 6 / 5 * law η C Λ β U ∧
      law η C Λ β U * (1 - lawOf η C Λ' β N) ≤ 6 / 5 * law η C Λ' β U := by
  have e₁ : lawOf η C Λ β (fun U ↦ ¬ N U) = 1 - lawOf η C Λ β N := by
    linarith [lawOf_add_not hd hΛ C β N]
  have e₂ : lawOf η C Λ' β (fun U ↦ ¬ N U) = 1 - lawOf η C Λ' β N := by
    linarith [lawOf_add_not hd hΛ' C β N]
  have key := law_compare (B := fun U ↦ ¬ N U) hd hΛ hΛ' hsub (Real.exp_pos x).le hin h hU
  rw [e₁, e₂] at key
  exact ⟨key.1.trans (mul_le_mul_of_nonneg_right (exp_sq_le hx) (law_nonneg η C Λ β U)),
    key.2.trans (mul_le_mul_of_nonneg_right (exp_sq_le hx) (law_nonneg η C Λ' β U))⟩

theorem le_of_quotient {x y u : ℝ} (hx : 0 ≤ x) (hu : u ≤ 1 / 12)
    (h : x * (1 - u) ≤ 6 / 5 * y) : x ≤ 4 / 3 * y := by
  have h' := mul_nonneg hx (sub_nonneg.2 hu)
  nlinarith

/-- From the interfaces to classes of interfaces. -/
theorem lawOf_le_of_compare (hsub : Λ' ⊆ Λ) {N Q : Finset (Site d) → Prop}
    (hN : lawOf η C Λ β N ≤ 1 / 12)
    (h : ∀ U, ¬ N U → law η C Λ' β U * (1 - lawOf η C Λ β N) ≤ 6 / 5 * law η C Λ β U) :
    lawOf η C Λ' β Q ≤ 4 / 3 * lawOf η C Λ β Q + lawOf η C Λ' β N := by
  classical
  have h₁ : lawOf η C Λ' β Q ≤ ∑ U ∈ interfaces η Λ',
      (4 / 3 * (if Q U then law η C Λ β U else 0) + if N U then law η C Λ' β U else 0) := by
    unfold lawOf
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun U _ ↦ ?_
    have hp := law_nonneg η C Λ β U
    have hp' := law_nonneg η C Λ' β U
    by_cases hQ : Q U
    · rw [ite_eq_left hQ, ite_eq_left hQ]
      by_cases hU : N U
      · rw [ite_eq_left hU]
        linarith
      · rw [ite_eq_right hU, add_zero]
        exact le_of_quotient hp' hN (h U hU)
    · rw [ite_eq_right hQ, ite_eq_right hQ, mul_zero, zero_add]
      split_ifs
      · exact hp'
      · exact le_rfl
  have h₂ : ∑ U ∈ interfaces η Λ', 4 / 3 * (if Q U then law η C Λ β U else 0) ≤
      4 / 3 * lawOf η C Λ β Q := by
    unfold lawOf
    rw [← Finset.mul_sum, Finset.sum_filter]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun U hU ↦ ?_)
      fun U _ _ ↦ ?_) (by norm_num)
    · have hU' := mem_interfaces.1 hU
      exact mem_interfaces.2 ⟨hU'.1.trans hsub, hU'.2⟩
    · split_ifs
      · exact law_nonneg η C Λ β U
      · exact le_rfl
  have h₃ : ∑ U ∈ interfaces η Λ', (if N U then law η C Λ' β U else 0) = lawOf η C Λ' β N := by
    unfold lawOf
    rw [Finset.sum_filter]
  rw [Finset.sum_add_distrib, h₃] at h₁
  linarith

end Compare

/-! ## 2. Freezing one kind of spins -/

section Freeze

variable {η : Site d → ZMod 2} {C Λ P : Finset (Site d)} {β A R : ℝ} {k : Fin d} {n : ℕ}

/-- What the bound `R` on the errors is good for. -/
theorem errors_le (hA : ∀ s, ((layer k C s).card : ℝ) ≤ A)
    (hR : A * Real.exp (-(β - 24 * d) * n) ≤ R) (s : ℤ) :
    (layer k C s).card * Real.exp (-(β - 8 * d) * n) ≤ R ∧
      2 * (layer k C s).card * Real.exp (-(β - 24 * d) * n) ≤ 2 * R := by
  have h₁ : (layer k C s).card * Real.exp (-(β - 24 * d) * n) ≤ R :=
    (mul_le_mul_of_nonneg_right (hA s) (Real.exp_pos _).le).trans hR
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)) h₁, ?_⟩
  · have h₂ : (0 : ℝ) ≤ d * n := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  · linarith

theorem zero_ne_one_mod : (0 : ZMod 2) ≠ 1 := by decide

/-- **Freezing spins far above.**  High interfaces do not become more likely, and for all others the
law hardly changes. -/
theorem freeze_up (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛ' : Escapes η (Λ \ P)) (hΛC : Λ ⊆ C)
    (hβ : 24 * (d : ℝ) ≤ β) (hA : ∀ s, ((layer k C s).card : ℝ) ≤ A)
    (hR : A * Real.exp (-(β - 24 * d) * n) ≤ R) (hR' : R ≤ 1 / 60) {a₁ a₂ a₃ : ℤ}
    (h₁₂ : a₁ + n ≤ a₂) (h₂₃ : a₂ + n ≤ a₃) (hη : ∀ x : Site d, a₁ < x k → η x = 0)
    (hP : ∀ x ∈ P, a₃ < x k) :
    lawOf η C (Λ \ P) β (fun U ↦ ∃ x ∈ U, a₂ < x k) ≤
        lawOf η C Λ β (fun U ↦ ∃ x ∈ U, a₁ < x k) + R ∧
      ∀ U : Finset (Site d), (¬ ∃ x ∈ U, a₂ < x k) →
        law η C (Λ \ P) β U * (1 - lawOf η C Λ β fun U ↦ ∃ x ∈ U, a₂ < x k) ≤
            6 / 5 * law η C Λ β U ∧
          law η C Λ β U * (1 - lawOf η C (Λ \ P) β fun U ↦ ∃ x ∈ U, a₂ < x k) ≤
            6 / 5 * law η C (Λ \ P) β U := by
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h₈ : 8 * (d : ℝ) ≤ β := by linarith
  have hβ₀ : 0 ≤ β := by linarith
  have hη' : ∀ x : Site d, a₁ < x k → η x ≠ 1 := fun x hx ↦ by
    rw [hη x hx]
    exact zero_ne_one_mod
  constructor
  · refine (lawOf_le_prob_reaches (T := fun a ↦ a₂ < a) (c := 1) hd hΛ' C β
      fun x hx ↦ ?_).trans ?_
    · have hx' : a₂ < x k := hx
      exact hη' x (by omega)
    · refine (prob_reaches_frozen_le hβ₀ (fun x hx ↦ ?_) _).trans
        ((prob_up_le hd hΛ hΛC h₈ h₁₂ hη').trans (add_le_add le_rfl (errors_le hA hR _).1))
      have hx' := hP x hx
      exact hη' x (by omega)
  · obtain ⟨a, _, ha⟩ := mass_ratio_up hd hΛ hΛ' hΛC hβ k h₂₃ (c := 0)
      (fun x hx ↦ hη x (by omega)) hP
    have hlow : ∀ U : Finset (Site d), (¬ ∃ x ∈ U, a₂ < x k) → ∀ x ∈ U, x k ≤ a₂ :=
      fun U hU x hx ↦ not_lt.1 fun h ↦ hU ⟨x, hx, h⟩
    intro U hU
    refine law_compare_not hd hΛ hΛ' Finset.sdiff_subset
      ((errors_le hA hR (a₂ + 1)).2.trans (by linarith)) (fun V hV hV' x hx ↦ ?_)
      (fun V hV ↦ ha V (hlow V hV)) hU
    refine Finset.mem_sdiff.2 ⟨hV hx, fun hxP ↦ ?_⟩
    have h₁ := hP x hxP
    have h₂ := hlow V hV' x hx
    omega

/-- **Freezing spins far below.** -/
theorem freeze_down (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛ' : Escapes η (Λ \ P)) (hΛC : Λ ⊆ C)
    (hβ : 24 * (d : ℝ) ≤ β) (hA : ∀ s, ((layer k C s).card : ℝ) ≤ A)
    (hR : A * Real.exp (-(β - 24 * d) * n) ≤ R) (hR' : R ≤ 1 / 60) {b₁ b₂ b₃ : ℤ}
    (h₁₂ : b₂ + n ≤ b₁) (h₂₃ : b₃ + n < b₂) (hη : ∀ x : Site d, x k ≤ b₁ → η x = 1)
    (hP : ∀ x ∈ P, x k ≤ b₃) :
    lawOf η C (Λ \ P) β (fun U ↦ ∃ x ∈ U, x k ≤ b₂) ≤
        lawOf η C Λ β (fun U ↦ ∃ x ∈ U, x k ≤ b₁) + R ∧
      ∀ U : Finset (Site d), (¬ ∃ x ∈ U, x k ≤ b₂) →
        law η C (Λ \ P) β U * (1 - lawOf η C Λ β fun U ↦ ∃ x ∈ U, x k ≤ b₂) ≤
            6 / 5 * law η C Λ β U ∧
          law η C Λ β U * (1 - lawOf η C (Λ \ P) β fun U ↦ ∃ x ∈ U, x k ≤ b₂) ≤
            6 / 5 * law η C (Λ \ P) β U := by
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h₈ : 8 * (d : ℝ) ≤ β := by linarith
  have hβ₀ : 0 ≤ β := by linarith
  have hη' : ∀ x : Site d, x k ≤ b₁ → η x ≠ 0 := fun x hx ↦ by
    rw [hη x hx]
    exact zero_ne_one_mod.symm
  constructor
  · refine (lawOf_le_prob_reaches (T := fun a ↦ a ≤ b₂) (c := 0) hd hΛ' C β
      fun x hx ↦ ?_).trans ?_
    · have hx' : x k ≤ b₂ := hx
      exact hη' x (by omega)
    · refine (prob_reaches_frozen_le hβ₀ (fun x hx ↦ ?_) _).trans
        ((prob_down_le hd hΛ hΛC h₈ h₁₂ hη').trans (add_le_add le_rfl (errors_le hA hR _).1))
      have hx' := hP x hx
      exact hη' x (by omega)
  · obtain ⟨a, _, ha⟩ := mass_ratio_down hd hΛ hΛ' hΛC hβ k h₂₃ (c := 1)
      (fun x hx ↦ hη x (by omega)) hP
    have hhigh : ∀ U : Finset (Site d), (¬ ∃ x ∈ U, x k ≤ b₂) → ∀ x ∈ U, b₂ < x k :=
      fun U hU x hx ↦ not_le.1 fun h ↦ hU ⟨x, hx, h⟩
    intro U hU
    refine law_compare_not hd hΛ hΛ' Finset.sdiff_subset
      ((errors_le hA hR (b₂ - 1)).2.trans (by linarith)) (fun V hV hV' x hx ↦ ?_)
      (fun V hV ↦ ha V (hhigh V hV)) hU
    refine Finset.mem_sdiff.2 ⟨hV hx, fun hxP ↦ ?_⟩
    have h₁ := hP x hxP
    have h₂ := hhigh V hV' x hx
    omega

end Freeze

/-! ## 3. The laws in `C` and in `D` -/

section Region

variable {η : Site d → ZMod 2} {C D P M : Finset (Site d)} {β A R δ : ℝ} {k : Fin d} {n : ℕ}

/-- If only one of two kinds of spins is frozen, each frozen spin still has its line. -/
theorem escapes_sdiff (hC : Escapes η C) (hD : Escapes η D) (hPD : ∀ x ∈ P, x ∉ D)
    (hcover : ∀ x ∈ C, x ∉ D → x ∈ P ∨ x ∈ M) (hPM : ∀ x ∈ P, ∀ y ∈ M, η x ≠ η y) :
    Escapes η (C \ P) := by
  intro x hx
  by_cases hxC : x ∈ C
  · have hxP : x ∈ P := by
      by_contra h
      exact hx (Finset.mem_sdiff.2 ⟨hxC, h⟩)
    have key : ∀ y : Site d, y ∉ D ∧ η y = η x → y ∉ C \ P ∧ η y = η x := by
      refine fun y hy ↦ ⟨fun hyC ↦ ?_, hy.2⟩
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.1 hyC
      exact (hcover y h₁ hy.1).elim h₂ fun h₃ ↦ hPM x hxP y h₃ hy.2.symm
    obtain ⟨i, h⟩ := hD x (hPD x hxP)
    exact ⟨i, h.imp (fun h n ↦ key _ (h n)) fun h n ↦ key _ (h n)⟩
  · have key : ∀ y : Site d, y ∉ C ∧ η y = η x → y ∉ C \ P ∧ η y = η x :=
      fun _ hy ↦ ⟨fun hyC ↦ hy.1 (Finset.mem_sdiff.1 hyC).1, hy.2⟩
    obtain ⟨i, h⟩ := hC x hxC
    exact ⟨i, h.imp (fun h n ↦ key _ (h n)) fun h n ↦ key _ (h n)⟩

/-- **From a long cylinder to the true law.**  In `C` the interface seldom goes above the height
`a₁` or down to `b₁`.  The spins in `C \ D` are frozen, those with the value `0` above `a₃` and
those with the value `1` at most at `b₃`.  Then in `D` the interface seldom goes above `a₂` or down
to `b₂`, and for the interfaces between these heights the two laws differ by a factor of at most
`2`. -/
theorem true_law (hd : 2 ≤ d) (hC : Escapes η C) (hD : Escapes η D) (hDC : D ⊆ C)
    (hβ : 24 * (d : ℝ) ≤ β) (hA : ∀ s, ((layer k C s).card : ℝ) ≤ A)
    (hR : A * Real.exp (-(β - 24 * d) * n) ≤ R) (hR' : R ≤ 1 / 60) (hδ : δ ≤ 1 / 60)
    {a₁ a₂ a₃ b₁ b₂ b₃ : ℤ} (ha₁₂ : a₁ + n ≤ a₂) (ha₂₃ : a₂ + n ≤ a₃) (hb₁₂ : b₂ + n ≤ b₁)
    (hb₂₃ : b₃ + n < b₂) (hη₀ : ∀ x : Site d, a₁ < x k → η x = 0)
    (hη₁ : ∀ x : Site d, x k ≤ b₁ → η x = 1) (hup : ∀ x ∈ C, x ∉ D → η x = 0 → a₃ < x k)
    (hdown : ∀ x ∈ C, x ∉ D → η x = 1 → x k ≤ b₃)
    (hH : lawOf η C C β (fun U ↦ ∃ x ∈ U, a₁ < x k ∨ x k ≤ b₁) ≤ δ) :
    lawOf η C D β (fun U ↦ ∃ x ∈ U, a₂ < x k ∨ x k ≤ b₂) ≤ 6 * (δ + R) ∧
      ∀ U : Finset (Site d), (¬ ∃ x ∈ U, a₂ < x k ∨ x k ≤ b₂) →
        law η C C β U ≤ 2 * law η C D β U ∧ law η C D β U ≤ 2 * law η C C β U := by
  -- the two kinds of frozen spins
  obtain ⟨P, hP⟩ : ∃ P : Finset (Site d), ∀ x, x ∈ P ↔ x ∈ C ∧ x ∉ D ∧ η x = 0 :=
    ⟨(C \ D).filter fun x ↦ η x = 0, fun _ ↦ by
      rw [Finset.mem_filter, Finset.mem_sdiff, and_assoc]⟩
  obtain ⟨M, hM⟩ : ∃ M : Finset (Site d), ∀ x, x ∈ M ↔ x ∈ C ∧ x ∉ D ∧ η x = 1 :=
    ⟨(C \ D).filter fun x ↦ η x = 1, fun _ ↦ by
      rw [Finset.mem_filter, Finset.mem_sdiff, and_assoc]⟩
  have hcover : ∀ x ∈ C, x ∉ D → x ∈ P ∨ x ∈ M := by
    intro x hx hxD
    by_cases h : η x = 0
    · exact Or.inl ((hP x).2 ⟨hx, hxD, h⟩)
    · exact Or.inr ((hM x).2 ⟨hx, hxD, eq_one_of_ne_zero _ h⟩)
  have hPM : ∀ x ∈ P, ∀ y ∈ M, η x ≠ η y := by
    intro x hx y hy
    rw [((hP x).1 hx).2.2, ((hM y).1 hy).2.2]
    exact zero_ne_one_mod
  have hCP : Escapes η (C \ P) :=
    escapes_sdiff hC hD (fun x hx ↦ ((hP x).1 hx).2.1) hcover hPM
  have hCM : Escapes η (C \ M) :=
    escapes_sdiff hC hD (fun x hx ↦ ((hM x).1 hx).2.1) (fun x hx hxD ↦ (hcover x hx hxD).symm)
      fun x hx y hy ↦ (hPM y hy x hx).symm
  have eD : (C \ P) \ M = D := by
    refine Finset.ext fun x ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨⟨hDC h, fun h' ↦ ((hP x).1 h').2.1 h⟩,
      fun h' ↦ ((hM x).1 h').2.1 h⟩⟩
    by_contra hxD
    exact (hcover x h.1.1 hxD).elim h.1.2 h.2
  have eD' : (C \ M) \ P = D := by
    refine Finset.ext fun x ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨⟨hDC h, fun h' ↦ ((hM x).1 h').2.1 h⟩,
      fun h' ↦ ((hP x).1 h').2.1 h⟩⟩
    by_contra hxD
    exact (hcover x h.1.1 hxD).elim h.2 h.1.2
  have hP' : ∀ x ∈ P, a₃ < x k := fun x hx ↦
    hup x ((hP x).1 hx).1 ((hP x).1 hx).2.1 ((hP x).1 hx).2.2
  have hM' : ∀ x ∈ M, x k ≤ b₃ := fun x hx ↦
    hdown x ((hM x).1 hx).1 ((hM x).1 hx).2.1 ((hM x).1 hx).2.2
  have hR₀ : 0 ≤ R := le_trans (mul_nonneg ((Nat.cast_nonneg _).trans (hA 0))
    (Real.exp_pos _).le) hR
  have hδ₀ : 0 ≤ δ := (lawOf_nonneg η C C β _).trans hH
  -- in `C`
  have u₁ : lawOf η C C β (fun U ↦ ∃ x ∈ U, a₁ < x k) ≤ δ := by
    refine le_trans (lawOf_mono fun U _ hU ↦ ?_) hH
    obtain ⟨x, hx, h⟩ := hU
    exact ⟨x, hx, Or.inl h⟩
  have w₁ : lawOf η C C β (fun U ↦ ∃ x ∈ U, x k ≤ b₁) ≤ δ := by
    refine le_trans (lawOf_mono fun U _ hU ↦ ?_) hH
    obtain ⟨x, hx, h⟩ := hU
    exact ⟨x, hx, Or.inr h⟩
  have u₂ : lawOf η C C β (fun U ↦ ∃ x ∈ U, a₂ < x k) ≤ δ := by
    refine le_trans (lawOf_mono fun U _ hU ↦ ?_) u₁
    obtain ⟨x, hx, h⟩ := hU
    exact ⟨x, hx, by omega⟩
  have w₂ : lawOf η C C β (fun U ↦ ∃ x ∈ U, x k ≤ b₂) ≤ δ := by
    refine le_trans (lawOf_mono fun U _ hU ↦ ?_) w₁
    obtain ⟨x, hx, h⟩ := hU
    exact ⟨x, hx, by omega⟩
  -- the upper spins are frozen
  obtain ⟨p₁, q₁⟩ := freeze_up hd hC hCP (Finset.Subset.refl C) hβ hA hR hR' ha₁₂ ha₂₃ hη₀ hP'
  have w₃ := lawOf_le_of_compare (Q := fun U ↦ ∃ x ∈ U, x k ≤ b₁) Finset.sdiff_subset
    (u₂.trans (by linarith)) fun U hU ↦ (q₁ U hU).1
  have w₄ : lawOf η C (C \ P) β (fun U ↦ ∃ x ∈ U, x k ≤ b₂) ≤
      lawOf η C (C \ P) β (fun U ↦ ∃ x ∈ U, x k ≤ b₁) := by
    refine lawOf_mono fun U _ hU ↦ ?_
    obtain ⟨x, hx, h⟩ := hU
    exact ⟨x, hx, by omega⟩
  -- the lower spins are frozen
  obtain ⟨p₂, q₂⟩ := freeze_down hd hC hCM (Finset.Subset.refl C) hβ hA hR hR' hb₁₂ hb₂₃ hη₁ hM'
  have u₃ := lawOf_le_of_compare (Q := fun U ↦ ∃ x ∈ U, a₁ < x k) Finset.sdiff_subset
    (w₂.trans (by linarith)) fun U hU ↦ (q₂ U hU).1
  -- both kinds are frozen
  obtain ⟨p₃, q₃⟩ := freeze_down (P := M) hd hCP (by rw [eD]; exact hD) Finset.sdiff_subset hβ hA
    hR hR' hb₁₂ hb₂₃ hη₁ hM'
  obtain ⟨p₄, _⟩ := freeze_up (P := P) hd hCM (by rw [eD']; exact hD) Finset.sdiff_subset hβ hA
    hR hR' ha₁₂ ha₂₃ hη₀ hP'
  rw [eD] at p₃ q₃
  rw [eD'] at p₄
  constructor
  · have h₁ : lawOf η C D β (fun U ↦ ∃ x ∈ U, a₂ < x k ∨ x k ≤ b₂) ≤
        lawOf η C D β (fun U ↦ (∃ x ∈ U, a₂ < x k) ∨ ∃ x ∈ U, x k ≤ b₂) := by
      refine lawOf_mono fun U _ hU ↦ ?_
      obtain ⟨x, hx, h⟩ := hU
      exact h.imp (fun h ↦ ⟨x, hx, h⟩) fun h ↦ ⟨x, hx, h⟩
    have h₂ : lawOf η C D β (fun U ↦ (∃ x ∈ U, a₂ < x k) ∨ ∃ x ∈ U, x k ≤ b₂) ≤
        lawOf η C D β (fun U ↦ ∃ x ∈ U, a₂ < x k) + lawOf η C D β (fun U ↦ ∃ x ∈ U, x k ≤ b₂) :=
      lawOf_or_le _ _
    linarith
  · intro U hU
    have hU₁ : ¬ ∃ x ∈ U, a₂ < x k := fun ⟨x, hx, h⟩ ↦ hU ⟨x, hx, Or.inl h⟩
    have hU₂ : ¬ ∃ x ∈ U, x k ≤ b₂ := fun ⟨x, hx, h⟩ ↦ hU ⟨x, hx, Or.inr h⟩
    have r₁ := le_of_quotient (law_nonneg η C (C \ P) β U) (u₂.trans (by linarith)) (q₁ U hU₁).1
    have r₂ := le_of_quotient (law_nonneg η C C β U) (p₁.trans (by linarith)) (q₁ U hU₁).2
    have r₃ := le_of_quotient (law_nonneg η C D β U) (w₄.trans (w₃.trans (by linarith)))
      (q₃ U hU₂).1
    have r₄ := le_of_quotient (law_nonneg η C (C \ P) β U) (p₃.trans (by linarith)) (q₃ U hU₂).2
    have h₀ := law_nonneg η C C β U
    have h₀' := law_nonneg η C D β U
    constructor <;> linarith

end Region

/-! ## 4. Variances -/

section Variance

variable {Ω : Type*} {F F' : Finset Ω} {p p' g h : Ω → ℝ} {a b δ : ℝ}

/-- The mean is the best constant. -/
theorem sum_sq_mean_le (h₁ : ∑ x ∈ F, p x = 1) (g : Ω → ℝ) (m : ℝ) :
    ∑ x ∈ F, p x * (g x - ∑ y ∈ F, p y * g y) ^ 2 ≤ ∑ x ∈ F, p x * (g x - m) ^ 2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ∑ y ∈ F, p y * g y := ⟨_, rfl⟩
  rw [← hμ]
  have e : ∑ x ∈ F, p x * (g x - m) ^ 2 = ∑ x ∈ F, p x * (g x - μ) ^ 2 +
      (2 * (μ - m) * ∑ x ∈ F, p x * g x + (m ^ 2 - μ ^ 2) * ∑ x ∈ F, p x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e, ← hμ, h₁]
  have h := sq_nonneg (μ - m)
  nlinarith

/-- **From one law to another.**  On the set `S` the second law is at most twice the first one, and
outside it has probability at most `δ`.  Then the variance of `g` under the second law is bounded by
that of a function `h` under the first law that agrees with `g` on `S`. -/
theorem variance_compare {S : Ω → Prop} [DecidablePred S] (hp : ∀ x ∈ F, 0 ≤ p x)
    (hp' : ∀ x ∈ F', 0 ≤ p' x) (h₁ : ∑ x ∈ F, p x = 1) (h₁' : ∑ x ∈ F', p' x = 1)
    (hS : ∀ x ∈ F', S x → x ∈ F ∧ p' x ≤ 2 * p x)
    (hδ : ∑ x ∈ F', (if S x then 0 else p' x) ≤ δ) (hg : ∀ x, a ≤ g x ∧ g x ≤ b)
    (hh : ∀ x, a ≤ h x ∧ h x ≤ b) (e : ∀ x, S x → h x = g x) :
    ∑ x ∈ F', p' x * (g x - ∑ y ∈ F', p' y * g y) ^ 2 ≤
      2 * ∑ x ∈ F, p x * (h x - ∑ y ∈ F, p y * h y) ^ 2 + δ * (b - a) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ y ∈ F, p y * h y := ⟨_, rfl⟩
  have ham : a ≤ m := by
    calc a = ∑ y ∈ F, p y * a := by rw [← Finset.sum_mul, h₁, one_mul]
      _ ≤ ∑ y ∈ F, p y * h y :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hh y).1 (hp y hy)
      _ = m := hm.symm
  have hmb : m ≤ b := by
    calc m = ∑ y ∈ F, p y * h y := hm
      _ ≤ ∑ y ∈ F, p y * b :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hh y).2 (hp y hy)
      _ = b := by rw [← Finset.sum_mul, h₁, one_mul]
  rw [← hm]
  refine (sum_sq_mean_le h₁' g m).trans ?_
  have hnn : ∀ x ∈ F, 0 ≤ 2 * (p x * (h x - m) ^ 2) := fun x hx ↦
    mul_nonneg zero_le_two (mul_nonneg (hp x hx) (sq_nonneg _))
  have h₂ : ∀ x ∈ F', p' x * (g x - m) ^ 2 ≤ (if S x then 2 * (p x * (h x - m) ^ 2) else 0) +
      (if S x then 0 else p' x) * (b - a) ^ 2 := by
    intro x hx
    by_cases hSx : S x
    · rw [ite_eq_left hSx, ite_eq_left hSx, zero_mul, add_zero, e x hSx, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hS x hx hSx).2 (sq_nonneg _)
    · rw [ite_eq_right hSx, ite_eq_right hSx, zero_add]
      refine mul_le_mul_of_nonneg_left (sq_le_sq' ?_ ?_) (hp' x hx)
      · linarith [(hg x).1]
      · linarith [(hg x).2]
  have h₃ : ∑ x ∈ F', (if S x then 2 * (p x * (h x - m) ^ 2) else 0) ≤
      2 * ∑ x ∈ F, p x * (h x - m) ^ 2 := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x hx _ ↦ hnn x hx
    have hx' := Finset.mem_filter.1 hx
    exact (hS x hx'.1 hx'.2).1
  refine (Finset.sum_le_sum h₂).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  exact add_le_add h₃ (mul_le_mul_of_nonneg_right hδ (sq_nonneg _))

end Variance

end ColdIsing.TrueLaw
