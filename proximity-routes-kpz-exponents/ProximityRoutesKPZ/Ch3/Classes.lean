/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 3, Lemma 3.3: counting failures over classes of independent rings

The rings split into `b` classes, and the numbers of failures in the rings of one class are
independent. So many failures are very unlikely.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Real Finset

namespace ProximityRoutesKPZ
namespace Ch3

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Markov's inequality for a sum of independent numbers of failures. -/
lemma tail_indep {ι : Type*} {s : Finset ι} {N : ι → Ω → ℝ} (meas : ∀ i, Measurable (N i))
    (ind : iIndepFun (fun i : s => N i) P) {θ ε m : ℝ} (θ0 : 0 ≤ θ)
    (int : ∀ i ∈ s, Integrable (fun ω => exp (θ * N i ω)) P)
    (mom : ∀ i ∈ s, ∫ ω, exp (θ * N i ω) ∂P ≤ 1 + ε) :
    P.real {ω | m ≤ ∑ i ∈ s, N i ω} ≤ exp (-θ * m) * (1 + ε) ^ s.card := by
  set M : s → Ω → ℝ := fun i => N i with hM
  have mM : ∀ i, Measurable (M i) := fun i => meas i
  have sum : (fun ω => ∑ i ∈ s, N i ω) = ∑ i : s, M i := by
    funext ω
    rw [Finset.sum_apply]
    exact (Finset.sum_coe_sort s (fun i => N i ω)).symm
  have iS : Integrable (fun ω => exp (θ * (∑ i : s, M i) ω)) P :=
    ind.integrable_exp_mul_sum mM fun i _ => int i i.2
  have mk := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i : s, M i) (t := θ) m θ0 iS
  have e : {ω | m ≤ ∑ i ∈ s, N i ω} = {ω | m ≤ (∑ i : s, M i) ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sum]
  rw [e]
  refine mk.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [ind.mgf_sum mM]
  have le : ∏ i : s, mgf (M i) P θ ≤ ∏ _i : s, (1 + ε) :=
    Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => mom i i.2
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at le

/-- Failures over all rings, where the rings of one class are independent. -/
lemma tail_classes {ι : Type*} [DecidableEq ι] {s : Finset ι} {b : ℕ} (b0 : 0 < b)
    (cls : ι → ℕ) (hc : ∀ i ∈ s, cls i < b) {N : ι → Ω → ℝ} (meas : ∀ i, Measurable (N i))
    (ind : ∀ r < b, iIndepFun (fun i : s.filter (fun i => cls i = r) => N i) P) {θ ε m : ℝ}
    (θ0 : 0 ≤ θ) (ε0 : 0 ≤ ε) (int : ∀ i ∈ s, Integrable (fun ω => exp (θ * N i ω)) P)
    (mom : ∀ i ∈ s, ∫ ω, exp (θ * N i ω) ∂P ≤ 1 + ε) :
    P.real {ω | m ≤ ∑ i ∈ s, N i ω} ≤ b * (exp (-θ * (m / b)) * (1 + ε) ^ s.card) := by
  have bR : (0 : ℝ) < b := by exact_mod_cast b0
  have sub : {ω | m ≤ ∑ i ∈ s, N i ω} ⊆
      ⋃ r ∈ range b, {ω | m / b ≤ ∑ i ∈ s.filter (fun i => cls i = r), N i ω} := by
    intro ω h
    rw [Set.mem_ofPred_eq] at h
    by_contra no
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at no
    have split := Finset.sum_fiberwise_of_maps_to (s := s) (t := range b) (g := cls)
      (fun i hi => mem_range.2 (hc i hi)) (fun i => N i ω)
    have lt : ∑ r ∈ range b, ∑ i ∈ s.filter (fun i => cls i = r), N i ω
        < ∑ _r ∈ range b, m / b :=
      Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) no
    rw [split, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ bR.ne'] at lt
    linarith
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have each : ∀ r ∈ range b,
      P.real {ω | m / b ≤ ∑ i ∈ s.filter (fun i => cls i = r), N i ω}
        ≤ exp (-θ * (m / b)) * (1 + ε) ^ s.card := by
    intro r hr
    have t := tail_indep (P := P) (s := s.filter (fun i => cls i = r)) (m := m / b) meas
      (ind r (mem_range.1 hr)) θ0 (fun i hi => int i (mem_filter.1 hi).1)
      (fun i hi => mom i (mem_filter.1 hi).1)
    exact t.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (card_filter_le _ _)) (exp_pos _).le)
  refine (sum_le_sum each).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end Ch3
end ProximityRoutesKPZ
