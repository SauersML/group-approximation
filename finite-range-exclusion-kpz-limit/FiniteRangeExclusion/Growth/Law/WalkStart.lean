/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.CornerTight

/-!
# A start made of two random walks is tight

The start has the height `0` at the site `0`, and to the right and to the left of it a random walk
with `N` steps, with the slopes `tanh (b / ρ)` and `tanh (a / ρ)`.  For `a = b = 0` this is the
start in equilibrium.  On the scale `ρ` such a start lies in one compact set of continuous functions
up to a small probability, for all `ρ` and all `N` at once (`walks_controlled`).
-/

@[expose] public section


set_option autoImplicit false

open Set

namespace FiniteRangeExclusion.Growth.Law

open Starts Walk

/-- The starts with height `0` at the site `0` that do not lie in the compact set. -/
def Astray (A : ℝ) (δ : ℕ → ℝ) (ρ : ℝ) : Set Front :=
  {h | h 0 = 0 ∧ curve ρ h ∉ Controlled A δ}

open Classical in
/-- The indicator of these starts. -/
noncomputable def astray (A : ℝ) (δ : ℕ → ℝ) (ρ : ℝ) (h : Front) : ℝ :=
  if h ∈ Astray A δ ρ then 1 else 0

lemma astray_of_mem {A : ℝ} {δ : ℕ → ℝ} {ρ : ℝ} {h : Front} (hh : h ∈ Astray A δ ρ) :
    astray A δ ρ h = 1 :=
  if_pos hh

lemma astray_of_notMem {A : ℝ} {δ : ℕ → ℝ} {ρ : ℝ} {h : Front} (hh : h ∉ Astray A δ ρ) :
    astray A δ ρ h = 0 :=
  if_neg hh

lemma astray_nonneg (A : ℝ) (δ : ℕ → ℝ) (ρ : ℝ) (h : Front) : 0 ≤ astray A δ ρ h := by
  by_cases hh : h ∈ Astray A δ ρ
  · rw [astray_of_mem hh]
    exact zero_le_one
  · rw [astray_of_notMem hh]

/-- **Two random walks are tight**, on the scale `ρ`, for all `ρ` and all numbers of steps. -/
theorem walks_controlled (a b : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (A : ℝ) (δ : ℕ → ℝ), (∀ k, 0 < δ k) ∧
    ∀ (ρ : ℝ) (N : ℕ), 1 ≤ ρ →
      (Summable fun h ↦ boxWeight N (a / ρ) (b / ρ) h * astray A δ ρ h) ∧
        ∑' h, boxWeight N (a / ρ) (b / ρ) h * astray A δ ρ h ≤ ε := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = |a| + |b| := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by
    rw [hQ]
    positivity
  have Qa : |-a| ≤ Q := by
    rw [hQ, abs_neg]
    linarith [abs_nonneg b]
  have Qb : |b| ≤ Q := by
    rw [hQ]
    linarith [abs_nonneg a]
  obtain ⟨L, δ, L0, hδ, hcalm⟩ := exists_calm Q (half_pos hε)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * 0 + 2 * (Q + 1) + L + 2 := ⟨_, rfl⟩
  refine ⟨A, δ, fun k ↦ (hδ k).1, fun ρ N hρ ↦ ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨F, hF⟩ : ∃ F : Front → ℝ, F = astray A δ ρ := ⟨_, rfl⟩
  have F0 : ∀ h, |F h| = F h := fun h ↦ by
    rw [hF]
    exact abs_of_nonneg (astray_nonneg A δ ρ h)
  obtain ⟨m, hm⟩ : ∃ m : ℤ → ℝ, m = fun u : ℤ ↦ Real.exp (-(2 * (a / ρ - b / ρ) * u)) *
      mean (-(a / ρ)) N fun l ↦ mean (b / ρ) N fun r ↦ F (corner u l r) := ⟨_, rfl⟩
  have off : ∀ u : ℤ, u ≠ 0 → m u = 0 := by
    intro u hu
    have h1 : ∀ l r, F (corner u l r) = 0 := fun l r ↦ by
      rw [hF]
      refine astray_of_notMem fun h2 ↦ hu ?_
      have h3 : corner u l r 0 = 0 := h2.1
      rw [corner_zero] at h3
      omega
    rw [hm]
    simp only [h1, mean_const, mul_zero]
  have h0 : m 0 ≤ ε := by
    have h1 : (mean (-(a / ρ)) N fun l ↦ mean (b / ρ) N fun r ↦ F (corner 0 l r)) ≤
        chance (-(a / ρ)) N {l | ¬ Calm Q L δ ρ l} + chance (b / ρ) N {l | ¬ Calm Q L δ ρ l} := by
      refine mean_pair_le (E := fun l r ↦ corner 0 l r ∈ Astray A δ ρ)
        (fun l r ↦ ?_) fun l r hl hr h4 ↦ ?_
      · rw [hF]
        unfold astray
        exact le_of_eq (ite_one_congr Iff.rfl)
      · by_contra h5
        obtain ⟨h6, h7⟩ := not_or.1 h5
        refine h4.2 ?_
        rw [hA]
        refine curve_controlled hl hr hρ Q0 L0 hδ (not_not.1 h6) (not_not.1 h7) ?_
        rw [Int.cast_zero, abs_zero, zero_mul]
    have h4 := hcalm (-a) ρ Qa hρ0 N
    have h5 := hcalm b ρ Qb hρ0 N
    rw [neg_div] at h4
    have h7 : m 0 = Real.exp (-(2 * (a / ρ - b / ρ) * ((0 : ℤ) : ℝ))) *
        mean (-(a / ρ)) N fun l ↦ mean (b / ρ) N fun r ↦ F (corner 0 l r) := congrFun hm 0
    have h6 : m 0 = mean (-(a / ρ)) N fun l ↦ mean (b / ρ) N fun r ↦ F (corner 0 l r) := by
      rw [h7, Int.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
    rw [h6]
    linarith
  have s0 : HasSum m (m 0) := hasSum_single 0 off
  have s1 : Summable fun h ↦ boxWeight N (a / ρ) (b / ρ) h * F h := by
    refine summable_corner ?_
    simp only [F0]
    rw [hm] at s0
    exact s0.summable
  rw [← hF]
  refine ⟨s1, ?_⟩
  rw [tsum_corner s1]
  have e : ∑' u, m u = m 0 := s0.tsum_eq
  rw [← e, hm] at h0
  exact h0

end FiniteRangeExclusion.Growth.Law
