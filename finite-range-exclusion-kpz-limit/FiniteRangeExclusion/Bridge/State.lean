/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Harris

/-!
# The state of the exclusion process

Almost surely the box processes stop changing on every interval, so `state` is their limit; and it
differs from the box process `N` on `[-L, L]` with probability at most `C e^{-N}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FiniteRangeExclusion.Bridge

variable {p : ℤ →₀ ℝ≥0}

theorem agreeOn_refl (L : ℝ) (S : Config × ℤ) : AgreeOn L S S := ⟨fun _ _ => rfl, rfl⟩

theorem AgreeOn.trans {L : ℝ} {S T U : Config × ℤ} (h : AgreeOn L S T) (h' : AgreeOn L T U) :
    AgreeOn L S U :=
  ⟨fun y hy => (h.1 y hy).trans (h'.1 y hy), h.2.trans h'.2⟩

theorem agreeOn_of_steps {L : ℝ} {r : ℕ → Config × ℤ} {N M : ℕ} (hNM : N ≤ M)
    (h : ∀ K, N ≤ K → AgreeOn L (r K) (r (K + 1))) : AgreeOn L (r N) (r M) := by
  induction M, hNM using Nat.le_induction with
  | base => exact agreeOn_refl _ _
  | succ M hM ih => exact ih.trans (h M hM)

/-- A sequence whose steps stop changing on every interval has a limit. -/
theorem limUnder_agree {r : ℕ → Config × ℤ}
    (h : ∀ L : ℕ, ∀ᶠ N in atTop, AgreeOn L (r N) (r (N + 1))) (L : ℝ) (N : ℕ)
    (hN : ∀ K, N ≤ K → AgreeOn L (r K) (r (K + 1))) : AgreeOn L (r N) (limUnder atTop r) := by
  have ev : ∀ L : ℕ, ∃ N, ∀ M, N ≤ M → AgreeOn L (r N) (r M) := by
    intro L
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h L)
    exact ⟨N, fun M hM => agreeOn_of_steps hM hN⟩
  choose K hK using ev
  have hy : ∀ y : ℤ, |(y : ℝ)| ≤ (y.natAbs : ℕ) := by
    intro y
    rw [Nat.cast_natAbs, Int.cast_abs]
  set z : Config × ℤ := (fun y => (r (K y.natAbs)).1 y, (r (K 0)).2) with hz
  have ht : Tendsto r atTop (𝓝 z) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun y => ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (K y.natAbs)] with M hM
      exact (hK _ M hM).1 y (hy y)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (K 0)] with M hM
      exact (hK 0 M hM).2
  rw [ht.limUnder_eq]
  have key : ∀ᶠ M in atTop, AgreeOn L (r N) (r M) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact agreeOn_of_steps hM hN
  refine ⟨fun y hyL => ?_, ?_⟩
  · obtain ⟨M, h1, h2⟩ := (key.and (eventually_ge_atTop (K y.natAbs))).exists
    exact (h1.1 y hyL).trans ((hK _ M h2).1 y (hy y)).symm
  · obtain ⟨M, h1, h2⟩ := (key.and (eventually_ge_atTop (K 0))).exists
    exact h1.2.trans (hK 0 M h2).2.symm

theorem summable_exp_neg : Summable fun N : ℕ => Real.exp (-(N : ℝ)) := by
  have e : ∀ N : ℕ, Real.exp (-(N : ℝ)) = Real.exp (-1) ^ N := by
    intro N
    rw [← Real.exp_nat_mul, mul_neg_one]
  simp only [e]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))

/-- **Harris.** Almost surely the box processes stop changing on every interval. -/
theorem ae_eventually_step (hp : p.support.Nonempty) (η : Config) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ L : ℕ, ∀ᶠ N in atTop,
      AgreeOn L (runFinite (exclusion p) ω N t η) (runFinite (exclusion p) ω (N + 1) t η) := by
  rw [ae_all_iff]
  intro L
  obtain ⟨C, C0, h⟩ := measure_step_ne hp ht L
  have h := h η
  have hfin : ∑' N : ℕ, clockLaw ℤ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t η)
      (runFinite (exclusion p) ω (N + 1) t η)} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => mul_nonneg C0 (Real.exp_pos _).le)
      (summable_exp_neg.mul_left C)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with N hN
  exact not_not.1 hN

/-- The state differs from the box process `N` only rarely. -/
theorem measure_state_ne (hp : p.support.Nonempty) {t : ℝ} (ht : 0 ≤ t) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Config) (N : ℕ), clockLaw ℤ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t η)
      (state (exclusion p) ω t η)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ))) := by
  obtain ⟨C, C0, h⟩ := measure_step_ne hp ht L
  have hs := summable_exp_neg
  set S : ℝ := ∑' M : ℕ, Real.exp (-(M : ℝ)) with hS
  have S0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨C * S, mul_nonneg C0 S0, fun η N => ?_⟩
  have sub : ∀ᵐ ω ∂(clockLaw ℤ), ω ∈ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t η)
        (state (exclusion p) ω t η)} →
      ω ∈ ⋃ M : ℕ, {ω | ¬ AgreeOn L (runFinite (exclusion p) ω (N + M) t η)
        (runFinite (exclusion p) ω (N + M + 1) t η)} := by
    filter_upwards [ae_eventually_step hp η ht] with ω hω hne
    by_contra hc
    simp only [mem_iUnion, not_exists, mem_setOf_eq, not_not] at hc
    refine hne (limUnder_agree (r := fun N => runFinite (exclusion p) ω N t η) hω L N
      fun K hK => ?_)
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hK
    exact hc M
  refine (measure_mono_ae sub).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum fun M => h η (N + M)).trans ?_
  have e : ∀ M : ℕ, C * Real.exp (-((N + M : ℕ) : ℝ)) =
      C * Real.exp (-(N : ℝ)) * Real.exp (-(M : ℝ)) := by
    intro M
    rw [mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun M => mul_nonneg (mul_nonneg C0 (Real.exp_pos _).le)
    (Real.exp_pos _).le) (hs.mul_left _), tsum_mul_left, ← hS]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end FiniteRangeExclusion.Bridge
