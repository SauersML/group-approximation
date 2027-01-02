/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Walks

/-!
# The stationary current fluctuates by at most a multiple of `t ^ (1/3)`

For independent sites whose density is within `β / (2 τ)` of one half, the number of particles
which jump from `-1` to `0` up to time `τ ^ 3` is within `C τ` of `ρ (1 - ρ) τ ^ 3`, except with
small probability (`current_tight`).
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

open FiniteRangeExclusion FiniteRangeExclusion.Donsker

/-- The flux of particles from `-1` to `0` up to time `t`. -/
noncomputable def current (t : ℝ) (η : Config) (ω : Marks ℤ) : ℤ := (full jumpOne t ω η).2

theorem measurable_current (t : ℝ) :
    Measurable fun p : Config × Marks ℤ => current t p.1 p.2 :=
  measurable_snd.comp (measurable_full (p := jumpOne) t)

variable (ν : Measure Bool) [IsProbabilityMeasure ν]

/-- The sites and the clocks. -/
noncomputable def jointLaw : Measure (Config × Marks ℤ) := (productLaw ν).prod (clockLaw ℤ)

instance isProbabilityMeasure_jointLaw : IsProbabilityMeasure (jointLaw ν) := by
  have := isProbabilityMeasure_clockLaw ℤ
  unfold jointLaw
  infer_instance

/-- The constants of the choice of scales. -/
theorem current_scales {β τ : ℝ} {M k h D : ℕ} (hβ : 0 ≤ β) (hτ : 1000 + 8 * (2 + 7 * β) ≤ τ)
    (hM : 1000 + 100 * (2 + 7 * β) ≤ (M : ℝ)) (hMτ : (M : ℝ) ≤ τ / 48)
    (hk1 : (τ ^ 3 + M ^ 2 * τ) / 4 ≤ k) (hk2 : (k : ℝ) ≤ (τ ^ 3 + M ^ 2 * τ) / 4 + 1)
    (hh1 : (M : ℝ) * τ ^ 2 ≤ h) (hh2 : (h : ℝ) ≤ M * τ ^ 2 + 1)
    (hD1 : (1 + 7 * β) * M * τ ≤ D) (hD2 : (D : ℝ) ≤ (2 + 7 * β) * M * τ) :
    ((k : ℝ) + 2 * h) + (k + 2 * h) ≤ τ ^ 3 ∧ D + 1 ≤ 2 * h ∧ 6 * h ≤ k ∧
      11 * ((M : ℝ) / (8 * τ)) ^ 2 * ((k + 2 * h) + (k + 2 * h)) + 2 * ((M : ℝ) ^ 2 / 8 * τ)
        ≤ 4 * ((M : ℝ) / (8 * τ)) * (2 * h - D - 1) - 4 * (1 / τ) * (4 * h + D + 1)
          - 2 * ((M : ℝ) ^ 2 * τ / 16) ∧
      τ ^ 3 < 4 * k - 2 * D - 2 - (M : ℝ) ^ 2 / 8 * τ - 4 * (1 / τ) * (4 * h + D + 1)
        - 2 * ((M : ℝ) ^ 2 * τ / 16) := by
  set c : ℝ := 2 + 7 * β with hc
  have c2 : 2 ≤ c := by linarith
  have τ0 : 0 < τ := by linarith
  have τ1 : 1000 ≤ τ := by linarith
  have M1 : 1000 ≤ (M : ℝ) := by linarith
  have M0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have tau2 : 1000 * τ ≤ τ ^ 2 := by nlinarith
  have Mτ : 1000 * τ ≤ M * τ := mul_le_mul_of_nonneg_right M1 τ0.le
  have Mτ2 : (M : ℝ) * τ ^ 2 ≤ τ ^ 3 / 48 := by
    have := mul_le_mul_of_nonneg_right hMτ (sq_nonneg τ)
    nlinarith
  have M2τ : (M : ℝ) ^ 2 * τ ≤ τ ^ 3 / 2304 := by
    have a := pow_le_pow_left₀ M0 hMτ 2
    have := mul_le_mul_of_nonneg_right a τ0.le
    nlinarith
  have tau3 : 1000000 ≤ τ ^ 3 := by nlinarith
  have hbox : ((k : ℝ) + 2 * h) + (k + 2 * h) ≤ τ ^ 3 := by linarith
  have DR : (D : ℝ) + 1 ≤ (M : ℝ) * τ ^ 2 := by
    have a : c ≤ τ / 8 := by linarith
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a M0) τ0.le
    nlinarith
  have DN : D + 1 ≤ 2 * h := by
    have : (D : ℝ) + 1 ≤ 2 * h := by
      have : (0 : ℝ) ≤ M * τ ^ 2 := mul_nonneg M0 (sq_nonneg τ)
      linarith
    exact_mod_cast this
  have kN : 6 * h ≤ k := by
    have : (6 : ℝ) * h ≤ k := by linarith
    exact_mod_cast this
  -- the small terms
  have small : 4 * (1 / τ) * (4 * h + D + 1) ≤ 17 * (M * τ) := by
    have a : (4 * (h : ℝ) + D + 1) ≤ 17 / 4 * (M * τ ^ 2) := by
      have : (M : ℝ) * τ ^ 2 ≥ 1000000 := by
        have := mul_le_mul M1 (show (1000000 : ℝ) ≤ τ ^ 2 by nlinarith) (by norm_num) M0
        linarith
      have d2 : (D : ℝ) + 1 ≤ (M : ℝ) * τ ^ 2 / 8 := by
        have x : c ≤ τ / 16 - 1 := by linarith
        have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x M0) τ0.le
        have z : 1 ≤ (M : ℝ) * τ := by nlinarith
        nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ 4 * (1 / τ) by positivity)
    refine this.trans_eq ?_
    field_simp
    ring
  have big : 2000 * c * M ≤ (M : ℝ) ^ 2 * 20 := by
    have : 100 * c ≤ (M : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right this M0
    nlinarith
  have bigτ : 2000 * c * M * τ ≤ 20 * ((M : ℝ) ^ 2 * τ) := by
    have := mul_le_mul_of_nonneg_right big τ0.le
    nlinarith
  have M2big : 1000 * (M * τ) ≤ (M : ℝ) ^ 2 * τ := by
    have := mul_le_mul_of_nonneg_left M1 (mul_nonneg M0 τ0.le)
    nlinarith
  refine ⟨hbox, DN, kN, ?_, ?_⟩
  · have L : 11 * ((M : ℝ) / (8 * τ)) ^ 2 * ((k + 2 * h) + (k + 2 * h))
        ≤ 11 / 64 * ((M : ℝ) ^ 2 * τ) := by
      refine (mul_le_mul_of_nonneg_left hbox (by positivity)).trans_eq ?_
      field_simp
      ring
    have gain : 4 * ((M : ℝ) / (8 * τ)) * (2 * h - D - 1)
        ≥ (M : ℝ) ^ 2 * τ - (M : ℝ) ^ 2 * τ / 8 := by
      have e : 4 * ((M : ℝ) / (8 * τ)) * (2 * h - D - 1)
          = M / τ * h - M / τ * ((D + 1) / 2) := by
        field_simp
        ring
      have g1 : (M : ℝ) ^ 2 * τ ≤ M / τ * h := by
        have := mul_le_mul_of_nonneg_left hh1 (show 0 ≤ (M : ℝ) / τ by positivity)
        refine le_trans (le_of_eq ?_) this
        field_simp
        ring
      have g2 : M / τ * ((D + 1) / 2) ≤ (M : ℝ) ^ 2 * τ / 8 := by
        have d : ((D : ℝ) + 1) / 2 ≤ M * τ ^ 2 / 8 := by
          have x : c ≤ τ / 8 := by linarith
          have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x M0) τ0.le
          have z : 4 ≤ (M : ℝ) * τ := by nlinarith
          have w : 8 * c ≤ τ := by linarith
          have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w M0) τ0.le
          have u : 8 ≤ (M : ℝ) * τ ^ 2 := by nlinarith
          nlinarith
        have := mul_le_mul_of_nonneg_left d (show 0 ≤ (M : ℝ) / τ by positivity)
        refine this.trans_eq ?_
        field_simp
        ring
      rw [e]
      linarith
    nlinarith
  · have : 2 * (D : ℝ) ≤ 2 * (c * M * τ) := by linarith
    have c1 : (c * M * τ) * 1000 ≤ 10 * ((M : ℝ) ^ 2 * τ) := by nlinarith
    linarith

/-- **The upper tail** of the current. -/
theorem current_upper {β τ : ℝ} {M : ℕ} (hβ : 0 ≤ β) (hτ : 1000 + 8 * (2 + 7 * β) ≤ τ)
    (hM : 1000 + 100 * (2 + 7 * β) ≤ (M : ℝ)) (hMτ : (M : ℝ) ≤ τ / 48)
    (hm : |meanStep ν| ≤ β / τ) {K : ℕ} (hK : (τ ^ 3 + M ^ 2 * τ) / 4 + 1 ≤ K) :
    (jointLaw ν).real {p | (K : ℤ) ≤ current (τ ^ 3) p.1 p.2}
      ≤ 25 * Real.exp (-((M : ℝ) / 48)) := by
  have := isProbabilityMeasure_clockLaw ℤ
  have τ0 : 0 < τ := by linarith
  have τ1 : 1000 ≤ τ := by linarith
  have M1 : 1000 ≤ (M : ℝ) := by linarith
  have M0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  set k : ℕ := ⌈(τ ^ 3 + M ^ 2 * τ) / 4⌉₊ with hk
  set h : ℕ := ⌈(M : ℝ) * τ ^ 2⌉₊ with hh
  set D : ℕ := ⌈(1 + 7 * β) * M * τ⌉₊ with hD
  have kK : k ≤ K := Nat.ceil_le.2 (by linarith)
  have k1 : (τ ^ 3 + M ^ 2 * τ) / 4 ≤ k := Nat.le_ceil _
  have k2 : (k : ℝ) ≤ (τ ^ 3 + M ^ 2 * τ) / 4 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (M : ℝ) * τ ^ 2 ≤ h := Nat.le_ceil _
  have h2 : (h : ℝ) ≤ M * τ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have D1 : (1 + 7 * β) * M * τ ≤ D := Nat.le_ceil _
  have Mτ : 1 ≤ (M : ℝ) * τ := by nlinarith
  have D2 : (D : ℝ) ≤ (2 + 7 * β) * M * τ := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (1 + 7 * β) * M * τ by positivity)).le
    rw [← hD] at this
    nlinarith
  obtain ⟨hbox, DN, kN, gain, time⟩ :=
    current_scales hβ hτ hM hMτ k1 k2 h1 h2 D1 D2
  have k0 : 0 < k := by
    have : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) k1
    exact_mod_cast this
  have hm2 : |meanStep ν| ≤ 1 / 2 := by
    refine hm.trans ?_
    rw [div_le_iff₀ τ0]
    linarith
  -- the sites where the data are good
  set Bad : Set Config := {η | (∃ j ≤ 6 * h, (M : ℝ) * τ ≤ |dev ν η 0 j|)
    ∨ ∃ j ≤ 6 * h, (M : ℝ) * τ ≤ |devBack ν η 0 j|} with hBad
  have hR : (6 * h : ℝ) ≤ 12 * (M * τ ^ 2) := by
    have : 1 ≤ (M : ℝ) * τ ^ 2 := by nlinarith
    linarith
  have badP : (productLaw ν) Bad ≤ ENNReal.ofReal (4 * Real.exp (-((M : ℝ) / 48))) := by
    set θ : ℝ := 1 / (24 * τ) with hθ
    have θ0 : 0 ≤ θ := by positivity
    have θ1 : θ ≤ 1 / 2 := by
      rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have ex : -θ * ((M : ℝ) * τ) + ((6 * h : ℕ) : ℝ) * θ ^ 2 ≤ -((M : ℝ) / 48) := by
      have a := mul_le_mul_of_nonneg_right hR (sq_nonneg θ)
      have e1 : θ * ((M : ℝ) * τ) = M / 24 := by
        rw [hθ]
        field_simp
      have e2 : 12 * ((M : ℝ) * τ ^ 2) * θ ^ 2 = M / 48 := by
        rw [hθ]
        field_simp
        ring
      push_cast
      rw [neg_mul, e1]
      linarith
    have b := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ex) (by norm_num : (0 : ℝ) ≤ 2))
    have r := (walk_right ν 0 (6 * h) (y := (M : ℝ) * τ) θ0 θ1).trans b
    have l := (walk_left ν 0 (6 * h) (y := (M : ℝ) * τ) θ0 θ1).trans b
    have e : (4 : ℝ) * Real.exp (-((M : ℝ) / 48))
        = 2 * Real.exp (-((M : ℝ) / 48)) + 2 * Real.exp (-((M : ℝ) / 48)) := by ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le _ _).trans (add_le_add r l)
  have data : ∀ η ∉ Bad, ∀ w : ℤ, |w - 0| ≤ 6 * h →
      |heightAt 0 (η, 0) w - heightAt 0 (η, 0) 0| ≤ D := by
    intro η hη w hw
    rw [sub_zero] at hw
    simp only [hBad, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hη
    have drift : ∀ j : ℕ, j ≤ 6 * h → |(j : ℝ) * meanStep ν| ≤ 6 * β * M * τ + β := by
      intro j hj
      rw [abs_mul, Nat.abs_cast]
      have a : (j : ℝ) ≤ 6 * (M * τ ^ 2 + 1) := by
        have : (j : ℝ) ≤ 6 * h := by exact_mod_cast hj
        linarith
      refine (mul_le_mul a hm (abs_nonneg _) (by positivity)).trans ?_
      have e : 6 * ((M : ℝ) * τ ^ 2 + 1) * (β / τ) = 6 * β * M * τ + 6 * β / τ := by
        field_simp
        ring
      have : 6 * β / τ ≤ β := by
        rw [div_le_iff₀ τ0]
        nlinarith
      linarith
    have tot : ∀ d : ℝ, |d| < M * τ → ∀ j : ℕ, j ≤ 6 * h →
        |d + j * meanStep ν| ≤ (D : ℝ) := by
      intro d hd j hj
      refine (abs_add_le _ _).trans (le_trans (add_le_add hd.le (drift j hj)) ?_)
      have : β ≤ β * M * τ := by
        have := mul_le_mul_of_nonneg_left Mτ hβ
        nlinarith
      nlinarith
    have real : |(heightAt 0 (η, 0) w : ℝ) - heightAt 0 (η, 0) 0| ≤ D := by
      rcases le_total 0 w with s | s
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le s
        have jh : j ≤ 6 * h := by
          rw [Nat.abs_cast] at hw
          exact_mod_cast hw
        have e := heightAt_right ν 0 η 0 j
        rw [zero_add] at e
        rw [e]
        exact tot _ (hη.1 j jh) j jh
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -w by omega)
        have ew : w = 0 - (j : ℤ) := by omega
        have jh : j ≤ 6 * h := by
          rw [abs_of_nonpos s, hj] at hw
          exact_mod_cast hw
        have e := heightAt_left ν 0 η 0 j
        rw [ew, abs_sub_comm, e]
        exact tot _ (hη.2 j jh) j jh
    exact_mod_cast real
  -- the clocks, for good sites
  set E : Set (Config × Marks ℤ) := {p | (K : ℤ) ≤ current (τ ^ 3) p.1 p.2} with hE
  have Em : MeasurableSet E := measurableSet_le measurable_const (measurable_current _)
  have good : ∀ᵐ η ∂(productLaw ν), (clockLaw ℤ) (Prod.mk η ⁻¹' E)
      ≤ Bad.indicator 1 η + ENNReal.ofReal (21 * Real.exp (-((M : ℝ) / 48))) := by
    filter_upwards [ae_exists_parts ν hm2 k0] with η ex
    by_cases bad : η ∈ Bad
    · rw [Set.indicator_of_mem bad, Pi.one_apply]
      exact le_trans prob_le_one le_self_add
    rw [Set.indicator_of_notMem bad, zero_add]
    set θ : ℝ := M / (6144 * τ) with hθ
    have θ0 : 0 ≤ θ := by positivity
    have θ1 : θ ≤ 1 / 8 := by
      rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have e1 : 1 / τ ≤ (M : ℝ) / (8 * τ) := by
      rw [div_le_div_iff₀ τ0 (by positivity)]
      nlinarith
    have e2 : (M : ℝ) / (8 * τ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have key := height_upper η 0 0 (h := h) (D := D) (k := k) (T := τ)
      (e := (M : ℝ) / (8 * τ)) (s := (M : ℝ) ^ 2 / 8) (X := (M : ℝ) ^ 2 * τ / 16) (θ := θ)
      (t := τ ^ 3) (by positivity) (by linarith) (by positivity) e1 e2 θ0 θ1 (by positivity)
      hbox DN kN ex (data η bad) gain time
    have sub : Prod.mk η ⁻¹' E ⊆ {ω | heightAt 0 (η, 0) 0 + 2 * (k : ℤ)
        ≤ heightAt 0 (full jumpOne (τ ^ 3) ω η) 0} := by
      intro ω hω
      have hω' : (K : ℤ) ≤ (full jumpOne (τ ^ 3) ω η).2 := hω
      change heightAt 0 (η, 0) 0 + 2 * (k : ℤ) ≤ heightAt 0 (full jumpOne (τ ^ 3) ω η) 0
      rw [heightAt_zero, heightAt_zero]
      have : (k : ℤ) ≤ K := by exact_mod_cast kK
      change 0 + 2 * (0 : ℤ) + 2 * (k : ℤ) ≤ 0 + 2 * (full jumpOne (τ ^ 3) ω η).2
      omega
    have bound : Real.exp (-((M : ℝ) ^ 2 / 8)) + 2 * Real.exp (22 - (M : ℝ) ^ 2 / 8)
        + 18 * Real.exp (-(θ * ((M : ℝ) ^ 2 * τ / 16)) / 2 + 16 * (3 * h : ℕ) * θ ^ 2)
        ≤ 21 * Real.exp (-((M : ℝ) / 48)) := by
      have sq : 1000 * (M : ℝ) ≤ M ^ 2 := by nlinarith
      have a : Real.exp (-((M : ℝ) ^ 2 / 8)) ≤ Real.exp (-((M : ℝ) / 48)) :=
        Real.exp_le_exp.2 (by linarith)
      have b : Real.exp (22 - (M : ℝ) ^ 2 / 8) ≤ Real.exp (-((M : ℝ) / 48)) :=
        Real.exp_le_exp.2 (by linarith)
      have c : Real.exp (-(θ * ((M : ℝ) ^ 2 * τ / 16)) / 2 + 16 * (3 * h : ℕ) * θ ^ 2)
          ≤ Real.exp (-((M : ℝ) / 48)) := by
        refine Real.exp_le_exp.2 ?_
        have x : θ * ((M : ℝ) ^ 2 * τ / 16) = M ^ 3 / 98304 := by
          rw [hθ]
          field_simp
          ring
        have hh' : (h : ℝ) ≤ 2 * (M * τ ^ 2) := by
          have : 1 ≤ (M : ℝ) * τ ^ 2 := by nlinarith
          linarith
        have y : 16 * ((3 * h : ℕ) : ℝ) * θ ^ 2 ≤ M ^ 3 / 393216 := by
          have := mul_le_mul_of_nonneg_right hh' (show 0 ≤ 48 * θ ^ 2 by positivity)
          push_cast
          refine le_trans (le_of_eq (by ring)) (this.trans_eq ?_)
          rw [hθ]
          field_simp
          ring
        have z : 1000000 * (M : ℝ) ≤ M ^ 3 := by
          have := mul_le_mul_of_nonneg_right (show (1000000 : ℝ) ≤ M ^ 2 by nlinarith) M0
          nlinarith
        rw [x] at *
        linarith
      linarith
    have := (measureReal_mono (μ := clockLaw ℤ) sub).trans (key.trans bound)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 this
  have total : (jointLaw ν) E ≤ ENNReal.ofReal (25 * Real.exp (-((M : ℝ) / 48))) := by
    unfold jointLaw
    rw [Measure.prod_apply Em]
    refine (lintegral_mono_ae good).trans ?_
    have Bm : MeasurableSet (toMeasurable (productLaw ν) Bad) := measurableSet_toMeasurable _ _
    have le : (∫⁻ η, Bad.indicator 1 η + ENNReal.ofReal (21 * Real.exp (-((M : ℝ) / 48)))
          ∂(productLaw ν))
        ≤ (productLaw ν) Bad + ENNReal.ofReal (21 * Real.exp (-((M : ℝ) / 48))) := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      refine add_le_add ?_ le_rfl
      refine (lintegral_mono fun η => ?_).trans
        ((lintegral_indicator_one Bm).trans (measure_toMeasurable _)).le
      exact Set.indicator_le_indicator_of_subset (subset_toMeasurable _ _)
        (fun _ => zero_le) η
    refine le.trans ((add_le_add badP le_rfl).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) total

/-- The flux is not negative. -/
theorem ae_current_nonneg {t : ℝ} (ht : 0 ≤ t) (η : Config) :
    ∀ᵐ ω ∂(clockLaw ℤ), 0 ≤ current t η ω := by
  filter_upwards [ae_box_run ht, ae_state_heights jumpOne_nonempty η ht] with ω hr hs
  obtain ⟨N, e⟩ := (hs 0 0).exists
  obtain ⟨l, hl⟩ := hr N
  rw [hl] at e
  have up : ∀ (l : List ℤ) (f : ℤ → ℤ) (y : ℤ), f y ≤ run l f y := by
    intro l
    induction l with
    | nil => exact fun f y => le_rfl
    | cons x l ih =>
      intro f y
      rw [run_cons]
      refine le_trans ?_ (ih _ y)
      by_cases c : y = x + 1
      · rw [c, up_at]
        exact le_max_left _ _
      · rw [up_of_ne c]
  have := up l (heightAt 0 (η, 0)) 0
  rw [e, heightAt_zero, heightAt_zero] at this
  unfold current
  change 0 + 2 * (0 : ℤ) ≤ _ at this
  omega

/-- The current up to the cut. -/
noncomputable def cutCurrent (K : ℕ) (t : ℝ) (p : Config × Marks ℤ) : ℝ :=
  cutFlux K (state (exclusion jumpOne) p.2 t p.1)

theorem cutCurrent_eq (K : ℕ) (t : ℝ) (p : Config × Marks ℤ) :
    cutCurrent K t p = max 0 (min (current t p.1 p.2 : ℝ) K) := rfl

/-- **The stationary current fluctuates by at most a multiple of `t ^ (1/3)`.** -/
theorem current_tight {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ τ : ℝ in atTop, ∀ (ν : Measure Bool) [IsProbabilityMeasure ν],
      |meanStep ν| ≤ β / τ →
        (jointLaw ν).real
            {p | C * τ ≤ |(current (τ ^ 3) p.1 p.2 : ℝ)
              - density ν * (1 - density ν) * τ ^ 3|} ≤ ε := by
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * Real.exp (-(1 / 48) * n) with hg
  have gs : Summable g := Real.summable_pow_mul_exp_neg_nat_mul 2 (by norm_num)
  have g0 : ∀ n, 0 ≤ g n := fun n => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  set S : ℝ := ∑' n, g n with hS
  have S0 : 0 ≤ S := tsum_nonneg g0
  set M0 : ℕ := ⌈1000 + 100 * (2 + 7 * β) + β⌉₊ with hM0
  set B : ℝ := (M0 : ℝ) ^ 2 + 100 * S + 1 with hB
  have B0 : 0 ≤ B := by positivity
  set C : ℝ := (2 * B + 1) / ε with hC
  have C0 : 0 < C := div_pos (by linarith) hε
  refine ⟨C, ?_⟩
  have tail : ∀ᶠ τ : ℝ in atTop, τ ^ 4 * Real.exp (-(τ / 2304)) ≤ 1 / 200 := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 2304 by norm_num))
    have h2 := h1.const_mul ((2304 : ℝ) ^ 4)
    rw [mul_zero] at h2
    filter_upwards [h2.eventually_le_const (show (0 : ℝ) < 1 / 200 by norm_num)] with τ h
    refine le_trans (le_of_eq ?_) h
    simp only [Function.comp, id_eq]
    field_simp
  filter_upwards [tail, eventually_ge_atTop (48 * ((M0 : ℝ) + 2)),
    eventually_ge_atTop (1000 + 8 * (2 + 7 * β)), eventually_ge_atTop C] with τ htail hτM hτ hτC
  intro ν _ hm
  have := isProbabilityMeasure_clockLaw ℤ
  have τ0 : 0 < τ := by linarith
  have τ1 : 1000 ≤ τ := by linarith
  have M0r : 1000 + 100 * (2 + 7 * β) + β ≤ M0 := Nat.le_ceil _
  set K : ℕ := ⌈τ ^ 5⌉₊ with hK
  have K1 : τ ^ 5 ≤ K := Nat.le_ceil _
  have tau5 : 1 ≤ τ ^ 5 := one_le_pow₀ (by linarith)
  have K2 : (K : ℝ) ≤ 2 * τ ^ 5 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ τ ^ 5 by positivity)).le
    rw [← hK] at this
    linarith
  have K0 : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) K1
    exact_mod_cast this
  set t : ℝ := τ ^ 3 with ht
  have t0 : 0 ≤ t := by positivity
  set ρ : ℝ := density ν with hρ
  set μ : ℝ := ρ * (1 - ρ) * t with hμ
  have μhigh : μ ≤ t / 4 := by
    have : ρ * (1 - ρ) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 - 2 * ρ)]
    have := mul_le_mul_of_nonneg_right this t0
    linarith
  have μlow : t / 4 - β ^ 2 * τ / 4 ≤ μ := by
    have m2 : meanStep ν ^ 2 ≤ (β / τ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    have e : μ = t / 4 - meanStep ν ^ 2 * t / 4 := by
      rw [hμ, hρ]
      unfold meanStep
      ring
    have x : meanStep ν ^ 2 * t ≤ β ^ 2 * τ := by
      refine (mul_le_mul_of_nonneg_right m2 t0).trans_eq ?_
      rw [ht]
      field_simp
    linarith
  set Y : Config × Marks ℤ → ℝ := cutCurrent K t with hY
  have Ym : Measurable Y :=
    (measurable_cutFlux K).comp (measurable_full (p := jumpOne) t)
  have Yb : ∀ p, 0 ≤ Y p ∧ Y p ≤ K + 1 := fun p => cutFlux_mem _ _
  have Yi : Integrable Y (jointLaw ν) :=
    Integrable.of_bound Ym.aestronglyMeasurable (K + 1) (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (Yb p).1]; exact (Yb p).2)
  have nn : ∀ᵐ p ∂(jointLaw ν), 0 ≤ current t p.1 p.2 := by
    have m : MeasurableSet {p : Config × Marks ℤ | 0 ≤ current t p.1 p.2} :=
      measurableSet_le measurable_const (measurable_current t)
    unfold jointLaw
    exact (Measure.ae_prod_iff_ae_ae m).2 (ae_of_all _ fun η => ae_current_nonneg t0 η)
  have EY : ∫ p, Y p ∂(jointLaw ν)
      = ∫ η, ∫ ω, cutFlux K (state (exclusion jumpOne) ω t η) ∂(clockLaw ℤ) ∂(productLaw ν) := by
    unfold jointLaw at Yi ⊢
    exact integral_prod Y Yi
  have EYlow : μ - τ ≤ ∫ p, Y p ∂(jointLaw ν) := by
    have a := le_integral_flux ν K K0 t0
    rw [← hρ, ← hμ] at a
    have b : t ^ 2 / K ≤ τ := by
      rw [div_le_iff₀ (by exact_mod_cast K0)]
      have x := mul_le_mul_of_nonneg_left K1 τ0.le
      have y : τ ^ 6 = τ * τ ^ 5 := by ring
      have z : t ^ 2 = τ ^ 6 := by rw [ht]; ring
      linarith
    rw [EY]
    linarith
  -- the positive part
  set Mx : ℕ := ⌊τ / 48⌋₊ with hMx
  have Mx1 : (Mx : ℝ) ≤ τ / 48 := Nat.floor_le (by positivity)
  have Mx2 : τ / 48 < Mx + 1 := Nat.lt_floor_add_one _
  have M0x : M0 ≤ Mx := by
    have : (M0 : ℝ) < Mx := by linarith
    exact_mod_cast this.le
  set A : ℕ → Set (Config × Marks ℤ) := fun M => {p | (M : ℝ) ^ 2 * τ ≤ Y p - μ} with hA
  have Am : ∀ M, MeasurableSet (A M) := fun M =>
    measurableSet_le measurable_const (Ym.sub measurable_const)
  have AP : ∀ M, M0 ≤ M → M ≤ Mx → (jointLaw ν).real (A M) ≤ 25 * Real.exp (-((M : ℝ) / 48)) := by
    intro M h1 h2
    have m1 : (M0 : ℝ) ≤ M := by exact_mod_cast h1
    have m2 : (M : ℝ) ≤ τ / 48 := le_trans (by exact_mod_cast h2) Mx1
    set k : ℕ := ⌈(τ ^ 3 + (M : ℝ) ^ 2 * τ) / 4 + 1⌉₊ with hk
    have up := current_upper ν (β := β) (τ := τ) (M := M) (K := k) hβ hτ (by linarith) m2 hm
      (Nat.le_ceil _)
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) up
    filter_upwards [nn] with p hp h
    have h' : (M : ℝ) ^ 2 * τ ≤ Y p - μ := h
    have le : Y p ≤ (current t p.1 p.2 : ℝ) := by
      rw [hY, cutCurrent_eq]
      exact max_le (by exact_mod_cast hp) (min_le_left _ _)
    have m3 : β ≤ (M : ℝ) := by linarith
    have m4 : 1000 ≤ (M : ℝ) := by linarith
    have x : β ^ 2 * τ ≤ (M : ℝ) ^ 2 * τ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ m3 2) τ0.le
    have y : 1000000 ≤ (M : ℝ) ^ 2 * τ := by
      have := mul_le_mul (show (1000000 : ℝ) ≤ M ^ 2 by nlinarith) (show 1 ≤ τ by linarith)
        zero_le_one (sq_nonneg _)
      linarith
    have J : (τ ^ 3 + (M : ℝ) ^ 2 * τ) / 4 + 1 ≤ (current t p.1 p.2 : ℝ) := by
      rw [← ht]
      linarith
    have c : (k : ℤ) ≤ current t p.1 p.2 := by
      have : k ≤ (current t p.1 p.2).toNat := by
        refine Nat.ceil_le.2 ?_
        have e : (((current t p.1 p.2).toNat : ℕ) : ℝ) = (current t p.1 p.2 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hp
        rw [e]
        exact J
      omega
    exact c
  set G : Config × Marks ℤ → ℝ := fun p => (M0 : ℝ) ^ 2 * τ
      + (∑ M ∈ Finset.Icc M0 Mx, (A M).indicator (fun _ => ((M : ℝ) + 1) ^ 2 * τ) p)
      + (A Mx).indicator (fun _ => (K : ℝ) + 1) p with hG
  have ind : ∀ M (c : ℝ), Integrable ((A M).indicator fun _ => c) (jointLaw ν) := fun M c =>
    (integrable_const c).indicator (Am M)
  have Gi : Integrable G (jointLaw ν) :=
    ((integrable_const _).add (integrable_finsetSum _ fun M _ => ind M _)).add (ind Mx _)
  have pos : ∀ p, max (Y p - μ) 0 ≤ G p := by
    intro p
    have s0 : ∀ M ∈ Finset.Icc M0 Mx,
        0 ≤ (A M).indicator (fun _ => ((M : ℝ) + 1) ^ 2 * τ) p := fun M _ =>
      Set.indicator_nonneg (fun _ _ => by positivity) p
    have s1 : 0 ≤ (A Mx).indicator (fun _ => (K : ℝ) + 1) p :=
      Set.indicator_nonneg (fun _ _ => by positivity) p
    have s2 := Finset.sum_nonneg s0
    have s3 : 0 ≤ (M0 : ℝ) ^ 2 * τ := by positivity
    refine max_le ?_ (by simp only [hG]; linarith)
    simp only [hG]
    by_cases c : p ∈ A Mx
    · rw [Set.indicator_of_mem c (fun _ => (K : ℝ) + 1)]
      have := (Yb p).2
      have : 0 ≤ μ := by
        have h0 := density_nonneg ν
        have h1 := density_le_one ν
        rw [← hρ] at h0 h1
        exact mul_nonneg (mul_nonneg h0 (by linarith)) t0
      linarith
    by_cases d : Y p - μ < (M0 : ℝ) ^ 2 * τ
    · linarith
    rw [not_lt] at d
    have ex : ∃ M ∈ Finset.Icc M0 Mx, p ∈ A M ∧ Y p - μ < ((M : ℝ) + 1) ^ 2 * τ := by
      set F := (Finset.Icc M0 Mx).filter fun M : ℕ => (M : ℝ) ^ 2 * τ ≤ Y p - μ with hF
      have ne : F.Nonempty := ⟨M0, Finset.mem_filter.2 ⟨Finset.left_mem_Icc.2 M0x, d⟩⟩
      obtain ⟨hmem, hle⟩ := Finset.mem_filter.1 (F.max'_mem ne)
      refine ⟨F.max' ne, hmem, hle, ?_⟩
      have lt : F.max' ne < Mx := by
        rcases eq_or_lt_of_le (Finset.mem_Icc.1 hmem).2 with h | h
        · exact absurd (show p ∈ A Mx from h ▸ hle) c
        · exact h
      by_contra h
      rw [not_lt] at h
      have : F.max' ne + 1 ∈ F := Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hmem).1.trans (Nat.le_succ _), lt⟩,
          by push_cast; exact h⟩
      have := F.le_max' _ this
      omega
    obtain ⟨M, hM, hp, hlt⟩ := ex
    have one := Finset.single_le_sum s0 hM
    rw [Set.indicator_of_mem hp (fun _ => ((M : ℝ) + 1) ^ 2 * τ)] at one
    linarith
  have IG : ∫ p, G p ∂(jointLaw ν) ≤ B * τ := by
    have e : ∫ p, G p ∂(jointLaw ν) = (M0 : ℝ) ^ 2 * τ
        + (∑ M ∈ Finset.Icc M0 Mx, (jointLaw ν).real (A M) * (((M : ℝ) + 1) ^ 2 * τ))
        + (jointLaw ν).real (A Mx) * ((K : ℝ) + 1) := by
      have i1 : Integrable (fun p => ∑ M ∈ Finset.Icc M0 Mx,
          (A M).indicator (fun _ => ((M : ℝ) + 1) ^ 2 * τ) p) (jointLaw ν) :=
        integrable_finsetSum _ fun M _ => ind M _
      have i2 : Integrable (fun p => (M0 : ℝ) ^ 2 * τ + ∑ M ∈ Finset.Icc M0 Mx,
          (A M).indicator (fun _ => ((M : ℝ) + 1) ^ 2 * τ) p) (jointLaw ν) :=
        (integrable_const _).add i1
      simp only [hG]
      rw [integral_add i2 (ind Mx _), integral_add (integrable_const _) i1,
        integral_finsetSum _ fun M _ => ind M _, integral_const, probReal_univ, one_smul,
        integral_indicator_const _ (Am Mx), smul_eq_mul]
      congr 2
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [integral_indicator_const _ (Am M), smul_eq_mul]
    have sum : (∑ M ∈ Finset.Icc M0 Mx, (jointLaw ν).real (A M) * (((M : ℝ) + 1) ^ 2 * τ))
        ≤ 100 * S * τ := by
      have one : ∀ M ∈ Finset.Icc M0 Mx,
          (jointLaw ν).real (A M) * (((M : ℝ) + 1) ^ 2 * τ) ≤ 100 * τ * g M := by
        intro M hM
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hM
        have m1 : (1 : ℝ) ≤ M := by
          have : (M0 : ℝ) ≤ M := by exact_mod_cast h1
          linarith
        have sq : ((M : ℝ) + 1) ^ 2 ≤ 4 * M ^ 2 := by nlinarith
        refine (mul_le_mul (AP M h1 h2) (mul_le_mul_of_nonneg_right sq τ0.le) (by positivity)
          (by positivity)).trans_eq ?_
        simp only [hg]
        rw [show -(1 / 48) * (M : ℝ) = -((M : ℝ) / 48) by ring]
        ring
      refine (Finset.sum_le_sum one).trans ?_
      rw [← Finset.mul_sum]
      have := gs.sum_le_tsum (Finset.Icc M0 Mx) fun n _ => g0 n
      rw [← hS] at this
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
      ring
    have last : (jointLaw ν).real (A Mx) * ((K : ℝ) + 1) ≤ τ := by
      have p := AP Mx M0x le_rfl
      have ex : Real.exp (-((Mx : ℝ) / 48)) ≤ 2 * Real.exp (-(τ / 2304)) := by
        have a : -((Mx : ℝ) / 48) ≤ 1 / 48 + -(τ / 2304) := by linarith
        refine (Real.exp_le_exp.2 a).trans ?_
        rw [Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have := Real.abs_exp_sub_one_le (x := 1 / 48) (by norm_num)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 48)] at this
        have := (abs_le.1 this).2
        linarith
      have k1 : (K : ℝ) + 1 ≤ 3 * τ ^ 5 := by linarith
      have := mul_le_mul (p.trans (mul_le_mul_of_nonneg_left ex (by norm_num))) k1 (by positivity)
        (by positivity)
      refine this.trans ?_
      have e' : 25 * (2 * Real.exp (-(τ / 2304))) * (3 * τ ^ 5)
          = 150 * τ * (τ ^ 4 * Real.exp (-(τ / 2304))) := by ring
      rw [e']
      have := mul_le_mul_of_nonneg_left htail (show 0 ≤ 150 * τ by positivity)
      linarith
    rw [e]
    have : B * τ = (M0 : ℝ) ^ 2 * τ + 100 * S * τ + τ := by
      rw [hB]
      ring
    linarith
  have Pi' : Integrable (fun p => max (Y p - μ) 0) (jointLaw ν) :=
    (Yi.sub (integrable_const _)).pos_part
  have absY : ∫ p, |Y p - μ| ∂(jointLaw ν) ≤ (2 * B + 1) * τ := by
    have e : (fun p => |Y p - μ|) = fun p => 2 * max (Y p - μ) 0 - (Y p - μ) := by
      funext p
      rcases le_total (Y p - μ) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h]
        ring
      · rw [abs_of_nonneg h, max_eq_left h]
        ring
    have i1 : Integrable (fun p => Y p - μ) (jointLaw ν) := Yi.sub (integrable_const _)
    rw [e, integral_sub (Pi'.const_mul 2) i1, integral_const_mul,
      integral_sub Yi (integrable_const _), integral_const, probReal_univ, one_smul]
    have := (integral_mono Pi' Gi pos).trans IG
    linarith
  have markov := mul_meas_ge_le_integral_of_nonneg (μ := jointLaw ν)
    (f := fun p => |Y p - μ|) (ae_of_all _ fun p => abs_nonneg _)
    (Yi.sub (integrable_const _)).abs (C * τ)
  have le : (jointLaw ν).real {p | C * τ ≤ |(current t p.1 p.2 : ℝ) - μ|}
      ≤ (jointLaw ν).real {p | C * τ ≤ |Y p - μ|} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [nn] with p hp h
    have h' : C * τ ≤ |(current t p.1 p.2 : ℝ) - μ| := h
    change C * τ ≤ |Y p - μ|
    have j0 : (0 : ℝ) ≤ (current t p.1 p.2 : ℝ) := by exact_mod_cast hp
    rcases le_total (current t p.1 p.2 : ℝ) K with c | c
    · have : Y p = (current t p.1 p.2 : ℝ) := by
        rw [hY, cutCurrent_eq, min_eq_left c, max_eq_right j0]
      rw [this]
      exact h'
    · have : Y p = K := by
        rw [hY, cutCurrent_eq, min_eq_right c, max_eq_right (Nat.cast_nonneg K)]
      rw [this]
      refine le_trans ?_ (le_abs_self _)
      have a : C * τ ≤ τ ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hτC τ0.le
      have b : τ ^ 2 + τ ^ 3 ≤ τ ^ 5 := by
        have e1 : τ ^ 5 = τ ^ 3 * τ ^ 2 := by ring
        have e2 : 2 ≤ τ ^ 2 := by nlinarith
        have e3 : τ ^ 2 ≤ τ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ τ ^ 3 by positivity)
        linarith
      have : t / 4 ≤ τ ^ 3 := by
        rw [ht]
        have : 0 ≤ τ ^ 3 := by positivity
        linarith
      linarith
  refine le.trans ?_
  have Cτ : 0 < C * τ := mul_pos C0 τ0
  have last : (2 * B + 1) * τ = C * τ * ε := by
    rw [hC]
    field_simp
  have := markov.trans (absY.trans_eq last)
  exact le_of_mul_le_mul_left this Cτ

end FiniteRangeExclusion.Tasep
