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

set_option maxHeartbeats 1600000 in
/-- The numbers used in the upper tail of the current. -/
theorem current_scales {τ M K h k₁ k₂ w : ℝ} (hτ : 400000 ≤ τ) (hM : 8000 ≤ M)
    (hMτ : M ≤ τ / 48) (hK : K = τ ^ 3 + M ^ 2 * τ / 64) (hw1 : 31 / 64 ≤ w) (hw2 : w ≤ 33 / 64)
    (a1 : w ^ 2 * K ≤ k₁) (a2 : k₁ ≤ w ^ 2 * K + 1) (b1 : (1 - w) ^ 2 * K ≤ k₂)
    (b2 : k₂ ≤ (1 - w) ^ 2 * K + 1) (h1 : M * τ ^ 2 ≤ h) (h2 : h ≤ M * τ ^ 2 + 1) :
    (k₁ + 2 * h) + (k₂ + 2 * h) ≤ τ ^ 3 ∧ 3 * (M * τ) ≤ h ∧ h ≤ k₁ ∧ 6 * h ≤ k₂ ∧
      M / (64 * τ) * |k₁ / w ^ 2 - k₂ / (1 - w) ^ 2|
          + 64 * (M / (64 * τ)) ^ 2 * ((k₁ + 2 * h) + (k₂ + 2 * h)) + 2 * (M ^ 2 / 512 * τ)
          + 30 * (1 / τ) * h + 2 * (M ^ 2 * τ / 512) ≤ 2 * (M / (64 * τ)) * h ∧
      τ ^ 3 < k₁ / w + k₂ / (1 - w) - 3 * (M * τ) - 3 - M ^ 2 / 512 * τ - 40 * (1 / τ) * h
        - 2 * (M ^ 2 * τ / 512) := by
  have τ0 : 0 < τ := by linarith
  have M0 : 0 ≤ M := by linarith
  have w0 : 0 < w := by linarith
  have v0 : 0 < 1 - w := by linarith
  have Mτ : 8000 * τ ≤ M * τ := mul_le_mul_of_nonneg_right hM τ0.le
  have M2τ : 8000 * (M * τ) ≤ M ^ 2 * τ := by
    have := mul_le_mul_of_nonneg_right hM (mul_nonneg M0 τ0.le)
    nlinarith
  have Mτ2 : M * τ ^ 2 ≤ τ ^ 3 / 48 := by
    have := mul_le_mul_of_nonneg_right hMτ (sq_nonneg τ)
    nlinarith
  have M2τ3 : M ^ 2 * τ ≤ τ ^ 3 / 2304 := by
    have a := pow_le_pow_left₀ M0 hMτ 2
    have := mul_le_mul_of_nonneg_right a τ0.le
    nlinarith
  have M2τ0 : 0 ≤ M ^ 2 * τ := by positivity
  have tau3 : 1000000000 ≤ τ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hτ 3
    norm_num at this
    linarith
  have Mτ2big : 1000000 ≤ M * τ ^ 2 := by
    have a : (1000000 : ℝ) ≤ τ ^ 2 := by nlinarith
    have := mul_le_mul (show (1 : ℝ) ≤ M by linarith) a (by norm_num) M0
    linarith
  have K1 : τ ^ 3 ≤ K := by rw [hK]; linarith
  have K2 : K ≤ 1001 / 1000 * τ ^ 3 := by rw [hK]; linarith
  have K0 : 0 ≤ K := by linarith
  have sq1 : 1 / 5 ≤ w ^ 2 := by nlinarith
  have sq2 : 1 / 5 ≤ (1 - w) ^ 2 := by nlinarith
  have sq : w ^ 2 + (1 - w) ^ 2 ≤ 51 / 100 := by nlinarith
  have c1 := mul_le_mul sq1 K1 (by positivity) (sq_nonneg w)
  have c2 := mul_le_mul sq2 K1 (by positivity) (sq_nonneg (1 - w))
  have c3 := mul_le_mul_of_nonneg_right sq K0
  have hbox : (k₁ + 2 * h) + (k₂ + 2 * h) ≤ τ ^ 3 := by linarith
  have hE : 3 * (M * τ) ≤ h := by
    have : 3 * (M * τ) ≤ M * τ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ τ by linarith) (mul_nonneg M0 τ0.le)
      nlinarith
    linarith
  have hhτ : 30 * (1 / τ) * h ≤ 31 * (M * τ) := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 30 * (1 / τ) by positivity)
    refine this.trans ?_
    have e : 30 * (1 / τ) * (M * τ ^ 2 + 1) = 30 * (M * τ) + 30 / τ := by
      field_simp
    have : 30 / τ ≤ 1 := by
      rw [div_le_one τ0]
      linarith
    linarith
  refine ⟨hbox, hE, by linarith, by linarith, ?_, ?_⟩
  · have Δ : |k₁ / w ^ 2 - k₂ / (1 - w) ^ 2| ≤ 10 := by
      have x : ∀ v k : ℝ, 1 / 5 ≤ v ^ 2 → v ^ 2 * K ≤ k → k ≤ v ^ 2 * K + 1 →
          K ≤ k / v ^ 2 ∧ k / v ^ 2 ≤ K + 5 := by
        intro v k hv l u
        have p : 0 < v ^ 2 := by linarith
        constructor
        · rw [le_div_iff₀ p]
          linarith
        · rw [div_le_iff₀ p]
          linarith
      obtain ⟨p1, p2⟩ := x w k₁ sq1 a1 a2
      obtain ⟨q1, q2⟩ := x (1 - w) k₂ sq2 b1 b2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have L1 : M / (64 * τ) * |k₁ / w ^ 2 - k₂ / (1 - w) ^ 2| ≤ M := by
      refine (mul_le_mul_of_nonneg_left Δ (by positivity)).trans ?_
      have e : M / (64 * τ) * 10 = M * (10 / (64 * τ)) := by ring
      have : 10 / (64 * τ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have := mul_le_mul_of_nonneg_left this M0
      linarith
    have L2 : 64 * (M / (64 * τ)) ^ 2 * ((k₁ + 2 * h) + (k₂ + 2 * h)) ≤ M ^ 2 * τ / 64 := by
      refine (mul_le_mul_of_nonneg_left hbox (by positivity)).trans_eq ?_
      field_simp
      ring
    have R : M ^ 2 * τ / 32 ≤ 2 * (M / (64 * τ)) * h := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (M / (64 * τ)) by positivity)
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    have : M ≤ M * τ := le_mul_of_one_le_right M0 (by linarith)
    linarith
  · have a : w * K ≤ k₁ / w := by
      rw [le_div_iff₀ w0]
      linarith
    have b : (1 - w) * K ≤ k₂ / (1 - w) := by
      rw [le_div_iff₀ v0]
      linarith
    have : w * K + (1 - w) * K = K := by ring
    have h40 : 40 * (1 / τ) * h ≤ 42 * (M * τ) := by linarith
    have Mτbig : 1000 ≤ M * τ := by linarith
    linarith

/-- The range of the walk in the upper tail. -/
noncomputable def walkRange (β τ : ℝ) : ℕ := ⌈2 * β * τ ^ 2⌉₊ + 2

set_option maxHeartbeats 6000000 in
/-- **The upper tail** of the current, corrected by the initial walk. The constants do not depend
on the density. -/
theorem current_upper {β τ : ℝ} {M : ℕ} (hβ : 0 ≤ β) (hτ : 400000 + 32 * β ≤ τ)
    (hM : 8000 ≤ (M : ℝ)) (hMτ : (M : ℝ) ≤ τ / 48) (hm : |meanStep ν| ≤ β / τ) :
    (jointLaw ν).real {p | density ν * (1 - density ν) * (τ ^ 3 + (M : ℝ) ^ 2 * τ / 64)
        + walkSup ν (walkRange β τ) p.1 / 2 + 2 ≤ (current (τ ^ 3) p.1 p.2 : ℝ)}
      ≤ 25 * Real.exp (-((M : ℝ) / 48)) := by
  have := isProbabilityMeasure_clockLaw ℤ
  have τ0 : 0 < τ := by linarith
  have τ1 : 400000 ≤ τ := by linarith
  have M0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  set ρ : ℝ := density ν with hρ
  set w : ℝ := 1 - ρ with hw
  have mw : meanStep ν = 2 * w - 1 := by
    unfold meanStep
    rw [← hρ, hw]
    ring
  have small : |meanStep ν| ≤ 1 / 32 := by
    refine hm.trans ?_
    rw [div_le_iff₀ τ0]
    linarith
  have hw1 : 31 / 64 ≤ w := by
    have := (abs_le.1 small).1
    linarith
  have hw2 : w ≤ 33 / 64 := by
    have := (abs_le.1 small).2
    linarith
  set K : ℝ := τ ^ 3 + (M : ℝ) ^ 2 * τ / 64 with hK
  have K0 : 0 ≤ K := by positivity
  set k₁ : ℕ := ⌈w ^ 2 * K⌉₊ with hk1
  set k₂ : ℕ := ⌈(1 - w) ^ 2 * K⌉₊ with hk2
  set h : ℕ := ⌈(M : ℝ) * τ ^ 2⌉₊ with hh
  have a1 : w ^ 2 * K ≤ k₁ := Nat.le_ceil _
  have a2 : (k₁ : ℝ) ≤ w ^ 2 * K + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg _) K0)).le
  have b1 : (1 - w) ^ 2 * K ≤ k₂ := Nat.le_ceil _
  have b2 : (k₂ : ℝ) ≤ (1 - w) ^ 2 * K + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg _) K0)).le
  have h1 : (M : ℝ) * τ ^ 2 ≤ h := Nat.le_ceil _
  have h2 : (h : ℝ) ≤ M * τ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨hbox, hE, hk1h, hk2h, gain, time⟩ :=
    current_scales (M := (M : ℝ)) (K := K) (h := (h : ℝ)) (k₁ := (k₁ : ℝ)) (k₂ := (k₂ : ℝ))
      τ1 hM hMτ hK hw1 hw2 a1 a2 b1 b2 h1 h2
  have hk1n : h ≤ k₁ := by exact_mod_cast hk1h
  have hk2n : 6 * h ≤ k₂ := by exact_mod_cast hk2h
  have h16 : 16 ≤ h := by
    have : (16 : ℝ) ≤ h := by
      refine le_trans ?_ h1
      have a : (16 : ℝ) ≤ τ ^ 2 := by nlinarith
      have := mul_le_mul (show (1 : ℝ) ≤ M by linarith) a (by norm_num) M0
      linarith
    exact_mod_cast this
  have k0 : 0 < k₂ := by omega
  set d : ℤ := (k₁ : ℤ) - k₂ with hd
  set c : ℤ := -d with hc
  set R : ℕ := walkRange β τ with hR
  have dR : d.natAbs ≤ R := by
    have Kup : K ≤ 2 * τ ^ 3 := by
      have a := pow_le_pow_left₀ M0 hMτ 2
      have := mul_le_mul_of_nonneg_right a τ0.le
      have : 0 ≤ τ ^ 3 := by positivity
      rw [hK]
      nlinarith
    have e : w ^ 2 * K - (1 - w) ^ 2 * K = meanStep ν * K := by
      rw [mw]
      ring
    have mK : |meanStep ν * K| ≤ 2 * β * τ ^ 2 := by
      rw [abs_mul, abs_of_nonneg K0]
      refine (mul_le_mul hm Kup K0 (by positivity)).trans_eq ?_
      field_simp
    have dr : |(d : ℝ)| ≤ 2 * β * τ ^ 2 + 1 := by
      have x := abs_le.1 mK
      have ed : (d : ℝ) = k₁ - k₂ := by
        rw [hd]
        push_cast
        ring
      rw [ed]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have : (d.natAbs : ℝ) ≤ (R : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, hR]
      unfold walkRange
      push_cast
      have := Nat.le_ceil (2 * β * τ ^ 2)
      linarith
    exact_mod_cast this
  -- the sites where the data are good
  set Bad : Set Config := {η | (∃ j ≤ 6 * h, (M : ℝ) * τ ≤ |dev ν η c j|)
    ∨ ∃ j ≤ 6 * h, (M : ℝ) * τ ≤ |devBack ν η c j|} with hBad
  have hR6 : (6 * h : ℝ) ≤ 12 * (M * τ ^ 2) := by
    have : 1 ≤ (M : ℝ) * τ ^ 2 := by
      have a : (1 : ℝ) ≤ τ ^ 2 := by nlinarith
      have := mul_le_mul (show (1 : ℝ) ≤ M by linarith) a zero_le_one M0
      linarith
    linarith
  have badP : (productLaw ν) Bad ≤ ENNReal.ofReal (4 * Real.exp (-((M : ℝ) / 48))) := by
    set θ : ℝ := 1 / (24 * τ) with hθ
    have θ0 : 0 ≤ θ := by positivity
    have θ1 : θ ≤ 1 / 2 := by
      rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have ex : -θ * ((M : ℝ) * τ) + ((6 * h : ℕ) : ℝ) * θ ^ 2 ≤ -((M : ℝ) / 48) := by
      have a := mul_le_mul_of_nonneg_right hR6 (sq_nonneg θ)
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
    have r := (walk_right ν c (6 * h) (y := (M : ℝ) * τ) θ0 θ1).trans b
    have l := (walk_left ν c (6 * h) (y := (M : ℝ) * τ) θ0 θ1).trans b
    have e : (4 : ℝ) * Real.exp (-((M : ℝ) / 48))
        = 2 * Real.exp (-((M : ℝ) / 48)) + 2 * Real.exp (-((M : ℝ) / 48)) := by ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le _ _).trans (add_le_add r l)
  have data : ∀ η ∉ Bad, ∀ u : ℤ, |u - c| ≤ 6 * h →
      |(heightAt 0 (η, 0) u : ℝ) - heightAt 0 (η, 0) c - (2 * w - 1) * (u - c)|
        ≤ (M : ℝ) * τ := by
    intro η hη u hu
    simp only [hBad, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hη
    rw [← mw]
    rcases le_total c u with s | s
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u - c by omega)
      have eu : u = c + (j : ℤ) := by omega
      have jh : j ≤ 6 * h := by
        rw [hj, Nat.abs_cast] at hu
        exact_mod_cast hu
      have e := heightAt_right ν 0 η c j
      rw [← eu] at e
      have cj : (u : ℝ) - c = j := by
        rw [eu]
        push_cast
        ring
      rw [e, cj, mul_comm (meanStep ν), add_sub_cancel_right]
      exact (hη.1 j jh).le
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - u by omega)
      have eu : u = c - (j : ℤ) := by omega
      have jh : j ≤ 6 * h := by
        rw [abs_sub_comm, hj, Nat.abs_cast] at hu
        exact_mod_cast hu
      have e := heightAt_left ν 0 η c j
      rw [← eu] at e
      have cj : (u : ℝ) - c = -j := by
        rw [eu]
        push_cast
        ring
      have : (heightAt 0 (η, 0) u : ℝ) - heightAt 0 (η, 0) c - meanStep ν * (u - c)
          = -devBack ν η c j := by
        rw [cj]
        linarith
      rw [this, abs_neg]
      exact (hη.2 j jh).le
  -- the height at `c`
  have atc : ∀ η : Config, (heightAt 0 (η, 0) c : ℝ) ≤ c * meanStep ν + walkSup ν R η := by
    intro η
    have z : heightAt 0 (η, 0) 0 = 0 := by
      rw [heightAt_zero]
      simp
    rcases le_total 0 c with s | s
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le s
      have jR : j ≤ R := by omega
      have e := heightAt_right ν 0 η 0 j
      rw [zero_add, z, Int.cast_zero, sub_zero, ← hj] at e
      have cj : (c : ℝ) = j := by rw [hj, Int.cast_natCast]
      rw [e, cj]
      have := (abs_le.1 (le_walkSup ν jR η).1).2
      linarith
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -c by omega)
      have jR : j ≤ R := by omega
      have e := heightAt_left ν 0 η 0 j
      have ec : (0 : ℤ) - j = c := by omega
      rw [ec, z, Int.cast_zero, zero_sub] at e
      have cj : (c : ℝ) = -j := by
        have : c = -(j : ℤ) := by omega
        rw [this]
        push_cast
        ring
      rw [cj]
      have := (abs_le.1 (le_walkSup ν jR η).2).1
      linarith
  -- the clocks, for good sites
  set Ev : Set (Config × Marks ℤ) := {p | ρ * (1 - ρ) * K + walkSup ν R p.1 / 2 + 2
    ≤ (current (τ ^ 3) p.1 p.2 : ℝ)} with hEv
  have Em : MeasurableSet Ev := by
    refine measurableSet_le ?_ ?_
    · exact ((((measurable_walkSup ν R).comp measurable_fst).div_const 2).const_add _).add_const 2
    · exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_current _)
  have good : ∀ᵐ η ∂(productLaw ν), (clockLaw ℤ) (Prod.mk η ⁻¹' Ev)
      ≤ Bad.indicator 1 η + ENNReal.ofReal (21 * Real.exp (-((M : ℝ) / 48))) := by
    filter_upwards [ae_exists_parts ν (small.trans (by norm_num)) c k0] with η ex
    by_cases bad : η ∈ Bad
    · rw [Set.indicator_of_mem bad, Pi.one_apply]
      exact le_trans prob_le_one le_self_add
    rw [Set.indicator_of_notMem bad, zero_add]
    set θ : ℝ := M / (262144 * τ) with hθ
    have θ0 : 0 ≤ θ := by positivity
    have θ1 : θ ≤ 1 / 8 := by
      rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have e1 : 1 / τ ≤ (M : ℝ) / (64 * τ) := by
      rw [div_le_div_iff₀ τ0 (by positivity)]
      have := mul_le_mul_of_nonneg_right (show (64 : ℝ) ≤ M by linarith) τ0.le
      linarith
    have e2 : (M : ℝ) / (64 * τ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have key := height_upper η 0 c (h := h) (k₁ := k₁) (k₂ := k₂) (T := τ)
      (e := (M : ℝ) / (64 * τ)) (s := (M : ℝ) ^ 2 / 512) (X := (M : ℝ) ^ 2 * τ / 512) (θ := θ)
      (t := τ ^ 3) (w := w) (E := (M : ℝ) * τ) (by positivity) (by linarith) (by positivity)
      e1 e2 θ0 θ1 (by positivity) hw1 hw2 hbox (by positivity) hE h16 hk1n hk2n ex
      (data η bad) gain time
    have x0 : c + ((k₁ : ℤ) - k₂) = 0 := by omega
    rw [x0] at key
    have sub : Prod.mk η ⁻¹' Ev ⊆ {ω | heightAt 0 (η, 0) c + ((k₁ : ℤ) - k₂) + 2 * k₂
        ≤ heightAt 0 (full jumpOne (τ ^ 3) ω η) 0} := by
      intro ω hω
      have hω' : ρ * (1 - ρ) * K + walkSup ν R η / 2 + 2
          ≤ ((full jumpOne (τ ^ 3) ω η).2 : ℝ) := hω
      change heightAt 0 (η, 0) c + ((k₁ : ℤ) - k₂) + 2 * k₂
        ≤ heightAt 0 (full jumpOne (τ ^ 3) ω η) 0
      have z : heightAt 0 (full jumpOne (τ ^ 3) ω η) 0
          = 2 * (full jumpOne (τ ^ 3) ω η).2 := by
        rw [heightAt_zero]
        ring
      rw [z]
      have main : (heightAt 0 (η, 0) c : ℝ) + ((k₁ : ℝ) - k₂) + 2 * k₂
          ≤ 2 * ((full jumpOne (τ ^ 3) ω η).2 : ℝ) := by
        have cm : (c : ℝ) * meanStep ν = -((k₁ : ℝ) - k₂) * (1 - 2 * ρ) := by
          have : (c : ℝ) = -((k₁ : ℝ) - k₂) := by
            rw [hc, hd]
            push_cast
            ring
          rw [this]
          unfold meanStep
          rw [← hρ]
        have r0 : 0 ≤ ρ := by
          rw [hρ]
          exact density_nonneg ν
        have r1 : 0 ≤ 1 - ρ := by linarith
        have u1 : (k₁ : ℝ) ≤ (1 - ρ) ^ 2 * K + 1 := hw ▸ a2
        have u2 : (k₂ : ℝ) ≤ ρ ^ 2 * K + 1 := by
          have e : 1 - w = ρ := by rw [hw]; ring
          rwa [e] at b2
        have m1 := mul_le_mul_of_nonneg_left u1 r0
        have m2 := mul_le_mul_of_nonneg_left u2 r1
        have id : ρ * ((1 - ρ) ^ 2 * K + 1) + (1 - ρ) * (ρ ^ 2 * K + 1)
            = ρ * (1 - ρ) * K + 1 := by ring
        have := atc η
        linarith
      exact_mod_cast main
    have bound : Real.exp (-((M : ℝ) ^ 2 / 512)) + 2 * Real.exp (22 - (M : ℝ) ^ 2 / 512)
        + 18 * Real.exp (-(θ * ((M : ℝ) ^ 2 * τ / 512)) / 2 + 16 * (3 * h : ℕ) * θ ^ 2)
        ≤ 21 * Real.exp (-((M : ℝ) / 48)) := by
      have sq : 8000 * (M : ℝ) ≤ M ^ 2 := by nlinarith
      have a : Real.exp (-((M : ℝ) ^ 2 / 512)) ≤ Real.exp (-((M : ℝ) / 48)) :=
        Real.exp_le_exp.2 (by linarith)
      have b : Real.exp (22 - (M : ℝ) ^ 2 / 512) ≤ Real.exp (-((M : ℝ) / 48)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have c' : Real.exp (-(θ * ((M : ℝ) ^ 2 * τ / 512)) / 2 + 16 * (3 * h : ℕ) * θ ^ 2)
          ≤ Real.exp (-((M : ℝ) / 48)) := by
        refine Real.exp_le_exp.2 ?_
        have x : θ * ((M : ℝ) ^ 2 * τ / 512) = M ^ 3 / 134217728 := by
          rw [hθ]
          field_simp
          ring
        have hh' : (h : ℝ) ≤ 2 * (M * τ ^ 2) := by linarith
        have y : 16 * ((3 * h : ℕ) : ℝ) * θ ^ 2 ≤ M ^ 3 / 671088640 := by
          have := mul_le_mul_of_nonneg_right hh' (show 0 ≤ 48 * θ ^ 2 by positivity)
          push_cast
          refine le_trans (le_of_eq (by ring)) (this.trans ?_)
          have e : 2 * ((M : ℝ) * τ ^ 2) * (48 * θ ^ 2) = M ^ 3 * (96 / 68719476736) := by
            rw [hθ]
            field_simp
            ring
          rw [e]
          have : 0 ≤ (M : ℝ) ^ 3 := by positivity
          have := mul_le_mul_of_nonneg_left
            (show (96 : ℝ) / 68719476736 ≤ 1 / 671088640 by norm_num) this
          linarith
        have z : 64000000 * (M : ℝ) ≤ M ^ 3 := by
          have := mul_le_mul_of_nonneg_right (show (64000000 : ℝ) ≤ M ^ 2 by nlinarith) M0
          nlinarith
        have n0 : -(θ * ((M : ℝ) ^ 2 * τ / 512)) / 2 = -(M ^ 3 / 268435456) := by
          rw [x]
          ring
        linarith
      linarith
    have := (measureReal_mono (μ := clockLaw ℤ) sub).trans (key.trans bound)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 this
  have total : (jointLaw ν) Ev ≤ ENNReal.ofReal (25 * Real.exp (-((M : ℝ) / 48))) := by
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

set_option maxHeartbeats 6000000 in
/-- **The stationary current fluctuates by at most a multiple of `t ^ (1/3)`**, and the multiple
grows at most linearly in the tilt. -/
theorem current_tight :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ β ε : ℝ, 0 ≤ β → 0 < ε →
      ∀ᶠ τ : ℝ in atTop, ∀ (ν : Measure Bool) [IsProbabilityMeasure ν],
        |meanStep ν| ≤ β / τ →
          (jointLaw ν).real
              {p | C₀ * (β + 1) / ε * τ ≤ |(current (τ ^ 3) p.1 p.2 : ℝ)
                - density ν * (1 - density ν) * τ ^ 3|} ≤ ε := by
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * Real.exp (-(1 / 48) * n) with hg
  have gs : Summable g := Real.summable_pow_mul_exp_neg_nat_mul 2 (by norm_num)
  have g0 : ∀ n, 0 ≤ g n := fun n => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  set S : ℝ := ∑' n, g n with hS
  have S0 : 0 ≤ S := tsum_nonneg g0
  set M0 : ℕ := 8000 with hM0
  set B : ℝ := (M0 : ℝ) ^ 2 + 100 * S + 1 with hB
  have B0 : 0 ≤ B := by positivity
  refine ⟨2 * B + 40, by linarith, ?_⟩
  intro β ε hβ hε
  set C : ℝ := (2 * B + 40) * (β + 1) / ε with hC
  have C0 : 0 < C := div_pos (mul_pos (by linarith) (by linarith)) hε
  have tail : ∀ᶠ τ : ℝ in atTop, τ ^ 4 * Real.exp (-(τ / 2304)) ≤ 1 / 200 := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 2304 by norm_num))
    have h2 := h1.const_mul ((2304 : ℝ) ^ 4)
    rw [mul_zero] at h2
    filter_upwards [h2.eventually_le_const (show (0 : ℝ) < 1 / 200 by norm_num)] with τ h
    refine le_trans (le_of_eq ?_) h
    simp only [Function.comp, id_eq]
    field_simp
  filter_upwards [tail, eventually_ge_atTop (400000 + 32 * β),
    eventually_ge_atTop C] with τ htail hτ hτC
  intro ν _ hm
  have := isProbabilityMeasure_clockLaw ℤ
  have τ0 : 0 < τ := by linarith
  have τ1 : 400000 ≤ τ := by linarith
  have M0r : (M0 : ℝ) = 8000 := by rw [hM0]; norm_num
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
  have μ0 : 0 ≤ μ := by
    have h0 := density_nonneg ν
    have h1 := density_le_one ν
    rw [← hρ] at h0 h1
    exact mul_nonneg (mul_nonneg h0 (by linarith)) t0
  have rr : ρ * (1 - ρ) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 - 2 * ρ)]
  -- the initial walk
  set R : ℕ := walkRange β τ with hR
  set W : Config × Marks ℤ → ℝ := fun p => walkSup ν R p.1 with hW
  have Wm : Measurable W := (measurable_walkSup ν R).comp measurable_fst
  have W0 : ∀ p, 0 ≤ W p := fun p => walkSup_nonneg ν R p.1
  have Wi : Integrable W (jointLaw ν) :=
    Integrable.of_bound Wm.aestronglyMeasurable (2 * R) (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (W0 p)]; exact walkSup_le ν R p.1)
  have EW : ∫ p, W p ∂(jointLaw ν) ≤ 36 * (β + 1) * τ := by
    have e : ∫ p, W p ∂(jointLaw ν) = ∫ η, walkSup ν R η ∂(productLaw ν) := by
      unfold jointLaw
      rw [integral_fun_fst (walkSup ν R), probReal_univ, one_smul]
    rw [e]
    refine (integral_walkSup_le ν R).trans ?_
    have Rr : (R : ℝ) ≤ 2 * β * τ ^ 2 + 3 := by
      rw [hR]
      unfold walkRange
      push_cast
      have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * β * τ ^ 2 by positivity)).le
      linarith
    have sq : Real.sqrt R ≤ (β + 1) * τ := by
      have p : 0 ≤ (β + 1) * τ := mul_nonneg (by linarith) τ0.le
      rw [Real.sqrt_le_left p]
      have a : 3 ≤ τ ^ 2 := by nlinarith
      have b : 0 ≤ β ^ 2 * τ ^ 2 := by positivity
      nlinarith
    have : 1 ≤ (β + 1) * τ := by
      have := mul_le_mul_of_nonneg_right (show 1 ≤ β + 1 by linarith) τ0.le
      linarith
    linarith
  -- the positive part
  set Mx : ℕ := ⌊τ / 48⌋₊ with hMx
  have Mx1 : (Mx : ℝ) ≤ τ / 48 := Nat.floor_le (by positivity)
  have Mx2 : τ / 48 < Mx + 1 := Nat.lt_floor_add_one _
  have M0x : M0 ≤ Mx := by
    have : (M0 : ℝ) < Mx := by
      rw [M0r]
      linarith
    exact_mod_cast this.le
  set Z : Config × Marks ℤ → ℝ := fun p => Y p - μ - W p / 2 - 2 with hZ
  set A : ℕ → Set (Config × Marks ℤ) := fun M => {p | (M : ℝ) ^ 2 * τ / 256 ≤ Z p} with hA
  have Zm : Measurable Z := ((Ym.sub measurable_const).sub (Wm.div_const 2)).sub
    measurable_const
  have Am : ∀ M, MeasurableSet (A M) := fun M => measurableSet_le measurable_const Zm
  have AP : ∀ M, M0 ≤ M → M ≤ Mx → (jointLaw ν).real (A M) ≤ 25 * Real.exp (-((M : ℝ) / 48)) := by
    intro M h1 h2
    have m1 : (8000 : ℝ) ≤ M := by
      rw [← M0r]
      exact_mod_cast h1
    have m2 : (M : ℝ) ≤ τ / 48 := le_trans (by exact_mod_cast h2) Mx1
    have up := current_upper ν (β := β) (τ := τ) (M := M) hβ hτ m1 m2 hm
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) up
    filter_upwards [nn] with p hp h
    have h' : (M : ℝ) ^ 2 * τ / 256 ≤ Y p - μ - W p / 2 - 2 := h
    have le : Y p ≤ (current t p.1 p.2 : ℝ) := by
      rw [hY, cutCurrent_eq]
      exact max_le (by exact_mod_cast hp) (min_le_left _ _)
    change ρ * (1 - ρ) * (τ ^ 3 + (M : ℝ) ^ 2 * τ / 64) + W p / 2 + 2
      ≤ (current t p.1 p.2 : ℝ)
    have q := mul_le_mul_of_nonneg_right rr (show 0 ≤ (M : ℝ) ^ 2 * τ / 64 by positivity)
    have e : ρ * (1 - ρ) * (τ ^ 3 + (M : ℝ) ^ 2 * τ / 64)
        = μ + ρ * (1 - ρ) * ((M : ℝ) ^ 2 * τ / 64) := by
      rw [hμ, ht]
      ring
    linarith
  set G : Config × Marks ℤ → ℝ := fun p => (M0 : ℝ) ^ 2 * τ
      + (∑ M ∈ Finset.Icc M0 Mx, (A M).indicator (fun _ => ((M : ℝ) + 1) ^ 2 * τ) p)
      + (A Mx).indicator (fun _ => (K : ℝ) + 1) p with hG
  have ind : ∀ M (c : ℝ), Integrable ((A M).indicator fun _ => c) (jointLaw ν) := fun M c =>
    (integrable_const c).indicator (Am M)
  have Gi : Integrable G (jointLaw ν) :=
    ((integrable_const _).add (integrable_finsetSum _ fun M _ => ind M _)).add (ind Mx _)
  have pos : ∀ p, max (Z p) 0 ≤ G p := by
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
      have := W0 p
      have : Z p ≤ K + 1 := by
        simp only [hZ]
        linarith
      linarith
    by_cases d : Z p < (M0 : ℝ) ^ 2 * τ / 256
    · linarith
    rw [not_lt] at d
    have ex : ∃ M ∈ Finset.Icc M0 Mx, p ∈ A M ∧ Z p < ((M : ℝ) + 1) ^ 2 * τ / 256 := by
      set F := (Finset.Icc M0 Mx).filter fun M : ℕ => (M : ℝ) ^ 2 * τ / 256 ≤ Z p with hF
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
    have : 0 ≤ ((M : ℝ) + 1) ^ 2 * τ := by positivity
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
          rw [M0r] at this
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
  have Zi : Integrable Z (jointLaw ν) :=
    ((Yi.sub (integrable_const _)).sub (Wi.div_const 2)).sub (integrable_const _)
  have Pi' : Integrable (fun p => max (Z p) 0) (jointLaw ν) := Zi.pos_part
  have Pos : Integrable (fun p => max (Y p - μ) 0) (jointLaw ν) :=
    (Yi.sub (integrable_const _)).pos_part
  have i0 : Integrable (fun p => max (Z p) 0 + W p / 2) (jointLaw ν) :=
    Pi'.add (Wi.div_const 2)
  have i3 : Integrable (fun p => max (Z p) 0 + W p / 2 + 2) (jointLaw ν) :=
    i0.add (integrable_const _)
  have EP : ∫ p, max (Y p - μ) 0 ∂(jointLaw ν) ≤ B * τ + 18 * (β + 1) * τ + 2 := by
    have le : ∀ p, max (Y p - μ) 0 ≤ max (Z p) 0 + W p / 2 + 2 := by
      intro p
      have a := le_max_left (Z p) 0
      have b := le_max_right (Z p) 0
      have c := W0 p
      have e : Y p - μ = Z p + W p / 2 + 2 := by
        simp only [hZ]
        ring
      exact max_le (by linarith) (by linarith)
    refine (integral_mono Pos i3 le).trans ?_
    rw [integral_add i0 (integrable_const _), integral_add Pi' (Wi.div_const 2),
      integral_div, integral_const, probReal_univ, one_smul]
    have := (integral_mono Pi' Gi pos).trans IG
    linarith
  have absY : ∫ p, |Y p - μ| ∂(jointLaw ν) ≤ (2 * B + 40) * (β + 1) * τ := by
    have e : (fun p => |Y p - μ|) = fun p => 2 * max (Y p - μ) 0 - (Y p - μ) := by
      funext p
      rcases le_total (Y p - μ) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h]
        ring
      · rw [abs_of_nonneg h, max_eq_left h]
        ring
    have i1 : Integrable (fun p => Y p - μ) (jointLaw ν) := Yi.sub (integrable_const _)
    rw [e, integral_sub (Pos.const_mul 2) i1, integral_const_mul,
      integral_sub Yi (integrable_const _), integral_const, probReal_univ, one_smul]
    have a : B * τ ≤ B * (β + 1) * τ := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ β + 1 by linarith) (mul_nonneg B0 τ0.le)
      linarith
    have b : τ ≤ (β + 1) * τ := le_mul_of_one_le_left τ0.le (by linarith)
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
  have last : (2 * B + 40) * (β + 1) * τ = C * τ * ε := by
    rw [hC]
    field_simp
  have := markov.trans (absY.trans_eq last)
  exact le_of_mul_le_mul_left this Cτ

end FiniteRangeExclusion.Tasep
