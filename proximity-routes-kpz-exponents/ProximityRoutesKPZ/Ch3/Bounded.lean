/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Reach
public import ProximityRoutesKPZ.Prop81
public import ProximityRoutesKPZ.Ch2.FaceMoment

/-!
# Chapter 3, (1.3): the count of contacts is finite

For fixed sources the integral over the delay of the expected number of contacts is at most a fixed
power of the radius of the scale. This is the bound from which the recursion starts.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Cut ProximityRoutesKPZ.Law
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Ch3

open Explore PoissonContent

variable {E : Set ℂ → ℂ → ℂ → Prop} {N : ℕ} {μ K : ℝ}

/-- For long strips the cost from a source on the left face has a second moment. -/
lemma face_second (hE : IsNetworkRule E) (μ1 : 1 ≤ μ) (K1 : 1 ≤ K) :
    ∃ n2 : ℕ, ∀ N : ℕ, n2 ≤ N → ∀ a : ℤ,
      ∫⁻ c, ENNReal.ofReal (toRight (mapOf E N μ K (Law.glue c)) (edge a) ^ 2) ∂P0 < ∞ := by
  obtain ⟨K2, C, cc, n2, -, -, -, h⟩ :=
    Ch2.exists_face_moment E hE μ μ1 K K1 Contents P0 Law.glue isPoisson0
  refine ⟨n2, fun N hN a => ?_⟩
  have valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩ := ⟨μ1, K1, Nat.cast_nonneg N⟩
  have four := h N hN univ
  rw [Measure.restrict_univ, measure_univ, mul_one] at four
  have shift := lintegral_toRight_shift (P := P0) (ω := Law.glue) isPoisson0 hE valid
    (o := 0) (v := edge a) Complex.zero_re rfl (fun x => ENNReal.ofReal (x ^ 4))
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 4))
  rw [zero_add] at shift
  have fin : ∫⁻ c, ENNReal.ofReal (toRight (mapOf E N μ K (Law.glue c)) (edge a) ^ 4) ∂P0 < ∞ := by
    refine lt_of_eq_of_lt shift (four.trans_lt ?_)
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have le : ∀ x : ℝ, ENNReal.ofReal (x ^ 2) ≤ 1 + ENNReal.ofReal (x ^ 4) := by
    intro x
    have p : 0 ≤ x ^ 4 := by positivity
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one p]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]
  refine (lintegral_mono fun c => le _).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, fin⟩

/-- **(1.3).** -/
theorem contactInt_bounded (hE : IsNetworkRule E) (μ1 : 1 ≤ μ) (K1 : 1 ≤ K) :
    ∃ n2 : ℕ, ∀ N : ℕ, n2 ≤ N → ∀ a b : ℤ, ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℕ, 1000 * K ≤ sa L →
      contactInt E N μ K a b L ≤ ENNReal.ofReal (B * sa L ^ 84) := by
  obtain ⟨n2, hn⟩ := face_second hE μ1 K1
  obtain ⟨Cg, Cg0, hg⟩ := gap_le
  refine ⟨n2, fun N hN a b => ?_⟩
  have valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩ := ⟨μ1, K1, Nat.cast_nonneg N⟩
  have μ0 : 0 < μ := one_pos.trans_le μ1
  set S2 : ℝ≥0∞ := ∫⁻ c, ENNReal.ofReal (toRight (mapOf E N μ K (Law.glue c)) (edge a) ^ 2) ∂P0
    with hS2
  have S2t : S2 ≠ ∞ := (hn N hN a).ne
  set s2 : ℝ := S2.toReal with hs2
  have s20 : 0 ≤ s2 := ENNReal.toReal_nonneg
  set W : ℝ := window K a b with hW
  have W0 : 0 ≤ W := mul_nonneg (by linarith) (by positivity)
  set A : ℝ := 3 + 2 * μ * (2 + 2 * Cg) with hA
  have A0 : 0 ≤ A := by
    have := mul_nonneg (show 0 ≤ 2 * μ by linarith) (show 0 ≤ 2 + 2 * Cg by linarith)
    linarith
  refine ⟨(2 * A ^ 2 + 8 * μ ^ 2 * s2) * (2 * W), by positivity, fun L price => ?_⟩
  have a6 := sa_big L
  have a1 : 1 ≤ sa L := by linarith
  have p7 : sa L ^ 7 ≤ sa L ^ 42 := pow_le_pow_right₀ a1 (by norm_num)
  have p35 : sa L ^ 35 ≤ sa L ^ 42 := pow_le_pow_right₀ a1 (by norm_num)
  have p42 : 1 ≤ sa L ^ 42 := one_le_pow₀ a1
  have p7' : 0 ≤ sa L ^ 7 := pow_nonneg (by linarith) _
  have p84 : sa L ^ 84 = (sa L ^ 42) ^ 2 := by rw [← pow_mul]
  have gl : gap L ≤ Cg * sa L ^ 42 := (hg L).trans (mul_le_mul_of_nonneg_left p35 Cg0)
  have gp := gap_nonneg L
  set g : ℝ := (sa L ^ 7) ^ 6 with hgdef
  have ge : g = sa L ^ 42 := by rw [hgdef, ← pow_mul]
  set D : Contents → ℝ := fun c => sa L ^ 7 + μ * (G E N μ K a c + g + 2 * gap L) with hD
  have Dm : Measurable D :=
    measurable_const.add (((measurable_G hE valid a).add_const g |>.add_const _).const_mul μ)
  set Bq : ℤ × ℤ → Set Contents := fun q => {c | dist (xc q) (edge a) ≤ D c} with hBq
  have Bm : ∀ q, MeasurableSet (Bq q) := fun q => measurableSet_le measurable_const Dm
  set F : Contents → ℝ := fun c => toRight (mapOf E N μ K (Law.glue c)) (edge a) with hF
  have key : ∀ t : ℝ, (∑' q : ℤ × ℤ, if 0 ≤ q.1 ∧ q.1 < N then
        P0 {c | Reg (Law.glue c) L q ∧ Contact (mapOf E N μ K (Law.glue c)) (pair a b t) (xc q)
          (sa L ^ 7) g}
      else 0)
      ≤ ENNReal.ofReal ((2 * A ^ 2 + 8 * μ ^ 2 * s2) * sa L ^ 84) := by
    intro t
    have step1 : ∀ q : ℤ × ℤ, (if 0 ≤ q.1 ∧ q.1 < N then
          P0 {c | Reg (Law.glue c) L q ∧ Contact (mapOf E N μ K (Law.glue c)) (pair a b t) (xc q)
            (sa L ^ 7) g}
        else 0) ≤ ∫⁻ c, (Bq q).indicator 1 c ∂P0 := by
      intro q
      rw [lintegral_indicator_one (Bm q)]
      split
      swap
      · exact zero_le
      rename_i range
      refine measure_mono_ae ?_
      filter_upwards [ae_typical (N := N) hE valid] with c typ
      rintro ⟨reg, con⟩
      have qs : xc q ∈ strip (mapOf E N μ K (Law.glue c)) := by
        have r0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast range.1
        have r1 : (q.1 : ℝ) + 1 ≤ (N : ℝ) := by
          have : q.1 + 1 ≤ (N : ℤ) := range.2
          exact_mod_cast this
        refine ⟨?_, ?_⟩
        · change (0 : ℝ) ≤ (q.1 : ℝ) + 1 / 2
          linarith
        · change (q.1 : ℝ) + 1 / 2 ≤ (N : ℝ)
          linarith
      have R : Regular (mapOf E N μ K (Law.glue c)) L q :=
        ⟨valid_mapOf valid _, hE, typ.2.1, fun R => isPoisson0.locallyFinite c R, reg, qs, price⟩
      have k := contact_near_source R typ.1 (S := pair a b t) rfl rfl con
      have e : G E N μ K a c = F c := G_eq valid typ.1 a
      change dist (xc q) (edge a) ≤ sa L ^ 7 + μ * (G E N μ K a c + g + 2 * gap L)
      rw [e]
      exact k
    refine (ENNReal.tsum_le_tsum step1).trans ?_
    rw [← lintegral_tsum fun q => (measurable_one.indicator (Bm q)).aemeasurable]
    have point : ∀ᵐ c ∂P0, (∑' q : ℤ × ℤ, (Bq q).indicator (1 : Contents → ℝ≥0∞) c)
        ≤ ENNReal.ofReal (2 * A ^ 2 * sa L ^ 84)
          + ENNReal.ofReal (8 * μ ^ 2) * ENNReal.ofReal (F c ^ 2) := by
      filter_upwards [ae_typical (N := N) hE valid] with c typ
      have e : G E N μ K a c = F c := G_eq valid typ.1 a
      have F0 : 0 ≤ F c := F_nonneg valid c a
      have D0 : 0 ≤ D c := by
        have : 0 ≤ μ * (F c + g + 2 * gap L) := mul_nonneg μ0.le (by rw [ge]; linarith)
        rw [hD]
        dsimp only
        rw [e]
        linarith
      have bound : (2 * (D c + 1) + 1) ^ 2
          ≤ 2 * A ^ 2 * sa L ^ 84 + 8 * μ ^ 2 * F c ^ 2 := by
        have lin : 2 * (D c + 1) + 1 ≤ A * sa L ^ 42 + 2 * μ * F c := by
          have m := mul_le_mul_of_nonneg_left
            (show g + 2 * gap L ≤ (2 + 2 * Cg) * sa L ^ 42 by rw [ge]; linarith)
            (show 0 ≤ 2 * μ by linarith)
          have e1 : A * sa L ^ 42
              = 3 * sa L ^ 42 + 2 * μ * ((2 + 2 * Cg) * sa L ^ 42) := by rw [hA]; ring
          have e2 : 2 * (D c + 1) + 1
              = 2 * sa L ^ 7 + 3 + 2 * μ * (g + 2 * gap L) + 2 * μ * F c := by
            rw [hD]
            dsimp only
            rw [e]
            ring
          have big : 2 * sa L ^ 7 + 3 ≤ 3 * sa L ^ 42 := by
            have : 3 ≤ sa L ^ 7 := by
              have := le_self_pow₀ a1 (show (7 : ℕ) ≠ 0 by norm_num)
              linarith
            linarith
          linarith
        have p := pow_le_pow_left₀ (show 0 ≤ 2 * (D c + 1) + 1 by linarith) lin 2
        have two : (A * sa L ^ 42 + 2 * μ * F c) ^ 2
            ≤ 2 * (A * sa L ^ 42) ^ 2 + 2 * (2 * μ * F c) ^ 2 := by
          nlinarith [sq_nonneg (A * sa L ^ 42 - 2 * μ * F c)]
        have e3 : 2 * (A * sa L ^ 42) ^ 2 + 2 * (2 * μ * F c) ^ 2
            = 2 * A ^ 2 * sa L ^ 84 + 8 * μ ^ 2 * F c ^ 2 := by rw [p84]; ring
        linarith
      have sum : (∑' q : ℤ × ℤ, (Bq q).indicator (1 : Contents → ℝ≥0∞) c)
          ≤ ENNReal.ofReal ((2 * (D c + 1) + 1) ^ 2) := by
        refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
        classical
        have c1 : ∑ q ∈ s, (Bq q).indicator (1 : Contents → ℝ≥0∞) c
            = ((s.filter fun q => c ∈ Bq q).card : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases h : c ∈ Bq q
          · rw [indicator_of_mem h, if_pos h, Nat.cast_one]
            rfl
          · rw [indicator_of_notMem h, if_neg h, Nat.cast_zero]
        rw [c1, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        refine card_cells (q₀ := (0, a)) (by linarith) fun q hq => ?_
        have d : dist (xc q) (edge a) ≤ D c := (Finset.mem_filter.1 hq).2
        have half : dist (edge a) (xc (0, a)) ≤ 1 := by
          rw [dist_eq_norm]
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          have x : (edge a - xc (0, a)).re = -(1 / 2) := by
            rw [Complex.sub_re]
            change (0 : ℝ) - (((0 : ℤ) : ℝ) + 1 / 2) = _
            norm_num
          have y : (edge a - xc (0, a)).im = -(1 / 2) := by
            rw [Complex.sub_im]
            change (a : ℝ) - ((a : ℝ) + 1 / 2) = _
            ring
          rw [x, y, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num
        have tri := dist_triangle (xc q) (edge a) (xc (0, a))
        linarith
      exact sum.trans ((ENNReal.ofReal_le_ofReal bound).trans (le_of_eq (by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (show 0 ≤ 8 * μ ^ 2 by positivity)])))
    refine (lintegral_mono_ae point).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have eS : ∫⁻ c, ENNReal.ofReal (F c ^ 2) ∂P0 = ENNReal.ofReal s2 :=
      (ENNReal.ofReal_toReal S2t).symm
    rw [eS, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have one : 1 ≤ sa L ^ 84 := one_le_pow₀ a1
    have := le_mul_of_one_le_right (show 0 ≤ 8 * μ ^ 2 * s2 by positivity) one
    have e4 : (2 * A ^ 2 + 8 * μ ^ 2 * s2) * sa L ^ 84
        = 2 * A ^ 2 * sa L ^ 84 + 8 * μ ^ 2 * s2 * sa L ^ 84 := by ring
    linarith
  unfold contactInt
  refine (setLIntegral_mono measurable_const fun t _ => key t).trans ?_
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← hW]
  ring

end Ch3
end ProximityRoutesKPZ
