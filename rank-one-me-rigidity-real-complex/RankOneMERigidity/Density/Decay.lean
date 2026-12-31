/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Density.Setup
public import RankOneMERigidity.Density.Test

/-!
# Forms with explicit decay decay on the orbits of a cocompact lattice
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace RankOneMERigidity.Lib.Taut

open Deform Forms Whitney
open scoped ChartAction

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

/-- The hyperbolic cosine of the distance to the centre. -/
noncomputable def sq1 (y : V K n) : ℝ := √(1 + ‖y‖ ^ 2)

theorem one_le_sq1 (y : V K n) : 1 ≤ sq1 y :=
  Real.one_le_sqrt.2 (by nlinarith [norm_nonneg y])

theorem sq1_pos (y : V K n) : 0 < sq1 y := zero_lt_one.trans_le (one_le_sq1 y)

theorem cosh_hdist_chart (y : V K n) : Real.cosh (hdist 0 (chart y : Hyp K n)) = sq1 y := by
  rw [cosh_hdist, coshD_zero_left]
  unfold ch sq1
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have h : 1 - ‖(chart y : V K n)‖ ^ 2 = (1 + ‖y‖ ^ 2)⁻¹ := by
    rw [val_chart, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt h0.le]
    field_simp
    ring
  rw [h, Real.sqrt_inv, inv_inv]

theorem cosh_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh (a + b) ≤ 2 * (Real.cosh a * Real.cosh b) := by
  rw [Real.cosh_add]
  have h1 : Real.sinh a ≤ Real.cosh a := (Real.sinh_lt_cosh a).le
  have h2 : Real.sinh b ≤ Real.cosh b := (Real.sinh_lt_cosh b).le
  have h := mul_le_mul h1 h2 (Real.sinh_nonneg_iff.2 hb) (Real.cosh_pos a).le
  linarith

/-- Both comparisons of `g • w` with `g • 0`. -/
theorem sq1_smul_le (g : hypGroup K n) (w : V K n) :
    sq1 (g • (0 : V K n)) ≤ 2 * (sq1 w * sq1 (g • w)) ∧
      sq1 (g • w) ≤ 2 * (sq1 w * sq1 (g • (0 : V K n))) := by
  have e : ∀ y : V K n, sq1 (g • y) = Real.cosh (hdist 0 (g • (chart y : Hyp K n))) := fun y => by
    rw [← cosh_hdist_chart, chart_smul]
  have h0 : (chart (0 : V K n) : Hyp K n) = 0 := chart_zero
  have d1 : hdist (g • (chart w : Hyp K n)) (g • (0 : Hyp K n)) = hdist 0 (chart w : Hyp K n) := by
    rw [hdist_smul]
    unfold hdist
    rw [coshD_comm]
  have d2 : hdist (g • (0 : Hyp K n)) (g • (chart w : Hyp K n)) = hdist 0 (chart w : Hyp K n) :=
    hdist_smul _ _ _
  have key : ∀ x y : Hyp K n, hdist x y = hdist 0 (chart w : Hyp K n) →
      Real.cosh (hdist 0 y) ≤ 2 * (sq1 w * Real.cosh (hdist 0 x)) := by
    intro x y h
    rw [← cosh_hdist_chart w]
    have h1 := hdist_triangle 0 x y
    rw [h] at h1
    have h2 : Real.cosh (hdist 0 y) ≤
        Real.cosh (hdist 0 (chart w : Hyp K n) + hdist 0 x) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (hdist_nonneg _ _),
        abs_of_nonneg (add_nonneg (hdist_nonneg _ _) (hdist_nonneg _ _)), add_comm]
      exact h1
    exact h2.trans (cosh_add_le _ _ (hdist_nonneg _ _) (hdist_nonneg _ _))
  rw [e, e, h0]
  exact ⟨key _ _ d1, key _ _ d2⟩

/-- A single form as a form of all degrees. -/
noncomputable def single (k : ℕ) (a : V K n → Form (V K n) k) : Graded (V K n) :=
  Function.update (0 : Graded (V K n)) k a

theorem single_self (k : ℕ) (a : V K n → Form (V K n) k) : single k a k = a := by
  unfold single
  rw [Function.update_self]

theorem single_of_ne {k m : ℕ} (a : V K n → Form (V K n) k) (h : m ≠ k) : single k a m = 0 := by
  unfold single
  rw [Function.update_of_ne h]
  rfl

theorem smooth_single {k : ℕ} {a : V K n → Form (V K n) k} (ha : ContDiff ℝ ∞ a) :
    Smooth (single k a) := by
  intro m
  by_cases h : m = k
  · subst h
    rw [single_self]
    exact ha
  · rw [single_of_ne a h]
    exact contDiff_const

theorem D_single {k : ℕ} {a : V K n → Form (V K n) k} (hcl : ∀ y, extDeriv a y = 0) :
    Whitney.D (single k a) = 0 := by
  funext m
  cases m with
  | zero => rfl
  | succ m =>
    funext y
    change extDeriv (single k a m) y = 0
    by_cases h : m = k
    · subst h
      rw [single_self]
      exact hcl y
    · rw [single_of_ne a h, extDeriv_zero']
      rfl

/-- The translates of the centre are summable against an integrable power of the decay. -/
theorem summable_orbit {𝓗 : Space (V K n) (Bdry K n)} {Γ : Subgroup (hypGroup K n)}
    [Countable Γ] {c : Cover Γ (V K n)} (P : Domain c 𝓗.vol) (q : ℕ)
    (hi : Integrable (fun y => ((sq1 y)⁻¹ ^ q) ^ 2) 𝓗.vol) :
    Summable fun g : Γ => ((sq1 (g • (0 : V K n)))⁻¹ ^ q) ^ 2 := by
  set T : Γ → Set (V K n) := fun g => (fun y : V K n => g⁻¹ • y) ⁻¹' P.D with hT
  have hTm : ∀ g, MeasurableSet (T g) := fun g =>
    P.measurable.preimage (P.invariant g⁻¹).measurable
  have hcover : (⋃ g, T g) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ?_
    obtain ⟨g, z, hz, rfl⟩ := P.exists_rep y
    exact ⟨g, by change g⁻¹ • g • z ∈ P.D; rwa [inv_smul_smul]⟩
  have hdisj : Pairwise fun a b => Disjoint (T a) (T b) := by
    intro a b hab
    refine Set.disjoint_left.2 fun y ha hb => hab ?_
    obtain ⟨g, -, hu⟩ := P.unique y
    exact inv_injective ((hu _ ha).trans (hu _ hb).symm)
  have hm : ∀ g, 𝓗.vol (T g) = 𝓗.vol P.D := fun g =>
    (P.invariant g⁻¹).measure_preimage P.measurable.nullMeasurableSet
  have hpos : 𝓗.vol P.D ≠ 0 := by
    intro h0
    have h1 : 𝓗.vol Set.univ = 0 := by
      rw [← hcover]
      exact measure_iUnion_null fun g => by rw [hm, h0]
    have hdc : Continuous fun y => (𝓗.L y : V K n →L[ℝ] V K n).det :=
      ContinuousLinearMap.continuous_det.comp 𝓗.L_cont
    have h2 : (volume : Measure (V K n)).withDensity
        (fun y => ENNReal.ofReal (𝓗.L y : V K n →L[ℝ] V K n).det) = 0 :=
      Measure.measure_univ_eq_zero.1 h1
    rw [withDensity_eq_zero_iff hdc.measurable.ennreal_ofReal.aemeasurable] at h2
    obtain ⟨y, hy⟩ := h2.exists
    exact (ENNReal.ofReal_pos.2 (𝓗.L_det y)).ne' hy
  obtain ⟨M, hM⟩ := P.compact.exists_bound_of_continuousOn
    (f := fun y : V K n => sq1 y) (by unfold sq1; fun_prop)
  set M' : ℝ := max M 1 with hM'
  have hM'0 : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  set t : Γ → ℝ := fun g => ((sq1 (g • (0 : V K n)))⁻¹ ^ q) ^ 2 with ht
  have ht0 : ∀ g, 0 ≤ t g := fun g => sq_nonneg _
  set κ : ℝ := (((2 * M')⁻¹) ^ q) ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have low : ∀ g : Γ, ENNReal.ofReal (κ * t g) * 𝓗.vol P.D ≤
      ∫⁻ y in T g, ENNReal.ofReal (((sq1 y)⁻¹ ^ q) ^ 2) ∂𝓗.vol := by
    intro g
    rw [← hm g, ← setLIntegral_const]
    refine setLIntegral_mono' (hTm g) fun y hy => ENNReal.ofReal_le_ofReal ?_
    have hz : g⁻¹ • y ∈ P.D := hy
    have h1 := (sq1_smul_le (g : hypGroup K n) (g⁻¹ • y)).2
    have e : (g : hypGroup K n) • (g⁻¹ • y) = y := smul_inv_smul g y
    rw [e] at h1
    have h2 : sq1 (g⁻¹ • y) ≤ M' := by
      have h3 := hM _ (subset_closure hz)
      rw [Real.norm_of_nonneg (sq1_pos _).le] at h3
      exact h3.trans (le_max_left _ _)
    have h4 : sq1 y ≤ 2 * M' * sq1 (g • (0 : V K n)) := by
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (sq1_pos _).le) zero_le_two)
    have h5 : (2 * M')⁻¹ * (sq1 (g • (0 : V K n)))⁻¹ ≤ (sq1 y)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (sq1_pos _) h4
    rw [hκ, ht, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg (mul_nonneg (inv_nonneg.2 (by positivity))
      (inv_nonneg.2 (sq1_pos _).le)) _) (pow_le_pow_left₀ (mul_nonneg
      (inv_nonneg.2 (by positivity)) (inv_nonneg.2 (sq1_pos _).le)) h5 _) 2
  have total : ∑' g : Γ, ENNReal.ofReal (κ * t g) * 𝓗.vol P.D ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum low)
    rw [← lintegral_iUnion hTm hdisj, hcover, setLIntegral_univ]
    exact hi.lintegral_lt_top.ne
  rw [ENNReal.tsum_mul_right] at total
  have h1 : ∑' g : Γ, ENNReal.ofReal (κ * t g) ≠ ⊤ := fun h => by
    rw [h, ENNReal.top_mul hpos] at total
    exact total rfl
  have h2 := ENNReal.summable_toReal h1
  have h3 : Summable fun g => κ * t g :=
    h2.congr fun g => ENNReal.toReal_ofReal (mul_nonneg hκ0.le (ht0 g))
  exact (summable_mul_left_iff hκ0.ne').1 h3

/-- **A form with explicit decay decays on the orbits.** -/
theorem decays_of_decaying {𝓗 : Space (V K n) (Bdry K n)} (h𝓗 : IsHypSpace 𝓗)
    {Γ : Subgroup (hypGroup K n)} [Countable Γ] {c : Cover Γ (V K n)} (P : Domain c 𝓗.vol)
    {k : ℕ} {a : V K n → Form (V K n) k} (ha : Decaying 𝓗 a) :
    (latticeFrame h𝓗 c).Decays (single k a) k := by
  obtain ⟨q, C, hC, hb, hi⟩ := ha
  have hsum := summable_orbit P q hi
  intro B hB
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn
    (f := fun y : V K n => sq1 y) (by unfold sq1; fun_prop)
  set M' : ℝ := max M 1 with hM'
  have hM'0 : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  have hs0 : ∀ g : Γ, 0 ≤ C * (2 * M') ^ q * (sq1 (g • (0 : V K n)))⁻¹ ^ q := fun g =>
    mul_nonneg (mul_nonneg hC (pow_nonneg (by positivity) _))
      (pow_nonneg (inv_nonneg.2 (sq1_pos _).le) _)
  refine ⟨fun g => ⟨_, hs0 g⟩, ?_, fun g w hw => ?_⟩
  · refine (hsum.mul_left ((C * (2 * M') ^ q) ^ 2)).congr fun g => ?_
    change _ = (C * (2 * M') ^ q * (sq1 (g • (0 : V K n)))⁻¹ ^ q) ^ 2
    rw [mul_pow]
  · have e : (latticeFrame h𝓗 c).nz (single k a) k (g • w) = normz 𝓗 a (g • w) := by
      unfold Frame.nz normz
      rw [single_self]
      rfl
    rw [e]
    refine (hb _).trans ?_
    change C * (sq1 (g • w))⁻¹ ^ q ≤ C * (2 * M') ^ q * (sq1 (g • (0 : V K n)))⁻¹ ^ q
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (sq1_pos _).le) ?_ _) hC
    have h1 : sq1 (g • (0 : V K n)) ≤ 2 * (sq1 w * sq1 (g • w)) :=
      (sq1_smul_le (g : hypGroup K n) w).1
    have h2 : sq1 w ≤ M' := by
      have h3 := hM w hw
      rw [Real.norm_of_nonneg (sq1_pos _).le] at h3
      exact h3.trans (le_max_left _ _)
    have h4 : sq1 (g • (0 : V K n)) ≤ 2 * M' * sq1 (g • w) := by
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (sq1_pos _).le) zero_le_two)
    rw [← div_eq_mul_inv, le_div_iff₀ (sq1_pos _), inv_mul_le_iff₀ (sq1_pos _)]
    exact h4.trans_eq (mul_comm _ _)

end RankOneMERigidity.Lib.Taut
