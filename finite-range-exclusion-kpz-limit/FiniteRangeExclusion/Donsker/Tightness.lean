/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Equilibrium
public import FiniteRangeExclusion.Donsker.FunctionalLimit

/-!
# Tightness of moduli, and Donsker's theorem in `C(ℝ, ℝ)`

A bound on the fluctuations over intervals gives tight moduli of continuity
(`tight_of_fluct`). With `convLaw_of_fdd_of_modulus` this is Donsker's invariance principle for the
uniform convergence on compact sets (`donsker_continuous`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

variable {ι Ω Ω' : Type*} {l : Filter ι} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'}

/-- The probability that `f` moves by more than `η` over a distance `δ` in `[-K, K]`. -/
theorem measureReal_modulus_le [IsFiniteMeasure P] {f : Ω → ℝ → ℝ} {C h K δ η : ℝ}
    (hC : 0 ≤ C) (hF : Fluct P f C h) (hK : 0 ≤ K) (hδ : 0 < δ) (hh : h ≤ 2 * δ) (hη : 0 < η) :
    P.real {ω | ∃ x ∈ Icc (-K) K, ∃ y ∈ Icc (-K) K, |x - y| ≤ δ ∧ η < |f ω x - f ω y|} ≤
      64 * C * (2 * K + δ) * δ / η ^ 4 := by
  set N : ℕ := ⌊2 * K / δ⌋₊ + 1 with hN
  set a : ℕ → ℝ := fun j => -K + j * δ with ha
  set A : ℕ → Set Ω := fun j => {ω | ∃ y ∈ Icc (a j) (a j + 2 * δ), η / 2 < |f ω y - f ω (a j)|}
    with hA
  have sub : {ω | ∃ x ∈ Icc (-K) K, ∃ y ∈ Icc (-K) K, |x - y| ≤ δ ∧ η < |f ω x - f ω y|} ⊆
      ⋃ j ∈ Finset.range N, A j := by
    rintro ω ⟨x, hx, y, hy, hxy, h⟩
    -- the left one of the two points gives the cell
    obtain ⟨u, v, hu, hv, huv, hvu, h'⟩ : ∃ u v : ℝ, u ∈ Icc (-K) K ∧ v ∈ Icc (-K) K ∧ u ≤ v ∧
        v - u ≤ δ ∧ η < |f ω u - f ω v| := by
      rcases le_total x y with c | c
      · refine ⟨x, y, hx, hy, c, ?_, h⟩
        rw [abs_sub_comm] at hxy
        exact (le_abs_self _).trans hxy
      · refine ⟨y, x, hy, hx, c, (le_abs_self _).trans hxy, ?_⟩
        rwa [abs_sub_comm]
    set j := ⌊(u + K) / δ⌋₊ with hj
    have t0 : 0 ≤ (u + K) / δ := div_nonneg (by linarith [hu.1]) hδ.le
    have j1 : (j : ℝ) * δ ≤ u + K := (le_div_iff₀ hδ).1 (Nat.floor_le t0)
    have j2 : u + K < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
    have jN : j ∈ Finset.range N := by
      refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
      exact div_le_div_of_nonneg_right (by linarith [hu.2]) hδ.le
    refine mem_iUnion₂.2 ⟨j, jN, ?_⟩
    have mu : u ∈ Icc (a j) (a j + 2 * δ) := by
      simp only [ha]
      exact ⟨by linarith, by linarith⟩
    have mv : v ∈ Icc (a j) (a j + 2 * δ) := by
      simp only [ha]
      exact ⟨by linarith, by linarith⟩
    by_contra hcon
    have b1 : |f ω u - f ω (a j)| ≤ η / 2 := not_lt.1 fun c => hcon ⟨u, mu, c⟩
    have b2 : |f ω v - f ω (a j)| ≤ η / 2 := not_lt.1 fun c => hcon ⟨v, mv, c⟩
    have := abs_sub_le (f ω u) (f ω (a j)) (f ω v)
    rw [abs_sub_comm (f ω (a j))] at this
    linarith
  have one : ∀ j ∈ Finset.range N, P.real (A j) ≤ C * (2 * δ) ^ 2 / (η / 2) ^ 4 :=
    fun j _ => hF (a j) (2 * δ) (η / 2) hh (by positivity) (by positivity)
  refine (measureReal_mono sub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum one).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have Nle : (N : ℝ) ≤ 2 * K / δ + 1 := by
    rw [hN, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  refine (mul_le_mul_of_nonneg_right Nle (by positivity)).trans_eq ?_
  field_simp
  ring

/-- Small fluctuations give tight moduli of continuity. -/
theorem tight_of_fluct [IsFiniteMeasure P] {f : ι → Ω → ℝ → ℝ} {h : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ i, Fluct P (f i) C (h i)) (hh : Tendsto h l (𝓝 0)) (K : ℝ) {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in l, P.real {ω | ∃ x ∈ Icc (-K) K, ∃ y ∈ Icc (-K) K,
      |x - y| ≤ δ ∧ η < |f i ω x - f i ω y|} ≤ ε := by
  set M := 64 * C * (2 * |K| + 1) / η ^ 4 with hM
  have M0 : 0 ≤ M := by positivity
  set δ := min 1 (ε / (M + 1)) with hδ
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ, δ0, (hh.eventually_le_const (show (0 : ℝ) < 2 * δ by positivity)).mono
    fun i hi => ?_⟩
  have Kabs : Icc (-K) K ⊆ Icc (-|K|) |K| :=
    Icc_subset_Icc (neg_le_neg (le_abs_self K)) (le_abs_self K)
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
    ((measureReal_modulus_le hC (hF i) (abs_nonneg K) δ0 hi hη).trans ?_)
  · rintro ω ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, Kabs hx, y, Kabs hy, hxy⟩
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : δ * (M + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have step : 64 * C * (2 * |K| + δ) * δ / η ^ 4 ≤ M * δ := by
    rw [hM, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) δ0.le
  nlinarith

/-- **Donsker's invariance principle** in `C(ℝ, ℝ)`, for independent identically distributed
steps with a fourth moment, on the whole line. -/
theorem donsker_continuous [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [l.IsCountablyGenerated] {ξ : ℤ → Ω → ℝ} {v c : ℝ} (h : IsStep P ξ v) (hc : 0 < c)
    {n : ι → ℝ} (hn : Tendsto n l atTop) {B : NNReal → Ω' → ℝ} (hB : StandardBM P' B)
    (Z : ι → Ω → C(ℝ, ℝ)) (hZ : ∀ i ω x, Z i ω x = scaledWalk ξ c (n i) ω x)
    (Z₀ : Ω' × Ω' → C(ℝ, ℝ)) (hZ₀ : ∀ ω x, Z₀ ω x = twoSided (√(c * v)) B ω x)
    (F : C(ℝ, ℝ) →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, F (Z i ω) ∂P) l (𝓝 (∫ ω, F (Z₀ ω) ∂(P'.prod P'))) := by
  have path : ∀ i, IsRandomPath (scaledWalk ξ c (n i)) := fun i =>
    isRandomPath_scaledWalk h c (n i)
  have path₀ := isRandomPath_twoSided hB (√(c * v))
  have fl := fluct_twoSided hB (√(c * v))
  have C0 : (0 : ℝ) ≤ 272 * (√(c * v)) ^ 4 * (gaussFour + 3) := by
    have : 0 ≤ gaussFour := integral_nonneg fun x => by positivity
    positivity
  have w0 := walkConst_nonneg P ξ v c
  have fli : ∀ i, Fluct P (scaledWalk ξ c (n i)) (walkConst P ξ v c) (c⁻¹ * (n i)⁻¹) :=
    fun i => fluct_scaledWalk h hc (n i)
  have hh : Tendsto (fun i => c⁻¹ * (n i)⁻¹) l (𝓝 0) := by
    simpa using hn.inv_tendsto_atTop.const_mul c⁻¹
  have mZ : ∀ i (_ : Unit) x, Measurable fun ω => Z i ω x := fun i _ x => by
    simpa only [hZ] using (path i).measurable x
  have mZ₀ : ∀ (_ : Unit) x, Measurable fun ω => Z₀ ω x := fun _ x => by
    simpa only [hZ₀] using path₀.measurable x
  have key := convLaw_of_fdd_of_modulus (l := l) (P := P) (P' := P'.prod P')
    (Z := fun i ω (_ : Unit) => Z i ω) (Z₀ := fun ω (_ : Unit) => Z₀ ω) mZ mZ₀ (fun s G => ?_)
    (fun K η ε hη hε => ?_) (F.compContinuous ⟨fun f => f (), continuous_apply ()⟩)
  · exact key
  · -- finitely many values, from the weighted norm
    have ev : Continuous fun (w : ℝ →ᵇ ℝ) (q : Unit × s) => (1 + |(q.2 : ℝ)|) * w q.2 :=
      continuous_pi fun q => continuous_const.mul
        (BoundedContinuousFunction.continuous_eval_const (x := (q.2 : ℝ)))
    have conv := donsker_brownian (P := P') h hc hn hB (G.compContinuous ⟨_, ev⟩)
    have back : ∀ (f : ℝ → ℝ) (x : ℝ), wdiv f x = f x / (1 + |x|) →
        (1 + |x|) * wdiv f x = f x := by
      intro f x e
      have w : (0 : ℝ) < 1 + |x| := by positivity
      rw [e, mul_div_cancel₀ _ w.ne']
    have e₀ : ∫ ω, G (fun q : Unit × s => Z₀ ω q.2) ∂(P'.prod P') =
        ∫ ω, G (fun q : Unit × s => (1 + |(q.2 : ℝ)|) *
          wdiv (twoSided (√(c * v)) B ω) q.2) ∂(P'.prod P') := by
      refine integral_congr_ae ?_
      filter_upwards [ae_wdiv_apply path₀ C0 fl] with ω hω
      refine congrArg G (funext fun q => ?_)
      rw [back _ _ (hω _), hZ₀]
    rw [e₀]
    refine conv.congr fun i => integral_congr_ae ?_
    filter_upwards [ae_wdiv_apply (path i) w0 (fli i)] with ω hω
    refine congrArg G (funext fun q => ?_)
    change (1 + |(q.2 : ℝ)|) * wdiv (scaledWalk ξ c (n i) ω) q.2 = _
    rw [back _ _ (hω _), hZ]
  · obtain ⟨δ, δ0, hδ⟩ := tight_of_fluct (l := l) w0 fli hh K hη hε
    refine ⟨δ, δ0, hδ.mono fun i hi => le_trans (measureReal_mono ?_ (measure_ne_top P _)) hi⟩
    rintro ω ⟨-, x, hx, y, hy, hxy, hb⟩
    simp only [hZ] at hb
    exact ⟨x, hx, y, hy, hxy, hb⟩

end FiniteRangeExclusion.Donsker
