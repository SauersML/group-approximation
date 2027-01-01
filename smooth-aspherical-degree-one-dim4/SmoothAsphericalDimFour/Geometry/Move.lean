/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Moving a compact set along a straight isotopy by a diffeomorphism

`lem:move` of the written proof, without flows.  Let `J₀`, `J₁` map a set `X` to `R^n`, and let the
velocity `J₁ - J₀` be a Lipschitz function of the point `J_t = (1 - t) J₀ + t J₁`, uniformly in `t`.
Then for every `ε > 0` there is a diffeomorphism `Δ` of `R^n` with `Δ (J₀ x)` within `ε` of `J₁ x`
(`exists_diffeo_move`).  `Δ` is a composition of maps `id + h • v` with `v` a smooth Lipschitz field:
the steps of the Euler method.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ContDiff NNReal Convolution

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

/-- A small smooth perturbation of the identity is a diffeomorphism. -/
theorem exists_diffeo_of_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : E → E} {K : ℝ≥0} (hK : K < 1) (hg : LipschitzWith K g)
    (hs : ContDiff ℝ ∞ g) :
    ∃ Φ : E ≃ₜ E, (∀ x, Φ x = x + g x) ∧ ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm := by
  have hK' : (0 : ℝ) < 1 - K := sub_pos.2 (by exact_mod_cast hK)
  have low : ∀ a b : E, (1 - K) * ‖a - b‖ ≤ ‖(a + g a) - (b + g b)‖ := by
    intro a b
    have h1 : ‖g a - g b‖ ≤ K * ‖a - b‖ := hg.norm_sub_le a b
    have h2 : ‖a - b‖ ≤ ‖(a + g a) - (b + g b)‖ + ‖g a - g b‖ := by
      have e : a - b = ((a + g a) - (b + g b)) - (g a - g b) := by abel
      exact (congrArg norm e).le.trans (norm_sub_le _ _)
    nlinarith
  have inj : Function.Injective fun x => x + g x := by
    intro a b h
    have h1 := low a b
    rw [show a + g a = b + g b from h, sub_self, norm_zero] at h1
    have h2 : ‖a - b‖ ≤ 0 := by
      by_contra hc
      exact absurd h1 (not_le.2 (mul_pos hK' (not_le.1 hc)))
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have surj : Function.Surjective fun x => x + g x := by
    intro z
    have hc : ContractingWith K fun x => z - g x := by
      refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_sub_left]
      exact hg.dist_le_mul a b
    refine ⟨hc.fixedPoint _, ?_⟩
    have h : z - g (hc.fixedPoint _) = hc.fixedPoint _ := hc.fixedPoint_isFixedPt
    change hc.fixedPoint _ + g (hc.fixedPoint _) = z
    exact eq_sub_iff_add_eq.1 h.symm
  set e : E ≃ E := Equiv.ofBijective _ ⟨inj, surj⟩ with he
  have hcont : Continuous fun x => x + g x := continuous_id.add hg.continuous
  have hinv : Continuous e.symm := by
    have hl : LipschitzWith (Real.toNNReal (1 - K)⁻¹) e.symm := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.coe_toNNReal _ (inv_nonneg.2 hK'.le), dist_eq_norm, dist_eq_norm,
        inv_mul_eq_div, le_div_iff₀ hK', mul_comm]
      have h := low (e.symm a) (e.symm b)
      have ha : e.symm a + g (e.symm a) = a := e.apply_symm_apply a
      have hb : e.symm b + g (e.symm b) = b := e.apply_symm_apply b
      rwa [ha, hb] at h
    exact hl.continuous
  let Φ : E ≃ₜ E := { e with continuous_toFun := hcont, continuous_invFun := hinv }
  have hΦ : ∀ x, Φ x = x + g x := fun _ => rfl
  have hsm : ContDiff ℝ ∞ Φ := contDiff_id.add hs
  have hd : ∀ x, ‖-fderiv ℝ g x‖ < 1 := fun x => by
    rw [norm_neg]
    exact (norm_fderiv_le_of_lipschitz ℝ hg).trans_lt (by exact_mod_cast hK)
  let u : E → (E →L[ℝ] E)ˣ := fun x => Units.oneSub (-fderiv ℝ g x) (hd x)
  refine ⟨Φ, hΦ, hsm, Φ.contDiff_symm (f₀' := fun x => ContinuousLinearEquiv.ofUnit (u x))
    (fun x => ?_) hsm⟩
  have h1 : HasFDerivAt (fun y => y + g y) (ContinuousLinearMap.id ℝ E + fderiv ℝ g x) x :=
    (hasFDerivAt_id x).add ((hs.differentiable (by simp)) x).hasFDerivAt
  refine h1.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  change v + fderiv ℝ g x v = v - (-fderiv ℝ g x) v
  simp

/-- Smoothing a Lipschitz field keeps the constant and moves it little. -/
theorem exists_smooth_near {n : ℕ} {V : (Fin n → ℝ) → (Fin n → ℝ)} {K : ℝ≥0}
    (hV : LipschitzWith K V) {r : ℝ} (hr : 0 < r) :
    ∃ v : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ ∞ v ∧ LipschitzWith K v ∧
      ∀ x, ‖v x - V x‖ ≤ K * r := by
  let φ : ContDiffBump (0 : Fin n → ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set v : (Fin n → ℝ) → (Fin n → ℝ) :=
    φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V with hv
  have hloc : LocallyIntegrable V volume := hV.continuous.locallyIntegrable
  have hsm : ContDiff ℝ ∞ v :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hloc
  have hex : ∀ x, Integrable (fun t => φ.normed volume t • V (x - t)) volume := fun x =>
    (φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.continuous_normed hloc x).integrable
  refine ⟨v, hsm, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_⟩
  · set g : (Fin n → ℝ) → (Fin n → ℝ) := fun z => V z - V (z + (y - x)) with hg
    have hgc : Continuous g :=
      hV.continuous.sub (hV.continuous.comp (continuous_id.add continuous_const))
    have hgb : ∀ z, dist (g z) 0 ≤ K * dist x y := fun z => by
      rw [dist_zero_right, hg]
      have h := hV.norm_sub_le z (z + (y - x))
      have e : z - (z + (y - x)) = x - y := by abel
      rwa [e, ← dist_eq_norm x y] at h
    have e : v x - v y = ∫ t, φ.normed volume t • g (x - t) := by
      rw [hv, convolution_def, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply]
      rw [← integral_sub (hex x) (hex y)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have e2 : x - t + (y - x) = y - t := by abel
      simp only [hg, smul_sub, e2]
    rw [dist_eq_norm (v x), e]
    refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (K * dist x y))
      (Filter.Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
      have := hgb (x - t)
      rwa [dist_zero_right] at this
    · rw [integral_mul_const, φ.integral_normed, one_mul]
  · have h := φ.dist_normed_convolution_le (μ := volume) (g := V) (x₀ := x)
      (ε := K * r) hV.continuous.aestronglyMeasurable fun z hz =>
        (hV.dist_le_mul z x).trans (mul_le_mul_of_nonneg_left (le_of_lt hz) K.2)
    rw [dist_eq_norm] at h
    exact h

/-- **Moving along a straight isotopy.** -/
theorem exists_diffeo_move {n : ℕ} {X : Type*} (J₀ J₁ : X → (Fin n → ℝ)) (K : ℝ≥0)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : X,
      ‖(J₁ x - J₀ x) - (J₁ y - J₀ y)‖ ≤
        K * ‖((1 - t) • J₀ x + t • J₁ x) - ((1 - t) • J₀ y + t • J₁ y)‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), ContDiff ℝ ∞ Δ ∧ ContDiff ℝ ∞ Δ.symm ∧
      ∀ x, ‖Δ (J₀ x) - J₁ x‖ ≤ ε := by
  classical
  -- the number of steps and the radius of the smoothing
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (K : ℝ) + 1)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set h : ℝ := 1 / N with hh
  have hhpos : 0 < h := one_div_pos.2 hNpos
  have hNh : (N : ℝ) * h = 1 := by
    rw [hh]
    field_simp
  have hhK : h * K < 1 := by
    rw [hh, one_div_mul_eq_div, div_lt_one hNpos]
    linarith [K.2]
  set r : ℝ := ε / (Real.exp K) with hr
  have hrpos : 0 < r := div_pos hε (Real.exp_pos _)
  -- the fields
  have field : ∀ k : ℕ, k < N → ∃ v : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ ∞ v ∧
      LipschitzWith K v ∧
        ∀ x, ‖v ((1 - k * h) • J₀ x + (k * h) • J₁ x) - (J₁ x - J₀ x)‖ ≤ K * r := by
    intro k hk
    have ht : (k : ℝ) * h ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hhpos.le, ?_⟩
      rw [← hNh]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hhpos.le
    set p : X → (Fin n → ℝ) := fun x => (1 - k * h) • J₀ x + (k * h) • J₁ x with hp
    have wd : ∀ x y, p x = p y → J₁ x - J₀ x = J₁ y - J₀ y := by
      intro x y e
      have h1 := hK _ ht x y
      change _ ≤ (K : ℝ) * ‖p x - p y‖ at h1
      rw [e, sub_self, norm_zero, mul_zero] at h1
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    set V₀ : (Fin n → ℝ) → (Fin n → ℝ) := fun z =>
      if hz : ∃ x, p x = z then J₁ hz.choose - J₀ hz.choose else 0 with hV₀
    have hV₀p : ∀ x, V₀ (p x) = J₁ x - J₀ x := fun x => by
      have hz : ∃ y, p y = p x := ⟨x, rfl⟩
      simp only [hV₀, dif_pos hz]
      exact wd _ _ hz.choose_spec
    have hL : LipschitzOnWith K V₀ (range p) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rw [hV₀p, hV₀p, dist_eq_norm, dist_eq_norm]
      exact hK _ ht x y
    obtain ⟨V, hV, hVeq⟩ := hL.extend_pi
    obtain ⟨v, hvs, hvL, hvn⟩ := exists_smooth_near hV hrpos
    refine ⟨v, hvs, hvL, fun x => ?_⟩
    have e : V (p x) = J₁ x - J₀ x := by
      rw [← hVeq (mem_range_self x), hV₀p]
    have := hvn (p x)
    rwa [e] at this
  -- the steps
  have steps : ∀ k ≤ N, ∃ Δ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), ContDiff ℝ ∞ Δ ∧ ContDiff ℝ ∞ Δ.symm ∧
      ∀ x, ‖Δ (J₀ x) - ((1 - k * h) • J₀ x + (k * h) • J₁ x)‖ ≤ ((1 + h * K) ^ k - 1) * r := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun x => ?_⟩
      simp
    | succ k ih =>
      intro hk
      obtain ⟨Δ, hΔ, hΔ', herr⟩ := ih (by omega)
      obtain ⟨v, hvs, hvL, hv⟩ := field k (by omega)
      have hg : LipschitzWith (Real.toNNReal h * K) fun z => h • v z := by
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        rw [dist_smul₀, Real.norm_of_nonneg hhpos.le, NNReal.coe_mul,
          Real.coe_toNNReal _ hhpos.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hvL.dist_le_mul a b) hhpos.le
      have hlt : Real.toNNReal h * K < 1 := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hhpos.le, NNReal.coe_one]
        exact hhK
      obtain ⟨Φ, hΦ, hΦs, hΦs'⟩ := exists_diffeo_of_small hlt hg (hvs.const_smul h)
      refine ⟨Δ.trans Φ, hΦs.comp hΔ, hΔ'.comp hΦs', fun x => ?_⟩
      set p := (1 - k * h) • J₀ x + (k * h) • J₁ x with hp
      have e1 : (1 - ((k + 1 : ℕ) : ℝ) * h) • J₀ x + (((k + 1 : ℕ) : ℝ) * h) • J₁ x
          = p + h • (J₁ x - J₀ x) := by
        rw [hp]
        push_cast
        module
      rw [e1]
      change ‖Φ (Δ (J₀ x)) - (p + h • (J₁ x - J₀ x))‖ ≤ _
      rw [hΦ]
      have e2 : Δ (J₀ x) + h • v (Δ (J₀ x)) - (p + h • (J₁ x - J₀ x))
          = (Δ (J₀ x) - p) + h • ((v (Δ (J₀ x)) - v p) + (v p - (J₁ x - J₀ x))) := by
        module
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hhpos.le]
      have h1 := herr x
      have h2 : ‖v (Δ (J₀ x)) - v p‖ ≤ K * ‖Δ (J₀ x) - p‖ := hvL.norm_sub_le _ _
      have h3 : ‖v p - (J₁ x - J₀ x)‖ ≤ K * r := hv x
      have h4 := (norm_add_le (v (Δ (J₀ x)) - v p) (v p - (J₁ x - J₀ x))).trans (add_le_add h2 h3)
      have h5 := mul_le_mul_of_nonneg_left h4 hhpos.le
      have h6 : 0 ≤ h * K := mul_nonneg hhpos.le K.2
      have h7 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + h * K by linarith)
      rw [pow_succ]
      nlinarith
  obtain ⟨Δ, hΔ, hΔ', herr⟩ := steps N le_rfl
  refine ⟨Δ, hΔ, hΔ', fun x => ?_⟩
  have h1 := herr x
  rw [hNh, sub_self, zero_smul, zero_add, one_smul] at h1
  have h2 : (1 + h * K) ^ N ≤ Real.exp K := by
    have h3 : 1 + h * K ≤ Real.exp (h * K) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have h4 : 0 ≤ 1 + h * K := by
      have : 0 ≤ h * K := mul_nonneg hhpos.le K.2
      linarith
    refine (pow_le_pow_left₀ h4 h3 N).trans_eq ?_
    rw [← Real.exp_nat_mul, ← mul_assoc, hNh, one_mul]
  have h5 : Real.exp K * r = ε := by
    rw [hr]
    field_simp
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_right h2 hrpos.le
  nlinarith

end SmoothAsphericalDimFour.Geometry
