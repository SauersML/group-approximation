/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Simplex.Centre
public import HyperbolicLatticeCouplings.Taut.Simplex.MinorBound
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The minors of the centre of mass

After two motions that take `y` and the centre `S ζ y` to 0, the equation for the critical point is
differentiated at 0. This gives the linear equation of `minorNorm_le_of_weights` for the derivative,
with `a γ = 1 + 2 log cosh d(S ζ y, ζ γ)`. Since the centre is the point where the sum is smallest,
these numbers are bounded by the distances of the points `ζ γ` from each other. The result is
`nonempty_centreMap`: the centre of mass has all the properties listed in `CentreMap`. It takes
Lemma 2 for the derivatives, `LemmaTwoForDerivatives`, as a hypothesis, which is proved in
`Minors.LemmaTwo`.
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace HyperbolicLatticeCouplings.Lib.Taut.Simplex

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {P : Pairing V W}
  {G Γ : Type*} [Group G] [Group Γ] {A : Motions P G} {i : Γ →* G}

/-! ### A bilinear form as an operator -/

/-- The operator `K` with `⟪K v, w⟫ = T v w`. -/
noncomputable def ofForm [FiniteDimensional ℝ V] (T : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V :=
  ∑ j, (T.flip (stdOrthonormalBasis ℝ V j)).smulRight (stdOrthonormalBasis ℝ V j)

theorem inner_ofForm [FiniteDimensional ℝ V] (T : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    ⟪ofForm T v, w⟫ = T v w := by
  have h1 : ofForm T v =
      ∑ j, T v (stdOrthonormalBasis ℝ V j) • stdOrthonormalBasis ℝ V j := by
    simp [ofForm]
  rw [h1, sum_inner]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr' w, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, map_smul, smul_eq_mul, mul_comm]

/-! ### The derivative of the weights -/

/-- The derivative of a translate of `cutoff`, read at the centre, is bounded. -/
theorem exists_bound_fderiv_cutoff (A : Motions P G) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h : G, ‖fderiv ℝ (fun y => cutoff P M (A.act h y)) 0‖ ≤ L := by
  have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    (hst.continuous_deriv le_rfl).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hM⟩)
  refine ⟨C * (2 * M), mul_nonneg hC0 (by linarith), fun h => ?_⟩
  set q := A.act h⁻¹ 0 with hq
  have hqb : q ∈ ball (0 : V) 1 := A.act_mem _ zero_mem_ball'
  have hu0 := P.coshSq_pos zero_mem_ball' hqb
  set u₀ := P.coshSq 0 q with hu
  -- the weight in terms of the distance from `q`
  have heq : (fun y => cutoff P M (A.act h y)) =ᶠ[𝓝 0]
      Real.smoothTransition ∘ fun y => M - P.coshSq y q := by
    filter_upwards [isOpen_ball.mem_nhds zero_mem_ball'] with y hy
    have h1 := A.coshSq_act h y hy q hqb
    rw [hq, A.act_act_inv h zero_mem_ball'] at h1
    rw [cutoff, Function.comp_apply, h1, hq]
  set T := fderiv ℝ (fun y => P.coshSq y q) 0 with hT
  have hTd : HasFDerivAt (fun y => M - P.coshSq y q) (-T) 0 :=
    (((P.contDiffAt_coshSq_left zero_mem_ball' hqb).differentiableAt (by simp)).hasFDerivAt).const_sub M
  have hder : HasFDerivAt (Real.smoothTransition ∘ fun y => M - P.coshSq y q)
      (deriv Real.smoothTransition (M - u₀) • -T) 0 :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.smoothTransition) (f := fun y => M - P.coshSq y q) 0
      (hst.differentiable one_ne_zero (M - u₀)).hasDerivAt hTd
  have hTn : ‖T‖ ≤ 2 * u₀ := by
    refine T.opNorm_le_bound (by linarith) fun v => ?_
    rw [hT, P.fderiv_coshSq_zero hqb v, norm_neg, norm_mul, Real.norm_of_nonneg (by linarith),
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact (abs_real_inner_le_norm q v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (mem_ball_zero_iff.1 hqb).le)
  rw [heq.fderiv_eq, hder.fderiv, norm_smul, norm_neg]
  rcases le_or_gt u₀ M with hle | hgt
  · exact mul_le_mul (hC _ ⟨by linarith, by linarith⟩) (hTn.trans (by linarith)) (norm_nonneg _) hC0
  · have h0 : deriv Real.smoothTransition (M - u₀) = 0 := by
      have h1 : Real.smoothTransition =ᶠ[𝓝 (M - u₀)] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds (show M - u₀ ∈ Iio (0 : ℝ) by
          rw [mem_Iio]; linarith)] with x hx
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
      rw [h1.deriv_eq, deriv_const]
    rw [h0, norm_zero, zero_mul]
    exact mul_nonneg hC0 (by linarith)

section Lattice

variable [FiniteDimensional ℝ V] {M : ℝ} {p : ℕ}
  (hΓ : IsCocompactLattice A i) (hM : ∀ y ∈ ball (0 : V) 1, ∃ γ, weight A i M γ y = 1)

include hΓ hM

/-- (3.6): the distances from the centre are bounded by the distances of the points. -/
theorem logCosh_centre_le (hp : p ≠ 0) {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1) {y : V}
    (hy : y ∈ ball (0 : V) 1) {I : Finset Γ} (hI : ∀ γ, γ ∉ I → weight A i M γ y = 0) {γ : Γ}
    (hγ : γ ∈ I) :
    P.logCosh (centre A i M p ζ y) (ζ γ) ≤
      2 * ∑ γ ∈ I, ∑ γ' ∈ I, P.logCosh (ζ γ) (ζ γ') + 1 := by
  set x := centre A i M p ζ y with hx
  have hxb : x ∈ ball (0 : V) 1 := (isCentre_centre hΓ hM hp hζ hy).1
  have hnn : ∀ a b, 0 ≤ P.logCosh (ζ a) (ζ b) := fun a b => P.logCosh_nonneg (hζ a) (hζ b)
  have hle : ∀ a ∈ I, ∀ b ∈ I, P.logCosh (ζ a) (ζ b) ≤
      ∑ γ ∈ I, ∑ γ' ∈ I, P.logCosh (ζ γ) (ζ γ') := fun a ha b hb =>
    (Finset.single_le_sum (f := fun b => P.logCosh (ζ a) (ζ b)) (fun b _ => hnn a b) hb).trans
      (Finset.single_le_sum (f := fun a => ∑ γ' ∈ I, P.logCosh (ζ a) (ζ γ'))
        (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) ha)
  obtain ⟨γ₀, hγ₀⟩ := hM y hy
  have hγ₀I : γ₀ ∈ I := by
    by_contra h
    rw [hI γ₀ h] at hγ₀
    exact zero_ne_one hγ₀
  have hmin := energy_centre_le hΓ hM hp hζ hy hI (hζ γ₀)
  have hex : ∃ b ∈ I, P.profile x (ζ b) ≤ P.profile (ζ γ₀) (ζ b) := by
    by_contra hcon
    push Not at hcon
    refine absurd hmin (not_le.2 ?_)
    refine Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hcon b hb).le
      (pow_nonneg (weight_nonneg A i M b y) p)) ⟨γ₀, hγ₀I, ?_⟩
    refine mul_lt_mul_of_pos_left (hcon γ₀ hγ₀I) ?_
    change 0 < weight A i M γ₀ y ^ p
    rw [hγ₀, one_pow]
    exact one_pos
  obtain ⟨b, hb, hbp⟩ := hex
  have h1 := P.logCosh_le_of_profile_le hxb (hζ b) (hζ γ₀) (hζ b) hbp
  have h2 := A.logCosh_le hxb (hζ b) (hζ γ)
  linarith [hle γ₀ hγ₀I b hb, hle b hb γ hγ]

/-- (3.2): the equation for the derivative of the centre, read at the centre of the ball. -/
theorem stiffness_centredDeriv (hp : p ≠ 0) {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1) {r : ℝ}
    (hr : r < 1) {I : Finset Γ} (hI : ∀ y : V, ‖y‖ ≤ r → ∀ γ, γ ∉ I → weight A i M γ y = 0)
    {y₀ : V} (hy₀ : ‖y₀‖ < r) {g k : G} (hg : A.act g y₀ = 0)
    (hk : A.act k (centre A i M p ζ y₀) = 0) (v w : V) :
    stiffness P I (fun γ => weight A i M γ y₀ ^ p) (fun γ => A.act k (ζ γ))
        (centredDeriv A (centre A i M p ζ) g k v) w =
      ∑ γ ∈ I, (p * weight A i M γ y₀ ^ (p - 1) *
          fderiv ℝ (fun y => weight A i M γ (A.act g⁻¹ y)) 0 v) *
        ((1 + 2 * P.logCosh 0 (A.act k (ζ γ))) * ⟪A.act k (ζ γ), w⟫) := by
  have hy₀b : y₀ ∈ ball (0 : V) 1 := mem_ball_zero_iff.2 (hy₀.trans hr)
  have hg0 : A.act g⁻¹ 0 = y₀ := by rw [← hg, A.act_inv_act g hy₀b]
  have hz : ∀ γ, A.act k (ζ γ) ∈ ball (0 : V) 1 := fun γ => A.act_mem k (hζ γ)
  have hxb := (isCentre_centre hΓ hM hp hζ hy₀b).1
  set Q := A.act k ∘ centre A i M p ζ ∘ A.act g⁻¹ with hQ
  have hQ0 : Q 0 = 0 := by rw [hQ, Function.comp_apply, Function.comp_apply, hg0, hk]
  set D := centredDeriv A (centre A i M p ζ) g k with hD
  have hQd : HasFDerivAt Q D 0 := by
    have h1 : ContDiffAt ℝ ∞ (A.act g⁻¹) 0 := A.contDiffAt_act _ zero_mem_ball'
    have h2 : ContDiffAt ℝ ∞ (centre A i M p ζ) (A.act g⁻¹ 0) := by
      rw [hg0]
      exact contDiffAt_centre hΓ hM hp hζ hy₀b
    have h3 : ContDiffAt ℝ ∞ (A.act k) ((centre A i M p ζ ∘ A.act g⁻¹) 0) := by
      rw [Function.comp_apply, hg0]
      exact A.contDiffAt_act k hxb
    exact ((h3.comp (0 : V) (h2.comp (0 : V) h1)).differentiableAt (by simp)).hasFDerivAt
  -- the weights, read at the centre
  set ψ : Γ → V → ℝ := fun γ y => weight A i M γ (A.act g⁻¹ y) with hψ
  have hψ0 : ∀ γ, ψ γ 0 = weight A i M γ y₀ := fun γ => by
    simp only [hψ, hg0]
  have hψd : ∀ γ, HasFDerivAt (ψ γ) (fderiv ℝ (ψ γ) 0) 0 := fun γ => by
    have h1 : ContDiffAt ℝ ∞ (weight A i M γ) (A.act g⁻¹ 0) :=
      contDiffAt_weight A i M γ (A.act_mem _ zero_mem_ball')
    exact ((h1.comp (0 : V) (A.contDiffAt_act g⁻¹ zero_mem_ball')).differentiableAt
      (by simp)).hasFDerivAt
  -- near 0 the point `Q y` is critical
  have hcrit : (fun _ : V => (0 : ℝ)) =ᶠ[𝓝 0] fun y => ∑ γ ∈ I, ψ γ y ^ p *
      fderiv ℝ (fun x => P.profile x (A.act k (ζ γ))) (Q y) w := by
    have h1 : ∀ᶠ y in 𝓝 (0 : V), A.act g⁻¹ y ∈ ball (0 : V) r := by
      refine (A.contDiffAt_act g⁻¹ zero_mem_ball').continuousAt.eventually_mem
        (isOpen_ball.mem_nhds ?_)
      rw [hg0]
      exact mem_ball_zero_iff.2 hy₀
    filter_upwards [h1] with y hy
    have hy' := mem_ball_zero_iff.1 hy
    have hc := isCentre_centre hΓ hM hp hζ (mem_ball_zero_iff.2 (hy'.trans hr))
    have h2 := force_act_eq_zero A (fun γ _ => hζ γ) k hc.1 (hc.2 I (hI _ hy'.le))
    have h3 := congrArg (fun T : V →L[ℝ] ℝ => T w) h2
    simp only [_root_.zero_apply] at h3
    rw [← h3, force_apply]
    rfl
  -- the derivative of the sum
  have hsum : HasFDerivAt (fun y => ∑ γ ∈ I, ψ γ y ^ p *
      fderiv ℝ (fun x => P.profile x (A.act k (ζ γ))) (Q y) w)
      (∑ γ ∈ I, (ψ γ 0 ^ p • ((P.second (A.act k (ζ γ))).comp D).flip w +
        fderiv ℝ (fun x => P.profile x (A.act k (ζ γ))) (Q 0) w •
          ((p • ψ γ 0 ^ (p - 1)) • fderiv ℝ (ψ γ) 0))) 0 := by
    refine HasFDerivAt.fun_sum fun γ _ => ?_
    have h1 : HasFDerivAt (fun x => fderiv ℝ (fun x => P.profile x (A.act k (ζ γ))) x)
        (P.second (A.act k (ζ γ))) (Q 0) := by
      rw [hQ0]
      exact P.hasFDerivAt_fderiv_profile (hz γ)
    have h2 := (h1.comp (0 : V) hQd).clm_apply (hasFDerivAt_const w (0 : V))
    rw [ContinuousLinearMap.comp_zero, zero_add] at h2
    exact ((hψd γ).pow p).mul h2
  have h0 := (hsum.congr_of_eventuallyEq hcrit).unique (hasFDerivAt_const (0 : ℝ) (0 : V))
  have h4 := congrArg (fun T : V →L[ℝ] ℝ => T v) h0
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, _root_.zero_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, nsmul_eq_mul,
    hQ0, hψ0] at h4
  rw [Finset.sum_add_distrib] at h4
  rw [stiffness_apply, eq_neg_of_add_eq_zero_left h4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [P.fderiv_profile_zero (hz γ) w]
  ring

/-- (3.5): the minors of the centre of mass. -/
theorem centre_minors (hL2 : LemmaTwoForDerivatives V V) (hM0 : 0 ≤ M) (N : ℕ) {r : ℝ}
    (hr : r < 1) :
    ∃ (E : Finset Γ) (C : ℝ), 0 ≤ C ∧
      ∀ ζ : Γ → V, (∀ γ, ζ γ ∈ ball (0 : V) 1) → ∀ y : V, ‖y‖ ≤ r →
        ∀ g k : G, A.act g y = 0 → A.act k (centre A i M (N + 2) ζ y) = 0 →
          ∀ j, 1 ≤ j → j ≤ N →
            minorNorm j (centredDeriv A (centre A i M (N + 2) ζ) g k) ≤
              C * (1 + ∑ γ ∈ E, ∑ γ' ∈ E, P.logCosh (ζ γ) (ζ γ')) := by
  obtain ⟨r', hrr', hr'⟩ := exists_between hr
  obtain ⟨I, hI⟩ := hΓ.exists_support M hr'
  obtain ⟨L, hL0, hL⟩ := exists_bound_fderiv_cutoff A hM0
  refine ⟨I, ((1 + 2 * ((N + 2 : ℕ) * L)) * 2 * (1 + 2 * Fintype.card I)) ^ (N + 2) * 4,
    by positivity, fun ζ hζ y hy g k hg hk j hj hjN => ?_⟩
  have hp : N + 2 ≠ 0 := by omega
  have hyb : y ∈ ball (0 : V) 1 := mem_ball_zero_iff.2 (hy.trans_lt hr)
  have hIy := hI y (hy.trans hrr'.le)
  have hxb := (isCentre_centre hΓ hM hp hζ hyb).1
  have hz : ∀ γ, A.act k (ζ γ) ∈ ball (0 : V) 1 := fun γ => A.act_mem k (hζ γ)
  set T := ∑ γ ∈ I, ∑ γ' ∈ I, P.logCosh (ζ γ) (ζ γ') with hT
  obtain ⟨γ₀, hγ₀⟩ := hM y hyb
  have hγ₀I : γ₀ ∈ I := by
    by_contra h
    rw [hIy γ₀ h] at hγ₀
    exact zero_ne_one hγ₀
  have ha0 : ∀ γ : I, 0 ≤ P.logCosh 0 (A.act k (ζ γ)) := fun γ =>
    P.logCosh_nonneg zero_mem_ball' (hz γ)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    P.logCosh_nonneg (hζ a) (hζ b)
  have haR : ∀ γ : I, 1 + 2 * P.logCosh 0 (A.act k (ζ γ)) ≤ 4 * (1 + T) := fun γ => by
    have h1 := logCosh_centre_le hΓ hM hp hζ hyb hIy γ.2
    rw [← A.logCosh_act k hxb (hζ γ), hk] at h1
    linarith
  set S := stiffness P I (fun γ => weight A i M γ y ^ (N + 2)) (fun γ => A.act k (ζ γ)) with hS
  have hmain := minorNorm_le_of_weights (V := V) hL2 (ι := I) (q := N) (j := j) hj (by omega)
    (φ := fun γ : I => weight A i M γ y) (a := fun γ : I => 1 + 2 * P.logCosh 0 (A.act k (ζ γ)))
    (z := fun γ : I => A.act k (ζ γ))
    (β := fun γ : I => fderiv ℝ (fun y => weight A i M γ (A.act g⁻¹ y)) 0)
    (K := ofForm S) (D := centredDeriv A (centre A i M (N + 2) ζ) g k) (L := L)
    (R := 4 * (1 + T))
    (fun γ => weight_nonneg A i M γ y) (fun γ => weight_le_one A i M γ y) ?_
    (fun γ => by linarith [ha0 γ]) haR (fun γ => (mem_ball_zero_iff.1 (hz γ)).le) hL0 ?_ ?_ ?_
  · calc minorNorm j (centredDeriv A (centre A i M (N + 2) ζ) g k) ≤ _ := hmain
      _ = _ := by ring
  · -- some weight is 1
    have h1 := Finset.single_le_sum (f := fun γ : I => weight A i M γ y ^ (N + 2))
      (fun γ _ => pow_nonneg (weight_nonneg A i M γ y) _) (Finset.mem_univ (⟨γ₀, hγ₀I⟩ : I))
    simp only [hγ₀, one_pow] at h1
    exact h1
  · -- the derivatives of the weights
    intro γ
    have heq : (fun y => weight A i M γ (A.act g⁻¹ y)) =ᶠ[𝓝 0]
        fun y => cutoff P M (A.act ((i γ)⁻¹ * g⁻¹) y) := by
      filter_upwards [isOpen_ball.mem_nhds zero_mem_ball'] with y' hy'
      rw [weight, A.mul_act _ _ y' hy']
    rw [heq.fderiv_eq]
    exact hL _
  · -- the second derivatives
    intro v
    rw [inner_ofForm, hS, stiffness_apply]
    rw [Finset.sum_coe_sort I fun γ => weight A i M γ y ^ (N + 2) *
      ((1 + 2 * P.logCosh 0 (A.act k (ζ γ))) * (‖v‖ ^ 2 - ⟪A.act k (ζ γ), v⟫ ^ 2) +
        2 * ⟪A.act k (ζ γ), v⟫ ^ 2)]
    exact Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (P.le_second_profile (hz γ) v)
      (pow_nonneg (weight_nonneg A i M γ y) _)
  · -- the equation for the derivative
    intro v w
    rw [inner_ofForm, hS, stiffness_centredDeriv hΓ hM hp hζ hr' hI (hy.trans_lt hrr') hg hk v w]
    exact (Finset.sum_coe_sort I fun γ => ((N + 2 : ℕ) * weight A i M γ y ^ (N + 1) *
      fderiv ℝ (fun y => weight A i M γ (A.act g⁻¹ y)) 0 v) *
        ((1 + 2 * P.logCosh 0 (A.act k (ζ γ))) * ⟪A.act k (ζ γ), w⟫)).symm

end Lattice

/-- The centre of mass has all the properties that are listed in `CentreMap`. -/
theorem nonempty_centreMap [FiniteDimensional ℝ V] (hL2 : LemmaTwoForDerivatives V V)
    (hΓ : IsCocompactLattice A i) (N : ℕ) : Nonempty (CentreMap A i N) := by
  obtain ⟨M, hM0, hM⟩ := hΓ.exists_weight_eq_one
  have hp : N + 2 ≠ 0 := by omega
  exact ⟨{
    S := centre A i M (N + 2)
    mapsTo := fun ζ hζ y hy => (isCentre_centre hΓ hM hp hζ hy).1
    smooth := fun ζ hζ y hy => (contDiffAt_centre hΓ hM hp hζ hy).contDiffWithinAt
    continuous := continuousOn_centre hΓ hM hp
    equivariant := fun ζ hζ g h y hy => centre_act hΓ hM hp hζ g h hy
    minors := fun r hr => centre_minors hΓ hM hL2 hM0 N hr }⟩

end HyperbolicLatticeCouplings.Lib.Taut.Simplex
