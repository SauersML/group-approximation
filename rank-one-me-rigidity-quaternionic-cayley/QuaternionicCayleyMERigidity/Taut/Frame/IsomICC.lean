/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.ICC
public import QuaternionicCayleyMERigidity.Taut.Frame.IsomBoundary
public import QuaternionicCayleyMERigidity.Taut.Frame.IsomLattice
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The isometry group of hyperbolic space is strongly ICC

For `n ≥ 2` the only probability measure on the isometry group of `Hyp K n` that is invariant under
conjugation is the point mass at `1` (`stronglyICC_isom`), and the same holds for invariance under a
torsion-free cocompact lattice (`stronglyICC_isomHom`). This follows from the action on the boundary
with `Couplings.stronglyICC_id_of_dynamics`. What has to be shown:

* The action is faithful. If `g` fixes every boundary point, let `z = g 0` and `d = dist 0 z`. Then
  `g` adds the same constant to a Busemann function at each place, so `z` and `g z` are the points at
  the distances `d` and `2 d` on one ray, to `ζ` say. For `ξ` orthogonal to `ζ` the Busemann functions
  give `cosh (2 d) = cosh d ^ 2`. So `d = 0`.
* A boost along the line from `-ζ` to `ζ` fixes these two points, and its powers move all other
  boundary points to `ζ`.
* Some isometry fixes `-ζ` and moves `ζ`: a boost in an orthogonal direction doesn't carry opposite
  points to opposite points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

theorem exists_hdot_eq_zero (hn : 2 ≤ n) (ζ : V K n) : ∃ ξ : Bdry K n, hdot ζ ξ = 0 := by
  have hK : 0 < Module.finrank ℝ K := Module.finrank_pos
  have h1 : Module.finrank ℝ K < Module.finrank ℝ (V K n) := by
    rw [finrank_V]
    nlinarith
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (hdotL ζ : V K n →ₗ[ℝ] K)) h1)
  have hu' : hdot ζ u = 0 := by
    have h2 : (hdotL ζ : V K n →ₗ[ℝ] K) u = 0 := LinearMap.mem_ker.1 hu
    rw [← hdotL_apply]
    exact h2
  refine ⟨Bdry.mk (‖u‖⁻¹ • u) ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
  · rw [Bdry.val_mk, hdot_smul_right, hu', smul_zero]

/-! ### The action on the boundary is faithful -/

/-- The Busemann function of `ζ` has its least value on a sphere at the point on the ray to `ζ`. -/
theorem eq_geo_of_buse {ζ : Bdry K n} {w : Hyp K n} (h : buse ζ w = -dist 0 w) :
    w = geo ζ (dist 0 w) := by
  haveI := ζ.nontrivial
  obtain ⟨η, hη⟩ := exists_geo w
  rcases (dist_nonneg (x := (0 : Hyp K n)) (y := w)).eq_or_lt with h0 | h0
  · rw [← h0, geo_zero]
    exact (dist_eq_zero.1 h0.symm).symm
  have h1 : Real.exp (buse ζ (geo η (dist 0 w))) = Real.exp (-dist 0 w) := by rw [hη, h]
  rw [exp_buse, ch_geo, val_geo, hdot_smul_right, ← Real.cosh_sub_sinh] at h1
  have h2 : ζ = η := by
    refine Bdry.eq_of_norm_one_sub_le (tanh_pos_of_pos h0) (le_of_eq ?_)
    refine mul_right_cancel₀ (Real.cosh_pos (dist 0 w)).ne' (h1.trans ?_)
    rw [sub_mul, one_mul, tanh_mul_cosh]
  rw [h2, hη]

theorem eq_one_of_forall_smul_eq (hn : 2 ≤ n) (g : Hyp K n ≃ᵢ Hyp K n)
    (hg : ∀ ξ : Bdry K n, g • ξ = ξ) : g = 1 := by
  obtain ⟨ξ₀, -⟩ := exists_hdot_eq_zero (K := K) hn 0
  haveI := ξ₀.nontrivial
  have h1 : ∀ (ξ : Bdry K n) (y : Hyp K n), buse ξ (g y) = buse ξ y + buse ξ (g 0) := fun ξ y => by
    have h := buse_isom_smul g ξ y
    rwa [hg] at h
  -- the points `g 0` and `g (g 0)` are on one ray from the centre
  obtain ⟨ζ, hζ⟩ := exists_buse_sub_eq (0 : Hyp K n) (g 0)
  rw [buse_zero, zero_sub] at hζ
  have hz : buse ζ (g 0) = -dist 0 (g 0) := by linarith
  have hz2 : buse ζ (g (g 0)) = -(2 * dist 0 (g 0)) := by
    rw [h1 ζ (g 0), hz]
    ring
  have hd2 : dist 0 (g (g 0)) = 2 * dist 0 (g 0) := by
    refine le_antisymm ?_ ?_
    · calc dist 0 (g (g 0)) ≤ dist 0 (g 0) + dist (g 0) (g (g 0)) := dist_triangle _ _ _
        _ = 2 * dist 0 (g 0) := by rw [g.dist_eq, two_mul]
    · have h := (abs_le.1 (abs_buse_le ζ (g (g 0)))).1
      rw [hz2] at h
      linarith
  have e1 : g 0 = geo ζ (dist 0 (g 0)) := eq_geo_of_buse hz
  have e2 : g (g 0) = geo ζ (2 * dist 0 (g 0)) := by
    rw [← hd2]
    exact eq_geo_of_buse (by rw [hz2, hd2])
  -- a direction orthogonal to the ray
  obtain ⟨ξ, hξ⟩ := exists_hdot_eq_zero hn (ζ : V K n)
  have hξ' : hdot (ξ : V K n) ζ = 0 := by rw [← star_hdot, hξ, star_zero]
  have hb : ∀ a : ℝ, Real.exp (buse ξ (geo ζ a)) = Real.cosh a := fun a => by
    rw [exp_buse, ch_geo, val_geo, hdot_smul_right, hξ', smul_zero, sub_zero, norm_one, one_mul]
  have h3 : Real.cosh (2 * dist 0 (g 0)) = Real.cosh (dist 0 (g 0)) ^ 2 := by
    rw [← hb, ← hb, ← e2, ← e1, h1 ξ (g 0), Real.exp_add, sq]
  have h4 : dist 0 (g 0) = 0 := by
    have h5 := Real.cosh_two_mul (dist 0 (g 0))
    have h6 : Real.sinh (dist 0 (g 0)) ^ 2 = 0 := by linarith
    exact Real.sinh_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h6)
  have h7 : g 0 = 0 := (dist_eq_zero.1 h4).symm
  refine IsometryEquiv.ext fun y => ?_
  obtain ⟨η, hη⟩ := exists_buse_sub_eq (g y) y
  rw [h1, h7, buse_zero, add_zero, sub_self] at hη
  exact dist_eq_zero.1 hη.symm

/-! ### A contracting element -/

/-- The boost along the ray to `ζ` fixes `ζ`. -/
theorem boost_geo_smul (ζ : Bdry K n) : boost (geo ζ 1) • ζ = ζ := by
  have hc := Real.cosh_pos 1
  have ht := tanh_pos_of_pos one_pos
  have h1 := norm_one_sub_hdot_frac (boost (geo ζ 1)) ζ.norm_eq.le (norm_zero.le.trans zero_le_one)
  have h2 : frac (boost (geo ζ 1)) 0 = Real.tanh 1 • (ζ : V K n) := by
    have h := congrArg Hyp.val (boost_smul_zero (geo ζ 1))
    rwa [Hyp.val_smul, Hyp.val_zero, val_geo] at h
  have h3 : ‖den (boost (geo ζ 1)) (ζ : V K n)‖ = Real.cosh 1 * (1 + Real.tanh 1) := by
    have h : (1 : K) + Real.tanh 1 • (1 : K) = (1 + Real.tanh 1) • (1 : K) := by
      rw [add_smul, one_smul]
    rw [den_boost, ch_geo, val_geo, hdot_smul_left, hdot_self, ζ.norm_eq, one_pow, one_smul, h,
      norm_smul, norm_smul, norm_one, mul_one, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (by linarith)]
  have h4 : ‖den (boost (geo ζ 1)) (0 : V K n)‖ = Real.cosh 1 := by
    rw [den_boost, ch_geo, hdot_zero_right, add_zero, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg hc.le]
  rw [h2, h3, h4, hdot_smul_right, hdot_zero_right, sub_zero, norm_one] at h1
  refine Bdry.eq_of_norm_one_sub_le ht (le_of_eq ?_)
  rw [Bdry.val_smul]
  have h5 : Real.cosh 1 ^ 2 * (1 - Real.tanh 1 ^ 2) = 1 := by
    have h := tanh_mul_cosh 1
    have h' := Real.cosh_sq 1
    rw [← h] at h'
    linear_combination h'
  have h6 : Real.cosh 1 ^ 2 * (1 + Real.tanh 1) ≠ 0 :=
    (mul_pos (pow_pos hc 2) (by linarith)).ne'
  refine mul_left_cancel₀ h6 ?_
  linear_combination h1 - h5

theorem boost_geo_neg (ζ : Bdry K n) (a : ℝ) : boost (geo (-ζ) a) = (boost (geo ζ a))⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have h : (geo (-ζ) a : V K n) = -(geo ζ a : V K n) := by
    rw [val_geo, val_geo, Bdry.val_neg, smul_neg]
  exact (boost_mulVec _ _).trans ((congrArg (fun x => boostCol x (Pi.single i 1)) h).trans
    (boost_inv_mulVec _ _).symm)

theorem boost_geo_smul_neg (ζ : Bdry K n) : boost (geo ζ 1) • (-ζ) = -ζ := by
  have h := boost_geo_smul (-ζ)
  rw [boost_geo_neg, inv_smul_eq_iff] at h
  exact h.symm

/-- The boost along the ray to `ζ` moves every boundary point except `-ζ` to `ζ` in the limit. -/
theorem tendsto_boost_pow (ζ : Bdry K n) {ω : Bdry K n} (hω : ω ≠ -ζ) :
    Tendsto (fun k : ℕ => (IsometryEquiv.constSMul (boost (geo ζ 1)) : Hyp K n ≃ᵢ Hyp K n) ^ k • ω)
      atTop (𝓝 ζ) := by
  let a : hypGroup K n := boost (geo ζ 1)
  let T : Hyp K n ≃ᵢ Hyp K n := IsometryEquiv.constSMul a
  let P : Bdry K n → ℝ := fun ω => ‖1 - hdot (ζ : V K n) ω‖
  let Q : Bdry K n → ℝ := fun ω => ‖1 - hdot ((-ζ : Bdry K n) : V K n) ω‖
  let A : ℝ := ‖den a (ζ : V K n)‖
  let B : ℝ := ‖den a ((-ζ : Bdry K n) : V K n)‖
  have hAB : B < A ∧ 0 < B := by
    have hc := Real.cosh_pos 1
    have ht := tanh_pos_of_pos one_pos
    have ht1 := (abs_lt.1 (Real.abs_tanh_lt_one 1)).2
    have hA : A = Real.cosh 1 * (1 + Real.tanh 1) := by
      have h : (1 : K) + Real.tanh 1 • (1 : K) = (1 + Real.tanh 1) • (1 : K) := by
        rw [add_smul, one_smul]
      change ‖den (boost (geo ζ 1)) (ζ : V K n)‖ = _
      rw [den_boost, ch_geo, val_geo, hdot_smul_left, hdot_self, ζ.norm_eq, one_pow, one_smul, h,
        norm_smul, norm_smul, norm_one, mul_one, Real.norm_of_nonneg hc.le,
        Real.norm_of_nonneg (by linarith)]
    have hB : B = Real.cosh 1 * (1 - Real.tanh 1) := by
      have h : (1 : K) + -(Real.tanh 1 • (1 : K)) = (1 - Real.tanh 1) • (1 : K) := by
        rw [sub_smul, one_smul, sub_eq_add_neg]
      change ‖den (boost (geo ζ 1)) ((-ζ : Bdry K n) : V K n)‖ = _
      rw [den_boost, ch_geo, val_geo, Bdry.val_neg, hdot_neg_right, hdot_smul_left, hdot_self,
        ζ.norm_eq, one_pow, one_smul, h, norm_smul, norm_smul, norm_one, mul_one,
        Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (by linarith)]
    rw [hA, hB]
    exact ⟨mul_lt_mul_of_pos_left (by linarith) hc, mul_pos hc (by linarith)⟩
  obtain ⟨hBA, hB0⟩ := hAB
  have hA0 : 0 < A := hB0.trans hBA
  have haζ : a • ζ = ζ := boost_geo_smul ζ
  have haζ' : a • (-ζ) = -ζ := boost_geo_smul_neg ζ
  -- how the two numbers change under one step
  have step : ∀ ω : Bdry K n, ∃ d : ℝ, 0 < d ∧ A * P (a • ω) * d = P ω ∧ B * Q (a • ω) * d = Q ω := by
    intro ω
    refine ⟨‖den a (ω : V K n)‖, norm_pos_iff.2 (den_ne_zero a ω.norm_eq.le), ?_, ?_⟩
    · have h := norm_one_sub_hdot_frac a ζ.norm_eq.le ω.norm_eq.le
      rw [← Bdry.val_smul, ← Bdry.val_smul, haζ] at h
      exact h
    · have h := norm_one_sub_hdot_frac a (-ζ).norm_eq.le ω.norm_eq.le
      rw [← Bdry.val_smul, ← Bdry.val_smul, haζ'] at h
      exact h
  have hpow : ∀ k : ℕ, P (T ^ k • ω) * Q ω * A ^ k = Q (T ^ k • ω) * P ω * B ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero, one_smul]
      ring
    | succ k ih =>
      have h1 : T ^ (k + 1) • ω = a • (T ^ k • ω) := by
        rw [pow_succ', mul_smul]
        exact constSMul_smul a _
      obtain ⟨d, hd, hP, hQ⟩ := step (T ^ k • ω)
      rw [h1]
      refine mul_right_cancel₀ hd.ne' ?_
      rw [← hP, ← hQ] at ih
      linear_combination ih
  have hle : ∀ ξ η : Bdry K n, ‖1 - hdot (ξ : V K n) η‖ ≤ 2 := fun ξ η => by
    have h1 := norm_one_sub_le (hdot (ξ : V K n) η)
    have h2 := norm_hdot_le (ξ : V K n) η
    rw [ξ.norm_eq, η.norm_eq, one_mul] at h2
    linarith
  have hQ0 : 0 < Q ω := by
    refine norm_pos_iff.2 fun h => hω ?_
    refine (Bdry.eq_of_norm_one_sub_le (ξ := -ζ) (η := ω) one_pos ?_).symm
    rw [one_smul, h, norm_zero, sub_self]
  have hlim : Tendsto (fun k : ℕ => P (T ^ k • ω)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (B / A) ^ k * (4 / Q ω)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hB0 hA0).le
        ((div_lt_one hA0).2 hBA)).mul_const (4 / Q ω)
      rwa [zero_mul] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h1
    have h2 := hpow k
    have h3 : Q (T ^ k • ω) * P ω ≤ 4 := by
      have h4 := mul_le_mul (hle (-ζ) (T ^ k • ω)) (hle ζ ω) (norm_nonneg _) zero_le_two
      exact h4.trans (by norm_num)
    have hAk : 0 < A ^ k := pow_pos hA0 k
    have hBk : 0 < B ^ k := pow_pos hB0 k
    rw [div_pow, div_mul_div_comm, le_div_iff₀ (mul_pos hAk hQ0)]
    calc P (T ^ k • ω) * (A ^ k * Q ω) = Q (T ^ k • ω) * P ω * B ^ k := by rw [← h2]; ring
      _ ≤ 4 * B ^ k := mul_le_mul_of_nonneg_right h3 hBk.le
      _ = B ^ k * 4 := mul_comm _ _
  -- a small product with `ζ` means a small distance from `ζ`
  rw [Bdry.isClosedEmbedding_val.isInducing.tendsto_nhds_iff, tendsto_iff_norm_sub_tendsto_zero]
  have h5 : Tendsto (fun k : ℕ => √(2 * P (T ^ k • ω))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp
      (show Tendsto (fun k : ℕ => 2 * P (T ^ k • ω)) atTop (𝓝 0) by
        have h' := hlim.const_mul 2
        rwa [mul_zero] at h')
    rwa [Real.sqrt_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h5
  refine Real.le_sqrt_of_sq_le ?_
  have h6 := inner_one_sub_smul_le (ζ : V K n) ((T ^ k • ω : Bdry K n) : V K n) 1
  rw [one_mul, one_smul] at h6
  change ‖((T ^ k • ω : Bdry K n) : V K n) - ζ‖ ^ 2 ≤ 2 * ‖1 - hdot (ζ : V K n) (T ^ k • ω : Bdry K n)‖
  rw [norm_sub_rev, norm_sub_sq_real, ζ.norm_eq, (T ^ k • ω).norm_eq, one_pow]
  linarith

/-! ### An isometry that fixes one end of a line and moves the other -/

theorem exists_smul_neg_eq_smul_ne (hn : 2 ≤ n) (ζ : Bdry K n) :
    ∃ g : Hyp K n ≃ᵢ Hyp K n, g • (-ζ) = -ζ ∧ g • ζ ≠ ζ := by
  obtain ⟨ξ, hξ⟩ := exists_hdot_eq_zero hn (ζ : V K n)
  have hξ' : hdot (ξ : V K n) ζ = 0 := by rw [← star_hdot, hξ, star_zero]
  let r : hypGroup K n := boost (geo ξ 1)
  have hr : r • (-ζ) ≠ -(r • ζ) := by
    intro h
    have hd : ∀ ω : Bdry K n, hdot (ξ : V K n) ω = 0 → ‖den r (ω : V K n)‖ = Real.cosh 1 := by
      intro ω hω
      change ‖den (boost (geo ξ 1)) (ω : V K n)‖ = _
      rw [den_boost, ch_geo, val_geo, hdot_smul_left, hω, smul_zero, add_zero, norm_smul, norm_one,
        mul_one, Real.norm_of_nonneg (Real.cosh_pos 1).le]
    have hs : ∀ ω : Bdry K n, ‖1 - hdot (ω : V K n) ((-ω : Bdry K n) : V K n)‖ = 2 := by
      intro ω
      have h1 : (1 : K) + (1 : K) = (2 : ℝ) • (1 : K) := by rw [two_smul]
      rw [Bdry.val_neg, hdot_neg_right, sub_neg_eq_add, hdot_self, ω.norm_eq, one_pow, one_smul, h1,
        norm_smul, norm_one, mul_one, Real.norm_of_nonneg zero_le_two]
    have h1 := norm_one_sub_hdot_frac r ζ.norm_eq.le (-ζ).norm_eq.le
    rw [← Bdry.val_smul, ← Bdry.val_smul, h, hs, hs, hd ζ hξ',
      hd (-ζ) (by rw [Bdry.val_neg, hdot_neg_right, hξ', neg_zero])] at h1
    have h2 := Real.one_lt_cosh.2 (one_ne_zero (α := ℝ))
    nlinarith
  obtain ⟨h, hh, hneg⟩ := exists_isom_smul_eq (r • (-ζ)) (-ζ)
  refine ⟨h * IsometryEquiv.constSMul r, ?_, fun he => hr ?_⟩
  · rw [mul_smul, constSMul_smul, hh]
  · rw [mul_smul, constSMul_smul] at he
    refine smul_left_cancel h ?_
    rw [hh, hneg, he]

/-! ### The conclusion -/

/-- The isometry group of `Hyp K n`, `n ≥ 2`, is strongly ICC. -/
theorem stronglyICC_isom (hn : 2 ≤ n) :
    Couplings.StronglyICC (MonoidHom.id (Hyp K n ≃ᵢ Hyp K n)) := by
  letI : MetricSpace (Bdry K n) := TopologicalSpace.metrizableSpaceMetric (Bdry K n)
  obtain ⟨ζ, -⟩ := exists_hdot_eq_zero (K := K) hn 0
  obtain ⟨g, hg, hg'⟩ := exists_smul_neg_eq_smul_ne hn ζ
  exact Couplings.stronglyICC_id_of_dynamics (B := Bdry K n) (eq_one_of_forall_smul_eq hn)
    (a := IsometryEquiv.constSMul (boost (geo ζ 1))) (p := ζ) (q := -ζ)
    ((constSMul_smul _ _).trans (boost_geo_smul_neg ζ)) (fun ω hω => tendsto_boost_pow ζ hω) hg hg'

/-- The isometry group is strongly ICC relative to a torsion-free cocompact lattice. -/
theorem stronglyICC_isomHom (hn : 2 ≤ n) {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ (Hyp K n)]
    [IsIsometricSMul Γ (Hyp K n)] (h : IsUniformAction Γ (Hyp K n)) :
    Couplings.StronglyICC (IsomGroup.isomHom Γ (Hyp K n)) := by
  have key : ∀ (μ : Measure (Hyp K n ≃ᵢ Hyp K n)) [μ.IsHaarMeasure],
      Couplings.StronglyICC (IsomGroup.isomHom Γ (Hyp K n)) := by
    intro μ _
    haveI : μ.IsMulRightInvariant := isMulRightInvariant_hyp K n μ
    haveI : NeZero μ := ⟨Measure.measure_univ_ne_zero.1
      (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'⟩
    exact Couplings.stronglyICC_of_isLattice (μ := μ) (IsomGroup.isomHom_injective h)
      (IsomGroup.isLattice_range h μ) (stronglyICC_isom hn)
  exact key Measure.haar

end QuaternionicCayleyMERigidity.Lib.Taut
