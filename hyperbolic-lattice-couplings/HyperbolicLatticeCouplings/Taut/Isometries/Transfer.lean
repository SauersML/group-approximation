/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Isometries.Centre
public import HyperbolicLatticeCouplings.Taut.Isometries.Circle
public import HyperbolicLatticeCouplings.Taut.Isometries.Preserve
public import HyperbolicLatticeCouplings.Taut.Lr.HasFixed
public import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Fixed points for all isometric actions on `L ^ r`, from those that preserve a measure

Let `Γ` be a countable group and `1 ≤ r < q`, `r ≠ 2`. Suppose that every affine action of `Γ` on
the real space `L ^ q` whose linear part comes from an action that preserves a measure has a fixed
point (`Lr.HasFixedLp`). Then every action of `Γ` by isometries on the real or the complex space
`L ^ r` of any sigma-finite measure space has bounded orbits (`exists_bound`,
`exists_bound_complex`), and for `2 < r` it has a fixed point (`exists_fixed_point_of_hasFixedLp`,
`exists_fixed_point_of_hasFixedLp_complex`).

An isometry of `L ^ r` onto itself is affine by the theorem of S. Mazur and S. Ulam, with a real
linear part. In the complex case the linear part need not be complex linear. It may rescale the
measure of the space. The step to actions that do not is a theorem of A. Marrakchi and
M. de la Salle, *Isometric actions on `L ^ p`-spaces: dependence on the value of `p`*
(arXiv:2001.02490), see the files `Preserve` and `Circle`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

/-! ### The linear part and the cocycle of an action by isometries -/

section Affine

variable {Γ : Type*} [Group Γ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An action by isometries is affine** (Mazur and Ulam). -/
theorem exists_linear_part (ρ : Γ →* (E ≃ᵢ E)) :
    ∃ π : Γ →* (E ≃ₗᵢ[ℝ] E), (∀ γ x, ρ γ x = π γ x + ρ γ 0) ∧
      ∀ γ δ, ρ (γ * δ) 0 = π γ (ρ δ 0) + ρ γ 0 := by
  have hv : ∀ γ x, (ρ γ).toRealLinearIsometryEquiv x = ρ γ x - ρ γ 0 := fun γ x =>
    (ρ γ).toRealLinearIsometryEquiv_apply x
  have hm : ∀ γ δ x, ρ (γ * δ) x = ρ γ (ρ δ x) := fun γ δ x =>
    congrArg (fun e : E ≃ᵢ E => e x) (map_mul ρ γ δ)
  have h1 : ∀ x, ρ 1 x = x := fun x => congrArg (fun e : E ≃ᵢ E => e x) (map_one ρ)
  obtain ⟨π, hπ⟩ : ∃ π : Γ →* (E ≃ₗᵢ[ℝ] E), ∀ γ x, π γ x = ρ γ x - ρ γ 0 :=
    ⟨{  toFun := fun γ => (ρ γ).toRealLinearIsometryEquiv
        map_one' := LinearIsometryEquiv.ext fun x =>
          (hv 1 x).trans (show ρ 1 x - ρ 1 0 = x by rw [h1, h1, sub_zero])
        map_mul' := fun γ δ => LinearIsometryEquiv.ext fun x => by
          refine (hv (γ * δ) x).trans ?_
          refine Eq.trans ?_ (hv γ ((ρ δ).toRealLinearIsometryEquiv x)).symm
          have h3 := map_sub (ρ γ).toRealLinearIsometryEquiv (ρ δ x) (ρ δ 0)
          rw [hv, hv, hv, sub_sub_sub_cancel_right] at h3
          rw [hv δ x, h3, hm, hm] }, hv⟩
  refine ⟨π, fun γ x => ?_, fun γ δ => ?_⟩
  · rw [hπ, sub_add_cancel]
  · rw [hπ, sub_add_cancel, hm]

end Affine

/-! ### The passage -/

variable {Γ : Type} [Group Γ] [Countable Γ] {X : Type*} [MeasurableSpace X] {m : Measure X}
  {r q : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal q)]

/-- **Bounded orbits from an invariant measure.** The functions `a γ` are real, and `N γ` is any
family of vectors whose norms are the norms of the `a γ` up to a constant. -/
theorem exists_bound_of_invariant (hr : 0 < r) (hq : r < q)
    (hfix : Lr.HasFixedLp Γ ℝ (ENNReal.ofReal q)) {a : Γ → Lp ℝ (ENNReal.ofReal r) m}
    (h1 : a 1 = 0) (hP : SMulInvariantMeasure Γ (Path Γ) (paths a)) {E : Type*}
    [NormedAddCommGroup E] {N : Γ → E} {D : ℝ≥0∞} (hD0 : D ≠ 0) (hDt : D ≠ ∞)
    (hN : ∀ γ, ‖a γ‖ₑ ^ r = D * ‖N γ‖ₑ ^ r) : ∃ M : ℝ, ∀ γ, ‖N γ‖ ≤ M := by
  have hq0 : 0 < q := hr.trans hq
  obtain ⟨ν, hσ, hν, L, b, hL, hb, hn⟩ := exists_cocycle_of_invariant (q := q) hr hq h1 hP
  obtain ⟨f, hf⟩ := hfix (Path Γ) ν L b (fun γ f => (hL γ f).mono fun _ h => congrArg norm h) hb
  obtain ⟨K, hK⟩ : ∃ K, K = (‖f‖ₑ + ‖f‖ₑ) ^ q := ⟨_, rfl⟩
  have hKt : K ≠ ∞ := by
    rw [hK]
    exact ENNReal.rpow_ne_top_of_nonneg hq0.le
      (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, eNorm_ne_top⟩)
  obtain ⟨C, hC⟩ : ∃ C, C = tentConst r q * D := ⟨_, rfl⟩
  have hC0 : C ≠ 0 := by
    rw [hC]
    exact mul_ne_zero (tentConst_ne_zero r q) hD0
  have hCt : C ≠ ∞ := by
    rw [hC]
    exact ENNReal.mul_ne_top (tentConst_ne_top hr hq) hDt
  have h3 : ∀ γ, ‖N γ‖ₑ ≤ (C⁻¹ * K) ^ r⁻¹ := fun γ => by
    have h4 : b γ = f - L γ f := eq_sub_of_add_eq' (hf γ)
    have h5 : ‖b γ‖ₑ ≤ ‖f‖ₑ + ‖f‖ₑ := by
      rw [h4]
      refine enorm_sub_le.trans (le_of_eq ?_)
      rw [(L γ).eNorm_map]
    have h6 : C * ‖N γ‖ₑ ^ r ≤ K := by
      rw [hC, mul_assoc, ← hN, ← hn, hK]
      exact ENNReal.rpow_le_rpow h5 hq0.le
    have h7 := (ENNReal.mul_le_iff_le_inv hC0 hCt).1 h6
    rw [← ENNReal.rpow_rpow_inv hr.ne' ‖N γ‖ₑ]
    exact ENNReal.rpow_le_rpow h7 (inv_nonneg.2 hr.le)
  have h8 : (C⁻¹ * K) ^ r⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hr.le)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hC0) hKt)
  refine ⟨((C⁻¹ * K) ^ r⁻¹).toReal, fun γ => ?_⟩
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono h8 (h3 γ)

variable [SigmaFinite m]

/-- **All orbits are bounded.** If the affine actions on `L ^ q` that come from measure-preserving
actions have fixed points, then each action by isometries on the real space `L ^ r`, `r < q`,
`r ≠ 2`, has bounded orbits. -/
theorem exists_bound (hr : 0 < r) (h2 : r ≠ 2) (hq : r < q)
    (hfix : Lr.HasFixedLp Γ ℝ (ENNReal.ofReal q))
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  obtain ⟨π, -, ha⟩ := exists_linear_part ρ
  have h1 : ρ 1 0 = 0 := cocycle_one (π := π) (a := fun γ => ρ γ 0) ha
  have hP : SMulInvariantMeasure Γ (Path Γ) (paths fun γ => ρ γ 0) :=
    smulInvariantMeasure_paths hr h2 π (a := fun γ => ρ γ 0) ha
  exact exists_bound_of_invariant (a := fun γ => ρ γ 0) (N := fun γ => ρ γ 0) hr hq hfix h1 hP
    one_ne_zero ENNReal.one_ne_top fun γ => (one_mul _).symm

/-- **All orbits are bounded, complex case.** The action is by any isometries of the complex space
`L ^ r` onto itself. -/
theorem exists_bound_complex (hr : 0 < r) (h2 : r ≠ 2) (hq : r < q)
    (hfix : Lr.HasFixedLp Γ ℝ (ENNReal.ofReal q))
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ M : ℝ, ∀ γ, ‖ρ γ 0‖ ≤ M := by
  obtain ⟨π, -, ha⟩ := exists_linear_part ρ
  have h0 : ρ 1 0 = 0 := cocycle_one (π := π) (a := fun γ => ρ γ 0) ha
  have h1 : lift hr (ρ 1 0) = 0 := by
    rw [h0]
    exact lift_zero hr
  have hP : SMulInvariantMeasure Γ (Path Γ) (paths fun γ => lift hr (ρ γ 0)) :=
    smulInvariantMeasure_paths_lift hr h2 π (a := fun γ => ρ γ 0) ha
  exact exists_bound_of_invariant (a := fun γ => lift hr (ρ γ 0)) (N := fun γ => ρ γ 0) hr hq hfix
    h1 hP (turnConst_ne_zero r) (turnConst_ne_top hr) fun γ => enorm_lift hr (ρ γ 0)

/-- **All isometric actions on `L ^ r` have fixed points** if the affine actions on `L ^ q` that
come from measure-preserving actions have them, `2 < r < q`. The convexity of `L ^ r` is J. A.
Clarkson's inequality; it is a hypothesis `hE` here and a theorem in the file `Lr/Convex`. -/
theorem exists_fixed_point_of_hasFixedLp (hr : 2 < r) (hq : r < q)
    (hE : ∀ a b : Lp ℝ (ENNReal.ofReal r) m,
      ‖a + b‖ ^ r + ‖a - b‖ ^ r ≤ 2 ^ (r - 1) * (‖a‖ ^ r + ‖b‖ ^ r))
    (hfix : Lr.HasFixedLp Γ ℝ (ENNReal.ofReal q))
    (ρ : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ᵢ Lp ℝ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  have hr0 : 0 < r := two_pos.trans hr
  obtain ⟨M, hM⟩ := exists_bound hr0 hr.ne' hq hfix ρ
  exact exists_fixed_of_bounded hr0 hE ρ hM

/-- **The same for the complex space `L ^ r`.** -/
theorem exists_fixed_point_of_hasFixedLp_complex (hr : 2 < r) (hq : r < q)
    (hE : ∀ a b : Lp ℂ (ENNReal.ofReal r) m,
      ‖a + b‖ ^ r + ‖a - b‖ ^ r ≤ 2 ^ (r - 1) * (‖a‖ ^ r + ‖b‖ ^ r))
    (hfix : Lr.HasFixedLp Γ ℝ (ENNReal.ofReal q))
    (ρ : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ᵢ Lp ℂ (ENNReal.ofReal r) m)) :
    ∃ f, ∀ γ, ρ γ f = f := by
  have hr0 : 0 < r := two_pos.trans hr
  obtain ⟨M, hM⟩ := exists_bound_complex hr0 hr.ne' hq hfix ρ
  exact exists_fixed_of_bounded hr0 hE ρ hM

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
