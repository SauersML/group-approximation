/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lattice.Proper
public import HyperbolicLatticeCouplings.Taut.Model.Action
public import HyperbolicLatticeCouplings.Taut.Model.Metric
public import HyperbolicLatticeCouplings.Taut.Simplex.Statement

/-!
# The hyperbolic spaces as an example for the centre of mass

The product `hdot` of `K ^ n` is a `Pairing` with values in `K`, the group `hypGroup K n` acts by
`Motions`, and a cocompact lattice is an `IsCocompactLattice`. The number `logCosh x z` is at most the
hyperbolic distance.
-/

set_option autoImplicit false

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace ContDiff

namespace HyperbolicLatticeCouplings.Lib.Taut.Simplex

variable (K : Type*) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  (n : ℕ)

/-- The product of `K ^ n` with values in `K`. -/
noncomputable def hypPairing : Pairing (V K n) K where
  form := LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (hdot : V K n → V K n → K) hdot_add_left hdot_smul_left hdot_add_right
      hdot_smul_right) 1 fun x y => by
        rw [LinearMap.mk₂_apply, one_mul]
        exact norm_hdot_le x y
  one := 1
  norm_one := norm_one
  inner_one x z := by
    rw [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]
    exact inner_one_hdot x z
  norm_le x z := by
    rw [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]
    exact norm_hdot_le x z

variable {K n}

theorem hypPairing_form (x z : V K n) : (hypPairing K n).form x z = hdot x z := by
  rw [hypPairing, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

theorem coshSq_hyp (x z : Hyp K n) :
    (hypPairing K n).coshSq (x : V K n) z = coshD x z ^ 2 := by
  have h1 : (hypPairing K n).one = 1 := rfl
  have hx := (one_sub_norm_sq_pos x.norm_lt).le
  have hz := (one_sub_norm_sq_pos z.norm_lt).le
  rw [Pairing.coshSq, hypPairing_form, h1]
  simp only [coshD, ch]
  rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hx, Real.sq_sqrt hz, ← mul_inv,
    div_eq_mul_inv]

/-- `log cosh d ≤ d`. -/
theorem logCosh_le_dist (x z : Hyp K n) :
    (hypPairing K n).logCosh (x : V K n) z ≤ dist x z := by
  have h0 : 0 ≤ dist x z := dist_nonneg
  have h1 : Real.cosh (dist x z) ≤ Real.exp (dist x z) := by
    rw [Real.cosh_eq]
    have : Real.exp (-dist x z) ≤ Real.exp (dist x z) := Real.exp_le_exp.2 (by linarith)
    linarith
  have h2 := (Real.log_le_iff_le_exp (Real.cosh_pos _)).2 h1
  rw [Pairing.logCosh, coshSq_hyp, ← Hyp.cosh_dist_eq, Real.log_pow]
  push_cast
  linarith

variable (K n) in
/-- The group of the hyperbolic form acts on the ball by motions. -/
noncomputable def hypMotions : Motions (hypPairing K n) (hypGroup K n) where
  act g x := frac g x
  mapsTo g x hx := mem_ball_zero_iff.2 (norm_frac_lt g (mem_ball_zero_iff.1 hx))
  one_act x _ := frac_one x
  mul_act g h x hx := frac_mul g h (mem_ball_zero_iff.1 hx).le
  smooth g x hx := (contDiffAt_frac g
    (den_ne_zero g (mem_ball_zero_iff.1 hx).le)).contDiffWithinAt
  coshSq_act g x hx z hz := by
    have h1 := coshSq_hyp (g • Hyp.mk x (mem_ball_zero_iff.1 hx))
      (g • Hyp.mk z (mem_ball_zero_iff.1 hz))
    rw [coshD_smul, ← coshSq_hyp] at h1
    exact h1
  transitive x hx := ⟨(boost (Hyp.mk x (mem_ball_zero_iff.1 hx)))⁻¹,
    congrArg Hyp.val (boost_inv_smul (Hyp.mk x (mem_ball_zero_iff.1 hx)))⟩

theorem hypMotions_act (g : hypGroup K n) (x : V K n) : (hypMotions K n).act g x = frac g x := rfl

theorem isCompact_norm_le {r : ℝ} (hr : r < 1) :
    IsCompact {x : Hyp K n | ‖(x : V K n)‖ ≤ r} := by
  rw [Hyp.isOpenEmbedding_val.isInducing.isCompact_iff]
  have h : Hyp.val '' {x : Hyp K n | ‖(x : V K n)‖ ≤ r} = closedBall (0 : V K n) r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_closedBall_zero_iff.2 hy
    · intro hx
      have hx' := mem_closedBall_zero_iff.1 hx
      exact ⟨Hyp.mk x (hx'.trans_lt hr), hx', rfl⟩
  rw [h]
  exact isCompact_closedBall _ _

/-- A torsion-free cocompact lattice acts properly and with compact quotient. -/
theorem isCocompactLattice_of_isUniformLattice {Γ : Subgroup (hypGroup K n)}
    (hΓ : IsUniformLattice Γ) : IsCocompactLattice (hypMotions K n) Γ.subtype := by
  have hU := uniformActionOfLattice K n Γ hΓ
  constructor
  · intro r hr
    refine (hU.finite_inter _ _ (isCompact_norm_le hr) (isCompact_norm_le hr)).subset ?_
    rintro γ ⟨x, hx, hγ⟩
    exact ⟨Hyp.mk x (hx.trans_lt hr), hx, hγ⟩
  · obtain ⟨C, hC, h⟩ := hU.cocompact
    obtain ⟨γ₀, hγ₀⟩ := h 0
    obtain ⟨x₀, -, hmax⟩ := hC.exists_isMaxOn ⟨_, hγ₀⟩
      (f := fun x : Hyp K n => ‖(x : V K n)‖) Hyp.continuous_val.norm.continuousOn
    refine ⟨‖(x₀ : V K n)‖, x₀.norm_lt, fun x hx => ?_⟩
    obtain ⟨γ, hγ⟩ := h (Hyp.mk x (mem_ball_zero_iff.1 hx))
    have h1 : ‖((γ • Hyp.mk x (mem_ball_zero_iff.1 hx) : Hyp K n) : V K n)‖ ≤ ‖(x₀ : V K n)‖ :=
      isMaxOn_iff.1 hmax _ hγ
    have h2 : (hypMotions K n).act (Γ.subtype γ) x =
        ((γ • Hyp.mk x (mem_ball_zero_iff.1 hx) : Hyp K n) : V K n) := rfl
    exact ⟨γ, (congrArg norm h2).le.trans h1⟩

end HyperbolicLatticeCouplings.Lib.Taut.Simplex
