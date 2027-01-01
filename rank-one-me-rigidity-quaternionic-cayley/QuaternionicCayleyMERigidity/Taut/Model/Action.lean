/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Linear
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# The action of the group is continuous, and each element acts by a smooth map

The group carries the topology of the invertible matrices. It is locally compact and second countable,
and it acts continuously on hyperbolic space and on the boundary. Each element acts by a map of the
ball that is smooth (even analytic) near the closed ball.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

theorem continuous_lift : Continuous (lift : V K n → Fin (n + 1) → K) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact PiLp.continuous_apply 2 _ j

theorem continuous_mulVec_lift :
    Continuous fun p : hypGroup K n × V K n => p.1.1.1 *ᵥ lift p.2 :=
  (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_mulVec
    (continuous_lift.comp continuous_snd)

theorem continuous_den_uncurry : Continuous fun p : hypGroup K n × V K n => den p.1 p.2 :=
  (continuous_apply 0).comp continuous_mulVec_lift

theorem continuousOn_frac :
    ContinuousOn (fun p : hypGroup K n × V K n => frac p.1 p.2) {p | ‖p.2‖ ≤ 1} := by
  have h : ContinuousOn (fun p : hypGroup K n × V K n => fun i : Fin n =>
      (p.1.1.1 *ᵥ lift p.2) i.succ * (den p.1 p.2)⁻¹) {p | ‖p.2‖ ≤ 1} := by
    refine continuousOn_pi.2 fun i => ?_
    refine ((continuous_apply i.succ).comp continuous_mulVec_lift).continuousOn.mul ?_
    exact continuous_den_uncurry.continuousOn.inv₀ fun p hp => den_ne_zero p.1 hp
  exact (PiLp.continuous_toLp 2 fun _ : Fin n => K).comp_continuousOn h

theorem continuousOn_frac_right (g : hypGroup K n) :
    ContinuousOn (frac g) (Metric.closedBall 0 1) :=
  continuousOn_frac.comp (f := fun x : V K n => (g, x)) (by fun_prop) fun _ hx =>
    mem_closedBall_zero_iff.1 hx

instance : ContinuousSMul (hypGroup K n) (Hyp K n) where
  continuous_smul := by
    refine Continuous.subtype_mk (p := fun x : V K n => x ∈ Metric.ball (0 : V K n) 1)
      (f := fun p : hypGroup K n × Hyp K n => frac p.1 p.2) ?_ _
    exact continuousOn_frac.comp_continuous (f := fun p : hypGroup K n × Hyp K n =>
      (p.1, (p.2 : V K n))) (by fun_prop) fun p => p.2.norm_lt.le

instance : ContinuousSMul (hypGroup K n) (Bdry K n) where
  continuous_smul := by
    refine Continuous.subtype_mk (p := fun x : V K n => x ∈ Metric.sphere (0 : V K n) 1)
      (f := fun p : hypGroup K n × Bdry K n => frac p.1 p.2) ?_ _
    exact continuousOn_frac.comp_continuous (f := fun p : hypGroup K n × Bdry K n =>
      (p.1, (p.2 : V K n))) (by fun_prop) fun p => p.2.norm_eq.le

/-! ## The topology of the group -/

theorem isClosed_hypGroup :
    IsClosed (hypGroup K n : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) := by
  have h : (hypGroup K n : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) =
      ⋂ (X : Fin (n + 1) → K) (Y : Fin (n + 1) → K),
        {g | form (g.1 *ᵥ X) (g.1 *ᵥ Y) = form X Y} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [h]
  refine isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_eq ?_ continuous_const
  have h1 : ∀ (Z : Fin (n + 1) → K) (i : Fin (n + 1)),
      Continuous fun g : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ => (g.1 *ᵥ Z) i := fun Z i =>
    (continuous_apply i).comp (Units.continuous_val.matrix_mulVec continuous_const)
  unfold form
  exact ((h1 X 0).star.mul (h1 Y 0)).sub
    (continuous_finsetSum _ fun i _ => (h1 X i.succ).star.mul (h1 Y i.succ))

instance : LocallyCompactSpace (hypGroup K n) := by
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  haveI : LocallyCompactSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin (n + 1) → Fin (n + 1) → K))
  exact (isClosed_hypGroup (K := K) (n := n)).isClosedEmbedding_subtypeVal.locallyCompactSpace

instance : SecondCountableTopology (hypGroup K n) := by
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  haveI : SecondCountableTopology (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
    inferInstanceAs (SecondCountableTopology (Fin (n + 1) → Fin (n + 1) → K))
  haveI : SecondCountableTopology (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  haveI : SecondCountableTopology (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-! ## Smoothness -/

/-- The involution as a continuous linear map over the real numbers. -/
noncomputable def starCLM : K →L[ℝ] K :=
  LinearMap.mkContinuous
    { toFun := star
      map_add' := star_add
      map_smul' := fun r a => by simp } 1 fun a => by
        change ‖star a‖ ≤ 1 * ‖a‖
        rw [norm_star_eq, one_mul]

@[simp] theorem starCLM_apply (a : K) : starCLM a = star a := rfl

/-- `rmul` as a continuous bilinear map over the real numbers. -/
noncomputable def rmulB : V K n →L[ℝ] K →L[ℝ] V K n :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (rmul : V K n → K → V K n)
      (fun x y c => by
        ext i
        simp [add_mul])
      (fun r x c => by
        ext i
        simp [smul_mul_assoc])
      (fun x c d => by
        ext i
        simp [mul_add])
      (fun r x c => by
        ext i
        simp [mul_smul_comm])) 1 fun x c => by
          rw [LinearMap.mk₂_apply, one_mul, norm_rmul]

@[simp] theorem rmulB_apply (x : V K n) (c : K) : rmulB x c = rmul x c := by
  rw [rmulB, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

theorem inv_eq_smul_star_of_ne {a : K} (ha : a ≠ 0) : a⁻¹ = (‖a‖ ^ 2)⁻¹ • star a := by
  have h : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_smul_comm, mul_star_self_eq, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The matrix of `g`, applied to `(1, x)`, as an affine map of `x`. -/
noncomputable def affAct (g : hypGroup K n) (x : V K n) : K × V K n := linAct g (1, x)

theorem affAct_fst (g : hypGroup K n) (x : V K n) : (affAct g x).1 = den g x := rfl

theorem contDiff_affAct (g : hypGroup K n) {m : WithTop ℕ∞} : ContDiff ℝ m (affAct g) := by
  have h : ContDiff ℝ m (LinearMap.toContinuousLinearMap (linAct g)) :=
    ContinuousLinearMap.contDiff _
  exact h.comp (contDiff_const.prodMk contDiff_id)

theorem frac_eq (g : hypGroup K n) {x : V K n} (hx : den g x ≠ 0) :
    frac g x = (‖den g x‖ ^ 2)⁻¹ • rmul (affAct g x).2 (star (den g x)) := by
  have h : frac g x = rmul (affAct g x).2 (den g x)⁻¹ := rfl
  rw [h, inv_eq_smul_star_of_ne hx, ← rmulB_apply, map_smul, rmulB_apply]

theorem contDiffAt_frac (g : hypGroup K n) {m : WithTop ℕ∞} {x : V K n} (hx : den g x ≠ 0) :
    ContDiffAt ℝ m (frac g) x := by
  have hd : ContDiff ℝ m (den g) := contDiff_fst.comp (contDiff_affAct g)
  have h1 : ContDiff ℝ m fun x : V K n => (affAct g x).2 := contDiff_snd.comp (contDiff_affAct g)
  have h2 : ContDiff ℝ m fun x : V K n => starCLM (den g x) :=
    (starCLM (K := K)).contDiff.comp hd
  have h3 : ContDiff ℝ m fun p : V K n × K => rmulB p.1 p.2 :=
    (rmulB (K := K) (n := n)).isBoundedBilinearMap.contDiff
  have hs : ContDiff ℝ m fun x : V K n => rmulB (affAct g x).2 (starCLM (den g x)) :=
    ContDiff.comp (g := fun p : V K n × K => rmulB p.1 p.2)
      (f := fun x : V K n => ((affAct g x).2, starCLM (den g x))) h3 (h1.prodMk h2)
  have hn : ContDiffAt ℝ m (fun x : V K n => (‖den g x‖ ^ 2)⁻¹) x :=
    (hd.norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  refine (hn.smul hs.contDiffAt).congr_of_eventuallyEq ?_
  have ho : ∀ᶠ y in nhds x, den g y ≠ 0 := hd.continuous.continuousAt.eventually_ne hx
  filter_upwards [ho] with y hy
  change frac g y = (‖den g y‖ ^ 2)⁻¹ • rmulB (affAct g y).2 (starCLM (den g y))
  rw [frac_eq g hy, rmulB_apply, starCLM_apply]

/-- Each element of the group acts by a smooth map, on a neighbourhood of the closed ball. -/
theorem contDiffOn_frac_closedBall (g : hypGroup K n) {m : WithTop ℕ∞} :
    ContDiffOn ℝ m (frac g) (Metric.closedBall 0 1) := fun _ hx =>
  (contDiffAt_frac g (den_ne_zero g (mem_closedBall_zero_iff.1 hx))).contDiffWithinAt

theorem differentiableAt_frac (g : hypGroup K n) {x : V K n} (hx : ‖x‖ ≤ 1) :
    DifferentiableAt ℝ (frac g) x :=
  (contDiffAt_frac (m := 1) g (den_ne_zero g hx)).differentiableAt one_ne_zero

end QuaternionicCayleyMERigidity.Lib.Taut
