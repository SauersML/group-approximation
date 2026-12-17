import GroupApproximation.Taut.Lattice.Statement
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

set_option autoImplicit false

/-!
# The group of the hyperbolic form acts by smooth maps that preserve the orientation

The derivative of the fractional map `frac g` at `x` is `v ↦ m v q` with `q = (den g x)⁻¹` and `m`
linear for the scalars on the right. Multiplication from the right by `q` commutes with the scalars
on the left. If `K` contains an element with square `-1`, each of the two factors commutes with a
complex structure, so its real determinant is a norm from the complex numbers, hence not negative.
-/

open Topology
open scoped Matrix ContDiff

namespace GroupApproximation.Taut

theorem detOfCommuteComplexStructure (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : DetOfCommuteComplexStructure E := by
  intro J A hJ hA
  have hJ' : J * J = -1 := hJ
  letI : Module ℂ E := Module.compHom E (Complex.liftAux J hJ').toRingHom
  have hsmul : ∀ (z : ℂ) (x : E), z • x = z.re • x + z.im • J x := fun z x => rfl
  haveI : IsScalarTower ℝ ℂ E := ⟨fun r z x => by
    rw [hsmul, hsmul, Complex.smul_re, Complex.smul_im, smul_add, smul_smul, smul_smul,
      smul_eq_mul, smul_eq_mul]⟩
  let B : E →ₗ[ℂ] E :=
    { toFun := A
      map_add' := A.map_add
      map_smul' := fun z x => by
        have h : A (J x) = J (A x) := LinearMap.congr_fun hA x
        rw [RingHom.id_apply, hsmul, hsmul, map_add, map_smul, map_smul, h] }
  have hB : B.restrictScalars ℝ = A := LinearMap.ext fun _ => rfl
  rw [← hB, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

section Maps

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- The inverse in terms of operations that are visibly smooth. -/
theorem inv_eq_smul_star (a : K) : a⁻¹ = (‖a‖ ^ 2)⁻¹ • star a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · refine inv_eq_of_mul_eq_one_left ?_
    have h : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
    rw [smul_mul_assoc, IsHypScalar.star_mul_self_eq, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The involution as a real linear map. -/
noncomputable def starMap (K : Type*) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
    [IsHypScalar K] : K →ₗ[ℝ] K where
  toFun := star
  map_add' := star_add
  map_smul' r a := by rw [star_smul, star_trivial, RingHom.id_apply]

theorem isBoundedBilinearMap_mulK : IsBoundedBilinearMap ℝ fun p : K × K => p.1 * p.2 where
  add_left x₁ x₂ y := add_mul x₁ x₂ y
  smul_left c x y := smul_mul_assoc c x y
  add_right x y₁ y₂ := mul_add x y₁ y₂
  smul_right c x y := mul_smul_comm c x y
  bound := ⟨1, one_pos, fun x y => by rw [norm_mul, one_mul]⟩

/-- Multiplication of a column by a scalar from the right, as a real linear map. -/
noncomputable def rmulMap (c : K) : V K n →ₗ[ℝ] V K n where
  toFun v := rmul v c
  map_add' v w := by
    ext i
    simp [add_mul]
  map_smul' r v := by
    ext i
    simp

/-- Multiplication of a column by a scalar from the left, as a real linear map. -/
noncomputable def lmulMap (c : K) : V K n →ₗ[ℝ] V K n where
  toFun v := WithLp.toLp 2 fun i => c * v i
  map_add' v w := by
    ext i
    simp [mul_add]
  map_smul' r v := by
    ext i
    simp

/-- The `i`-th row of a matrix without its first entry, applied to a column of length `n`. -/
noncomputable def rowMap (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) : V K n →ₗ[ℝ] K where
  toFun v := ∑ j : Fin n, A i j.succ * v j
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum]

theorem rowMap_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) (v : V K n) :
    rowMap A i v = ∑ j : Fin n, A i j.succ * v j := rfl

theorem mulVec_lift_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : V K n)
    (i : Fin (n + 1)) : (A *ᵥ lift y) i = A i 0 + rowMap A i y := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lift_zero, mul_one, rowMap_apply]
  rfl

theorem contDiff_mulVec_lift (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ fun y : V K n => (A *ᵥ lift y) i := by
  have h : (fun y : V K n => (A *ᵥ lift y) i) =
      fun y => A i 0 + LinearMap.toContinuousLinearMap (rowMap A i) y := by
    funext y
    rw [mulVec_lift_apply]
    rfl
  rw [h]
  exact contDiff_const.add (ContinuousLinearMap.contDiff _)

theorem continuous_den (g : hypGroup K n) : Continuous fun y : V K n => den g y :=
  (contDiff_mulVec_lift g.1.1 0).continuous

theorem contDiffOn_inv_den (g : hypGroup K n) :
    ContDiffOn ℝ ∞ (fun y : V K n => (den g y)⁻¹) (Metric.ball 0 1) := by
  have hd : ContDiff ℝ ∞ fun y : V K n => den g y := contDiff_mulVec_lift g.1.1 0
  have h : (fun y : V K n => (den g y)⁻¹) = fun y =>
      (‖den g y‖ ^ 2)⁻¹ • LinearMap.toContinuousLinearMap (starMap K) (den g y) := by
    funext y
    rw [inv_eq_smul_star]
    rfl
  rw [h]
  refine ContDiffOn.smul (ContDiffOn.inv hd.norm_sq_real.contDiffOn ?_)
    ((ContinuousLinearMap.contDiff _).comp hd).contDiffOn
  intro y hy
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (den_ne_zero g (mem_ball_zero_iff.1 hy).le))

/-- The group acts by smooth maps of the ball. -/
theorem contDiffOn_frac (g : hypGroup K n) :
    ContDiffOn ℝ ∞ (fun y : V K n => frac g y) (Metric.ball 0 1) := by
  rw [contDiffOn_piLp]
  intro i
  exact isBoundedBilinearMap_mulK.contDiff.comp_contDiffOn
    ((contDiff_mulVec_lift g.1.1 i.succ).contDiffOn.prodMk (contDiffOn_inv_den g))

/-- The first factor of the derivative of `frac g` at `x`. -/
noncomputable def dfracLeft (g : hypGroup K n) (F : V K n) : V K n →ₗ[ℝ] V K n where
  toFun v := WithLp.toLp 2 fun i => rowMap g.1.1 i.succ v - F i * rowMap g.1.1 0 v
  map_add' v w := by
    ext i
    simp only [map_add, PiLp.add_apply, mul_add]
    abel
  map_smul' r v := by
    ext i
    simp only [map_smul, PiLp.smul_apply, RingHom.id_apply, smul_sub, mul_smul_comm]

theorem dfracLeft_apply (g : hypGroup K n) (F v : V K n) (i : Fin n) :
    dfracLeft g F v i = rowMap g.1.1 i.succ v - F i * rowMap g.1.1 0 v := rfl

/-- The derivative of `frac g` at `x`: the map `v ↦ m v q`. -/
noncomputable def dfrac (g : hypGroup K n) (x : V K n) : V K n →L[ℝ] V K n :=
  LinearMap.toContinuousLinearMap (rmulMap (den g x)⁻¹ ∘ₗ dfracLeft g (frac g x))

theorem dfrac_apply (g : hypGroup K n) (x v : V K n) :
    dfrac g x v = rmul (dfracLeft g (frac g x) v) (den g x)⁻¹ := rfl

theorem frac_sub_frac (g : hypGroup K n) {x y : V K n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    frac g y - frac g x = rmul (dfracLeft g (frac g x) (y - x)) (den g y)⁻¹ := by
  have h1 : den g x ≠ 0 := den_ne_zero g hx
  have h2 : den g y ≠ 0 := den_ne_zero g hy
  have hr : ∀ i, rowMap g.1.1 i (y - x) = (g.1.1 *ᵥ lift y) i - (g.1.1 *ᵥ lift x) i := by
    intro i
    rw [map_sub, mulVec_lift_apply, mulVec_lift_apply]
    abel
  ext i
  have h3 : frac g x i * den g x = (g.1.1 *ᵥ lift x) i.succ := by
    rw [frac, proj_apply, mul_assoc]
    change _ * ((den g x)⁻¹ * den g x) = _
    rw [inv_mul_cancel₀ h1, mul_one]
  have h4 : frac g y i = (g.1.1 *ᵥ lift y) i.succ * (den g y)⁻¹ := rfl
  have h5 : dfracLeft g (frac g x) (y - x) i =
      (g.1.1 *ᵥ lift y) i.succ - frac g x i * den g y := by
    rw [dfracLeft_apply, hr, hr, ← h3]
    change _ - _ - frac g x i * (den g y - den g x) = _
    rw [mul_sub]
    abel
  rw [PiLp.sub_apply, rmul_apply, h4, h5, sub_mul, mul_assoc, mul_inv_cancel₀ h2, mul_one]

theorem hasFDerivAt_frac (g : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) :
    HasFDerivAt (fun y : V K n => frac g y) (dfrac g x) x := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ v, ‖dfracLeft g (frac g x) v‖ ≤ C * ‖v‖ := by
    refine ⟨‖LinearMap.toContinuousLinearMap (dfracLeft g (frac g x))‖ + 1, by positivity,
      fun v => ?_⟩
    have h := (LinearMap.toContinuousLinearMap (dfracLeft g (frac g x))).le_opNorm v
    have h' : ‖dfracLeft g (frac g x) v‖ ≤
        ‖LinearMap.toContinuousLinearMap (dfracLeft g (frac g x))‖ * ‖v‖ := h
    nlinarith [norm_nonneg v]
  have hcont : ContinuousAt (fun y : V K n => (den g y)⁻¹) x :=
    (continuous_den g).continuousAt.inv₀ (den_ne_zero g hx.le)
  have h1 : ∀ᶠ y in 𝓝 x, dist (den g y)⁻¹ (den g x)⁻¹ < c / C :=
    Metric.tendsto_nhds.1 hcont (c / C) (div_pos hc hC0)
  have h2 : ∀ᶠ y : V K n in 𝓝 x, ‖y‖ < 1 := continuous_norm.continuousAt.eventually_lt_const hx
  filter_upwards [h1, h2] with y hy1 hy2
  have h3 : frac g y - frac g x - dfrac g x (y - x) =
      rmul (dfracLeft g (frac g x) (y - x)) ((den g y)⁻¹ - (den g x)⁻¹) := by
    rw [frac_sub_frac g hx.le hy2.le, dfrac_apply]
    ext i
    rw [PiLp.sub_apply, rmul_apply, rmul_apply, rmul_apply, mul_sub]
  rw [h3, norm_rmul]
  rw [dist_eq_norm] at hy1
  calc ‖dfracLeft g (frac g x) (y - x)‖ * ‖(den g y)⁻¹ - (den g x)⁻¹‖
      ≤ (C * ‖y - x‖) * (c / C) :=
        mul_le_mul (hC _) hy1.le (norm_nonneg _) (by positivity)
    _ = c * ‖y - x‖ := by field_simp

/-- The derivatives of `frac g` and `frac g⁻¹` are inverse to each other. -/
theorem dfrac_inv_comp (g : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) :
    (dfrac g⁻¹ (frac g x)).comp (dfrac g x) = ContinuousLinearMap.id ℝ (V K n) := by
  have h1 : HasFDerivAt (fun y : V K n => frac g⁻¹ (frac g y))
      ((dfrac g⁻¹ (frac g x)).comp (dfrac g x)) x :=
    (hasFDerivAt_frac g⁻¹ (norm_frac_lt g hx)).comp x (hasFDerivAt_frac g hx)
  have h2 : (fun y : V K n => y) =ᶠ[𝓝 x] fun y => frac g⁻¹ (frac g y) := by
    have h3 : ∀ᶠ y : V K n in 𝓝 x, ‖y‖ < 1 := continuous_norm.continuousAt.eventually_lt_const hx
    filter_upwards [h3] with y hy
    rw [← frac_mul g⁻¹ g hy.le, inv_mul_cancel, frac_one]
  exact (h1.congr_of_eventuallyEq h2).unique (hasFDerivAt_id x)

theorem det_rmulMap_nonneg {c : K} (hc : c * c = -1) (q : K) :
    0 ≤ LinearMap.det (rmulMap q : V K n →ₗ[ℝ] V K n) := by
  refine detOfCommuteComplexStructure (V K n) (lmulMap c) (rmulMap q) ?_ ?_
  · ext v i
    change c * (c * v i) = -(v i)
    rw [← mul_assoc, hc, neg_one_mul]
  · ext v i
    change c * v i * q = c * (v i * q)
    rw [mul_assoc]

theorem det_dfracLeft_nonneg {c : K} (hc : c * c = -1) (g : hypGroup K n) (F : V K n) :
    0 ≤ LinearMap.det (dfracLeft g F) := by
  have hr : ∀ i (v : V K n), rowMap g.1.1 i (rmul v c) = rowMap g.1.1 i v * c := by
    intro i v
    simp only [rowMap_apply, rmul_apply, Finset.sum_mul, mul_assoc]
  refine detOfCommuteComplexStructure (V K n) (rmulMap c) (dfracLeft g F) ?_ ?_
  · ext v i
    change v i * c * c = -(v i)
    rw [mul_assoc, hc, mul_neg_one]
  · ext v i
    change dfracLeft g F (rmul v c) i = dfracLeft g F v i * c
    rw [dfracLeft_apply, dfracLeft_apply, hr, hr, sub_mul, mul_assoc]

/-- If `K` contains a square root of `-1`, the Jacobian of every element of the group is
positive. -/
theorem det_dfrac_pos {c : K} (hc : c * c = -1) (g : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) :
    0 < LinearMap.det (dfrac g x : V K n →ₗ[ℝ] V K n) := by
  have h1 : 0 ≤ LinearMap.det (dfrac g x : V K n →ₗ[ℝ] V K n) := by
    rw [dfrac, LinearMap.coe_toContinuousLinearMap, LinearMap.det_comp]
    exact mul_nonneg (det_rmulMap_nonneg hc _) (det_dfracLeft_nonneg hc g _)
  refine lt_of_le_of_ne h1 fun h0 => ?_
  have h2 : ((dfrac g⁻¹ (frac g x) : V K n →L[ℝ] V K n) : V K n →ₗ[ℝ] V K n) ∘ₗ
      (dfrac g x : V K n →ₗ[ℝ] V K n) = LinearMap.id := by
    rw [← ContinuousLinearMap.coe_comp, dfrac_inv_comp g hx]
    rfl
  have h3 := congrArg LinearMap.det h2
  rw [LinearMap.det_comp, ← h0, mul_zero, LinearMap.det_id] at h3
  exact zero_ne_one h3

theorem range_hypVal : Set.range (Hyp.val : Hyp K n → V K n) = Metric.ball 0 1 :=
  Subtype.range_val

theorem smoothAction (K : Type*) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
    [IsHypScalar K] (n : ℕ) : SmoothAction K n := by
  intro g
  refine ⟨fun y => frac g y, ?_, fun y => (Hyp.val_smul g y).symm⟩
  rw [range_hypVal]
  exact contDiffOn_frac g

theorem orientedAction_of_sq {c : K} (hc : c * c = -1) : OrientedAction K n := by
  intro g
  refine ⟨fun y => frac g y, ?_, fun y => (Hyp.val_smul g y).symm, fun y => ?_⟩
  · rw [range_hypVal]
    exact contDiffOn_frac g
  · rw [(hasFDerivAt_frac g y.norm_lt).fderiv]
    exact det_dfrac_pos hc g y.norm_lt

end Maps

theorem orientedAction_complex (n : ℕ) : OrientedAction ℂ n :=
  orientedAction_of_sq Complex.I_mul_I

theorem orientedAction_quaternion (n : ℕ) : OrientedAction (Quaternion ℝ) n := by
  refine orientedAction_of_sq (c := (⟨0, 1, 0, 0⟩ : Quaternion ℝ)) ?_
  ext <;> simp

end GroupApproximation.Taut
