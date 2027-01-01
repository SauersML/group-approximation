/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Metric
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The group acts by linear maps of `K × K ^ n` with determinant `1` or `-1`

`linAct g` is the matrix `g` as a real linear map of `K × K ^ n`. It preserves the real quadratic form
`‖a‖ ^ 2 - ‖x‖ ^ 2`, so its determinant has absolute value `1`. The projection
`coneProj (a, x) = x * a⁻¹` takes the region `0 < ‖a‖ ^ 2 - ‖x‖ ^ 2 < 1` to the unit ball and turns
`linAct g` into the action of `g` by fractional maps.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut

/-- A linear map that preserves a nondegenerate bilinear form has determinant `1` or `-1`. -/
theorem abs_det_eq_one_of_bilin {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ x, (∀ y, B x y = 0) → x = 0) (T : E →ₗ[ℝ] E)
    (hT : ∀ x y, B (T x) (T y) = B x y) : |LinearMap.det T| = 1 := by
  have hinj : Function.Injective (B : E →ₗ[ℝ] Module.Dual ℝ E) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => hB x fun y => ?_
    rw [hx, LinearMap.zero_apply]
  let Φ : E ≃ₗ[ℝ] Module.Dual ℝ E :=
    LinearMap.linearEquivOfInjective B hinj Subspace.dual_finrank_eq.symm
  have hΦ : ∀ x y, Φ x y = B x y := fun x y => rfl
  have h1 : ((Φ.symm : Module.Dual ℝ E →ₗ[ℝ] E) ∘ₗ T.dualMap ∘ₗ
      (Φ.symm.symm : E →ₗ[ℝ] Module.Dual ℝ E)) ∘ₗ T = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change Φ.symm (T.dualMap (Φ (T x))) = x
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.dualMap_apply, hΦ, hΦ, hT]
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_dualMap, LinearMap.det_id] at h2
  rcases mul_self_eq_one_iff.1 h2 with h | h <;> simp [h]

section Linear

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

/-- A pair `(a, x)` as a column of length `n + 1`. -/
def toCol (p : K × V K n) : Fin (n + 1) → K := Fin.cons p.1 fun i => p.2 i

@[simp] theorem toCol_zero (p : K × V K n) : toCol p 0 = p.1 := rfl

@[simp] theorem tl_toCol (p : K × V K n) : tl (toCol p) = p.2 := rfl

variable [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]

/-- The linear map of `K × K ^ n` given by an element of the group. -/
def linAct (g : hypGroup K n) : K × V K n →ₗ[ℝ] K × V K n where
  toFun p := ((g.1.1 *ᵥ toCol p) 0, tl (g.1.1 *ᵥ toCol p))
  map_add' p p' := by
    have h : toCol (p + p') = toCol p + toCol p' := by
      funext i
      refine Fin.cases rfl (fun i => rfl) i
    rw [h, Matrix.mulVec_add]
    rfl
  map_smul' r p := by
    have h : toCol (r • p) = r • toCol p := by
      funext i
      refine Fin.cases rfl (fun i => rfl) i
    rw [h, Matrix.mulVec_smul]
    rfl

theorem toCol_linAct (g : hypGroup K n) (p : K × V K n) :
    toCol (linAct g p) = g.1.1 *ᵥ toCol p := by
  funext i
  refine Fin.cases rfl (fun i => rfl) i

/-- The real part of the hyperbolic form on `K × K ^ n`. -/
noncomputable def reForm : K × V K n →ₗ[ℝ] K × V K n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p p' => ⟪p.1, p'.1⟫ - ⟪p.2, p'.2⟫)
    (fun p p' r => by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
      ring)
    (fun c p r => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
      ring)
    (fun p r r' => by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring)
    (fun c p r => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]
      ring)

theorem reForm_apply (p p' : K × V K n) : reForm p p' = ⟪p.1, p'.1⟫ - ⟪p.2, p'.2⟫ := by
  rw [reForm, LinearMap.mk₂_apply]

theorem inner_one_form (p p' : K × V K n) :
    ⟪(1 : K), form (toCol p) (toCol p')⟫ = reForm p p' := by
  rw [form_eq, inner_sub_right, inner_one_star_mul, inner_one_hdot, reForm_apply]
  rfl

theorem reForm_linAct (g : hypGroup K n) (p p' : K × V K n) :
    reForm (linAct g p) (linAct g p') = reForm p p' := by
  rw [← inner_one_form, toCol_linAct, toCol_linAct, form_mulVec, inner_one_form]

theorem abs_det_linAct (g : hypGroup K n) : |LinearMap.det (linAct g)| = 1 := by
  refine abs_det_eq_one_of_bilin reForm (fun p hp => ?_) _ (reForm_linAct g)
  have h := hp (p.1, -p.2)
  rw [reForm_apply, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have h1 : ‖p.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  have h2 : ‖p.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  exact Prod.ext (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1))
    (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))

/-- The region `0 < q < 1`. -/
def coneRegion (K : Type*) [NormedDivisionRing K] (n : ℕ) : Set (K × V K n) :=
  {p | 0 < ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 ∧ ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 < 1}

/-- The projection of `K × K ^ n` to `K ^ n`. -/
noncomputable def coneProj (p : K × V K n) : V K n := rmul p.2 p.1⁻¹

theorem coneProj_eq (p : K × V K n) : coneProj p = proj (toCol p) := rfl

theorem fst_ne_zero {p : K × V K n} (hp : p ∈ coneRegion K n) : p.1 ≠ 0 := fun h => by
  have h1 := hp.1
  rw [h, norm_zero] at h1
  nlinarith [sq_nonneg ‖p.2‖]

theorem norm_coneProj_lt {p : K × V K n} (hp : p ∈ coneRegion K n) : ‖coneProj p‖ < 1 := by
  have h0 := norm_pos_iff.2 (fst_ne_zero hp)
  rw [coneProj, norm_rmul, norm_inv, ← div_eq_mul_inv, div_lt_one h0]
  exact lt_of_pow_lt_pow_left₀ 2 h0.le (by linarith [hp.1])

theorem linAct_mem (g : hypGroup K n) (p : K × V K n) :
    linAct g p ∈ coneRegion K n ↔ p ∈ coneRegion K n := by
  have h := reForm_linAct g p p
  simp only [reForm_apply, real_inner_self_eq_norm_sq] at h
  simp only [coneRegion, Set.mem_setOf_eq, h]

theorem coneProj_linAct (g : hypGroup K n) {p : K × V K n} (hp : p ∈ coneRegion K n) :
    coneProj (linAct g p) = frac g (coneProj p) := by
  have h0 : toCol p 0 ≠ 0 := fst_ne_zero hp
  rw [coneProj_eq, toCol_linAct, ← colMul_lift_proj (toCol p) h0, mulVec_colMul,
    proj_colMul _ h0]
  rfl

end Linear

end QuaternionicCayleyMERigidity.Lib.Taut
