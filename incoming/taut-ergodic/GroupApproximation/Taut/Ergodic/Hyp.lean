import GroupApproximation.Taut.Ergodic.Statement
import GroupApproximation.Taut.Model.Geodesic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The structures `NorthSouth` and `Rays` for the hyperbolic spaces

For a point `ξ` of the boundary let `u = (1, ξ)` and `v = (1, -ξ)`.  These are isotropic vectors of
the hyperbolic form.

* `axis ξ` doubles `u`, halves `v` and is the identity on the vectors orthogonal to both.  It is a
  translation along the geodesic from `-ξ` to `ξ`.
* For `w` orthogonal to `u` and `v` and a scalar `c` with `c + star c = form w w` the map
  `X ↦ X + w * form u X - u * (form w X + c * form u X)` preserves the form and fixes `u`.
  Conjugation by `axis ξ` divides `w` by `2` and `c` by `4`, so the powers contract it to the
  identity.  A suitable choice of `w` and `c` takes `-ξ` to any given point except `ξ`
  (`exists_unipotent`).

This gives `northSouth ξ`.  The rays of `rays Γ` are the geodesics `geo` from the centre.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set
open scoped Matrix RealInnerProductSpace Topology

namespace GroupApproximation.Taut.Ergodic

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-! ## Rules for the form -/

section Form

theorem star_form (X Y : Fin (n + 1) → K) : star (form X Y) = form Y X := by
  simp only [form, star_sub, star_mul, star_star, star_sum]

theorem form_add_right (X Y Z : Fin (n + 1) → K) : form X (Y + Z) = form X Y + form X Z := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

theorem form_add_left (X Y Z : Fin (n + 1) → K) : form (X + Y) Z = form X Z + form Y Z := by
  rw [← star_form, form_add_right, star_add, star_form, star_form]

theorem form_smul_right (r : ℝ) (X Y : Fin (n + 1) → K) : form X (r • Y) = r • form X Y := by
  simp only [form, Pi.smul_apply, mul_smul_comm, smul_sub, Finset.smul_sum]

theorem form_smul_left (r : ℝ) (X Y : Fin (n + 1) → K) : form (r • X) Y = r • form X Y := by
  rw [← star_form, form_smul_right, star_smul, star_trivial, star_form]

theorem form_neg_right (X Y : Fin (n + 1) → K) : form X (-Y) = -form X Y := by
  have h := form_smul_right (-1) X Y
  rwa [neg_one_smul, neg_one_smul] at h

theorem form_neg_left (X Y : Fin (n + 1) → K) : form (-X) Y = -form X Y := by
  rw [← star_form, form_neg_right, star_neg, star_form]

theorem form_sub_right (X Y Z : Fin (n + 1) → K) : form X (Y - Z) = form X Y - form X Z := by
  rw [sub_eq_add_neg, form_add_right, form_neg_right, ← sub_eq_add_neg]

theorem form_sub_left (X Y Z : Fin (n + 1) → K) : form (X - Y) Z = form X Z - form Y Z := by
  rw [sub_eq_add_neg, form_add_left, form_neg_left, ← sub_eq_add_neg]

theorem form_colMul_right (X Y : Fin (n + 1) → K) (c : K) :
    form X (colMul Y c) = form X Y * c := by
  simp only [form, colMul_apply, sub_mul, Finset.sum_mul, mul_assoc]

theorem form_colMul_left (X Y : Fin (n + 1) → K) (c : K) :
    form (colMul X c) Y = star c * form X Y := by
  rw [← star_form, form_colMul_right, star_mul, star_form]

/-- The matrix of the map `X ↦ u * form v X`. -/
def rk (u v : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦ u i * if j = 0 then star (v j) else -star (v j)

theorem rk_mulVec (u v X : Fin (n + 1) → K) : rk u v *ᵥ X = colMul u (form v X) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [rk, form, mul_sub, Finset.mul_sum, mul_assoc, sub_eq_add_neg]

/-- Two elements of the group are equal if they act in the same way on columns. -/
theorem ext_mulVec {g h : hypGroup K n} (H : ∀ X, g.1.1 *ᵥ X = h.1.1 *ᵥ X) : g = h :=
  Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun _ ↦ H _))

theorem mul_mulVec (g h : hypGroup K n) (X : Fin (n + 1) → K) :
    (g * h).1.1 *ᵥ X = g.1.1 *ᵥ (h.1.1 *ᵥ X) := (Matrix.mulVec_mulVec _ _ _).symm

end Form

/-! ## The translation along an axis -/

section Axis

variable {u v : Fin (n + 1) → K}

/-- The map that doubles `u` and halves `v`, on columns. -/
noncomputable def axCol (u v X : Fin (n + 1) → K) : Fin (n + 1) → K := fun i ↦
  X i + (1 / 2 : ℝ) • (u i * form v X) - (1 / 4 : ℝ) • (v i * form u X)

/-- The matrix of `axCol`. -/
noncomputable def axMat (u v : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  1 + (1 / 2 : ℝ) • rk u v - (1 / 4 : ℝ) • rk v u

theorem axMat_mulVec (X : Fin (n + 1) → K) : axMat u v *ᵥ X = axCol u v X := by
  rw [axMat, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, rk_mulVec, rk_mulVec]
  rfl

theorem axCol_apply (X : Fin (n + 1) → K) (i : Fin (n + 1)) : axCol u v X i =
    X i + (1 / 2 : ℝ) • (u i * form v X) - (1 / 4 : ℝ) • (v i * form u X) := rfl

theorem axCol_eq (X : Fin (n + 1) → K) : axCol u v X =
    X + (1 / 2 : ℝ) • colMul u (form v X) - (1 / 4 : ℝ) • colMul v (form u X) := rfl

theorem form_axCol_left (X T : Fin (n + 1) → K) : form (axCol u v X) T =
    form X T + (1 / 2 : ℝ) • (star (form v X) * form u T) -
      (1 / 4 : ℝ) • (star (form u X) * form v T) := by
  rw [axCol_eq, form_sub_left, form_add_left, form_smul_left, form_smul_left, form_colMul_left,
    form_colMul_left]

theorem form_axCol_right (T X : Fin (n + 1) → K) : form T (axCol u v X) =
    form T X + (1 / 2 : ℝ) • (form T u * form v X) - (1 / 4 : ℝ) • (form T v * form u X) := by
  rw [axCol_eq, form_sub_right, form_add_right, form_smul_right, form_smul_right,
    form_colMul_right, form_colMul_right]

theorem form_left_axCol (huu : form u u = 0) (huv : form u v = (2 : ℝ) • 1)
    (X : Fin (n + 1) → K) : form u (axCol u v X) = (1 / 2 : ℝ) • form u X := by
  rw [form_axCol_right, huu, huv, zero_mul, smul_zero, add_zero, smul_mul_assoc, one_mul]
  module

theorem form_right_axCol (hvv : form v v = 0) (hvu : form v u = (2 : ℝ) • 1)
    (X : Fin (n + 1) → K) : form v (axCol u v X) = (2 : ℝ) • form v X := by
  rw [form_axCol_right, hvv, hvu, zero_mul, smul_zero, sub_zero, smul_mul_assoc, one_mul]
  module

variable (huu : form u u = 0) (hvv : form v v = 0) (huv : form u v = (2 : ℝ) • 1)
  (hvu : form v u = (2 : ℝ) • 1)

include huu hvv huv hvu

theorem axCol_axCol (X : Fin (n + 1) → K) : axCol v u (axCol u v X) = X := by
  funext i
  rw [axCol_apply, form_left_axCol huu huv, form_right_axCol hvv hvu, axCol_apply, mul_smul_comm,
    mul_smul_comm]
  module

theorem form_axCol_axCol (X Y : Fin (n + 1) → K) :
    form (axCol u v X) (axCol u v Y) = form X Y := by
  rw [form_axCol_left, form_left_axCol huu huv, form_right_axCol hvv hvu, form_axCol_right,
    star_form, star_form, mul_smul_comm, mul_smul_comm]
  module

/-- The translation along the axis from `v` to `u`. -/
noncomputable def ax : hypGroup K n :=
  ⟨{ val := axMat u v
     inv := axMat v u
     val_inv := by
      refine Matrix.ext_of_mulVec_single fun i ↦ ?_
      rw [← Matrix.mulVec_mulVec, axMat_mulVec, axMat_mulVec, Matrix.one_mulVec,
        axCol_axCol hvv huu hvu huv]
     inv_val := by
      refine Matrix.ext_of_mulVec_single fun i ↦ ?_
      rw [← Matrix.mulVec_mulVec, axMat_mulVec, axMat_mulVec, Matrix.one_mulVec,
        axCol_axCol huu hvv huv hvu] },
    fun X Y ↦ by
      change form (axMat u v *ᵥ X) (axMat u v *ᵥ Y) = _
      rw [axMat_mulVec, axMat_mulVec, form_axCol_axCol huu hvv huv hvu]⟩

theorem ax_mulVec (X : Fin (n + 1) → K) :
    (ax huu hvv huv hvu).1.1 *ᵥ X = axCol u v X := axMat_mulVec X

theorem ax_inv : (ax huu hvv huv hvu)⁻¹ = ax hvv huu hvu huv := Subtype.ext (Units.ext rfl)

theorem ax_mulVec_left : (ax huu hvv huv hvu).1.1 *ᵥ u = colMul u ((2 : ℝ) • 1) := by
  rw [ax_mulVec]
  funext i
  rw [axCol_apply, huu, hvu, mul_zero, smul_zero, sub_zero, colMul_apply, mul_smul_comm,
    mul_one]
  module

theorem ax_mulVec_right : (ax huu hvv huv hvu).1.1 *ᵥ v = colMul v ((1 / 2 : ℝ) • 1) := by
  rw [ax_mulVec]
  funext i
  rw [axCol_apply, hvv, huv, mul_zero, smul_zero, add_zero, colMul_apply, mul_smul_comm,
    mul_smul_comm, mul_one]
  module

end Axis

/-! ## The unipotent elements that fix one end of the axis -/

section Unipotent

variable {u w : Fin (n + 1) → K} {c : K}

/-- The unipotent map with the parameters `w` and `c`, on columns. -/
def sgCol (u w : Fin (n + 1) → K) (c : K) (X : Fin (n + 1) → K) : Fin (n + 1) → K := fun i ↦
  X i + w i * form u X - u i * (form w X + c * form u X)

/-- The matrix of `sgCol`. -/
def sgMat (u w : Fin (n + 1) → K) (c : K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  1 + rk w u - rk u w - rk (colMul u c) u

theorem sgCol_apply (X : Fin (n + 1) → K) (i : Fin (n + 1)) : sgCol u w c X i =
    X i + w i * form u X - u i * (form w X + c * form u X) := rfl

theorem sgMat_mulVec (X : Fin (n + 1) → K) : sgMat u w c *ᵥ X = sgCol u w c X := by
  rw [sgMat, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, rk_mulVec,
    rk_mulVec, rk_mulVec]
  funext i
  rw [sgCol_apply, mul_add, ← sub_sub, ← mul_assoc]
  rfl

theorem sgCol_eq (X : Fin (n + 1) → K) : sgCol u w c X =
    X + colMul w (form u X) - colMul u (form w X + c * form u X) := rfl

theorem form_sgCol_left (X T : Fin (n + 1) → K) : form (sgCol u w c X) T =
    form X T + star (form u X) * form w T - star (form w X + c * form u X) * form u T := by
  rw [sgCol_eq, form_sub_left, form_add_left, form_colMul_left, form_colMul_left]

theorem form_sgCol_right (T X : Fin (n + 1) → K) : form T (sgCol u w c X) =
    form T X + form T w * form u X - form T u * (form w X + c * form u X) := by
  rw [sgCol_eq, form_sub_right, form_add_right, form_colMul_right, form_colMul_right]

theorem form_left_sgCol (huu : form u u = 0) (huw : form u w = 0) (X : Fin (n + 1) → K) :
    form u (sgCol u w c X) = form u X := by
  rw [form_sgCol_right, huu, huw, zero_mul, zero_mul, add_zero, sub_zero]

theorem form_right_sgCol (hwu : form w u = 0) (X : Fin (n + 1) → K) :
    form w (sgCol u w c X) = form w X + form w w * form u X := by
  rw [form_sgCol_right, hwu, zero_mul, sub_zero]

theorem form_swap {X Y : Fin (n + 1) → K} (h : form X Y = 0) : form Y X = 0 := by
  rw [← star_form, h, star_zero]

theorem sgCol_neg_sgCol (huu : form u u = 0) (huw : form u w = 0) (hc : c + star c = form w w)
    (X : Fin (n + 1) → K) : sgCol u (-w) (star c) (sgCol u w c X) = X := by
  funext i
  rw [sgCol_apply, form_neg_left, form_left_sgCol huu huw, form_right_sgCol (form_swap huw),
    sgCol_apply, ← hc, Pi.neg_apply]
  simp only [neg_mul, mul_add, add_mul, mul_neg, neg_add_rev]
  abel

theorem form_sgCol_sgCol (huu : form u u = 0) (huw : form u w = 0) (hc : c + star c = form w w)
    (X Y : Fin (n + 1) → K) : form (sgCol u w c X) (sgCol u w c Y) = form X Y := by
  rw [form_sgCol_left, form_left_sgCol huu huw, form_right_sgCol (form_swap huw), form_sgCol_right,
    ← hc, ← star_form w X, ← star_form u X]
  simp only [star_add, star_mul, mul_add, add_mul, mul_assoc]
  abel

theorem sgMat_neg_mul (huu : form u u = 0) (huw : form u w = 0) (hc : c + star c = form w w) :
    sgMat u (-w) (star c) * sgMat u w c = 1 := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [← Matrix.mulVec_mulVec, sgMat_mulVec, sgMat_mulVec, Matrix.one_mulVec,
    sgCol_neg_sgCol huu huw hc]

theorem sgMat_mul_neg (huu : form u u = 0) (huw : form u w = 0) (hc : c + star c = form w w) :
    sgMat u w c * sgMat u (-w) (star c) = 1 := by
  have h := sgMat_neg_mul (u := u) (w := -w) (c := star c) huu
    (by rw [form_neg_right, huw, neg_zero])
    (by rw [star_star, form_neg_left, form_neg_right, neg_neg, add_comm, hc])
  rwa [neg_neg, star_star] at h

theorem form_smul_smul (hc : c + star c = form w w) (t : ℝ) :
    t ^ 2 • c + star (t ^ 2 • c) = form (t • w) (t • w) := by
  rw [form_smul_left, form_smul_right, smul_smul, ← hc, star_smul, star_trivial, ← smul_add, sq]

variable (huu : form u u = 0) (huw : form u w = 0) (hc : c + star c = form w w)

/-- The unipotent element with the parameters `t w` and `t ^ 2 c`. -/
noncomputable def sg (t : ℝ) : hypGroup K n :=
  ⟨{ val := sgMat u (t • w) (t ^ 2 • c)
     inv := sgMat u (-(t • w)) (star (t ^ 2 • c))
     val_inv := sgMat_mul_neg huu (by rw [form_smul_right, huw, smul_zero]) (form_smul_smul hc t)
     inv_val := sgMat_neg_mul huu (by rw [form_smul_right, huw, smul_zero])
      (form_smul_smul hc t) },
    fun X Y ↦ by
      change form (sgMat u (t • w) (t ^ 2 • c) *ᵥ X) (sgMat u (t • w) (t ^ 2 • c) *ᵥ Y) = _
      rw [sgMat_mulVec, sgMat_mulVec, form_sgCol_sgCol huu
        (by rw [form_smul_right, huw, smul_zero]) (form_smul_smul hc t)]⟩

theorem sg_mulVec (t : ℝ) (X : Fin (n + 1) → K) :
    (sg huu huw hc t).1.1 *ᵥ X = sgCol u (t • w) (t ^ 2 • c) X := sgMat_mulVec X

theorem sg_zero : sg huu huw hc 0 = 1 := by
  refine ext_mulVec fun X ↦ ?_
  have h1 : (1 : hypGroup K n).1.1 *ᵥ X = X := Matrix.one_mulVec X
  have h2 : form (0 : Fin (n + 1) → K) X = 0 := by
    have h := form_smul_left (0 : ℝ) (0 : Fin (n + 1) → K) X
    rwa [zero_smul, zero_smul] at h
  rw [h1, sg_mulVec, zero_smul, zero_pow two_ne_zero, zero_smul]
  funext i
  simp [sgCol_apply, h2]

theorem continuous_sgMat {T : Type*} [TopologicalSpace T] {f : T → Fin (n + 1) → K} {k : T → K}
    (hf : Continuous f) (hk : Continuous k) : Continuous fun t ↦ sgMat u (f t) (k t) := by
  have hi : ∀ i, Continuous fun t ↦ f t i := fun i ↦ (continuous_apply i).comp hf
  have hrow : ∀ j : Fin (n + 1),
      Continuous fun t ↦ if j = 0 then star (f t j) else -star (f t j) := fun j ↦ by
    by_cases hj : j = 0
    · simp only [if_pos hj]
      exact continuous_star.comp (hi j)
    · simp only [if_neg hj]
      exact (continuous_star.comp (hi j)).neg
  refine continuous_matrix fun i j ↦ ?_
  change Continuous fun t ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j +
    f t i * (if j = 0 then star (u j) else -star (u j)) -
    u i * (if j = 0 then star (f t j) else -star (f t j)) -
    u i * k t * (if j = 0 then star (u j) else -star (u j))
  exact (((continuous_const.add ((hi i).mul continuous_const)).sub
    (continuous_const.mul (hrow j))).sub ((continuous_const.mul hk).mul continuous_const))

theorem continuous_sg : Continuous (sg huu huw hc) := by
  have h1 : Continuous fun t : ℝ ↦ t • w := continuous_id.smul continuous_const
  have h2 : Continuous fun t : ℝ ↦ t ^ 2 • c := (continuous_id.pow 2).smul continuous_const
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact continuous_sgMat h1 h2
  · exact continuous_sgMat h1.neg (continuous_star.comp h2)

/-- Conjugation by the translation halves the parameter. -/
theorem ax_inv_mul_sg_mul {v : Fin (n + 1) → K} (hvv : form v v = 0)
    (huv : form u v = (2 : ℝ) • 1) (hvu : form v u = (2 : ℝ) • 1) (hvw : form v w = 0) (t : ℝ) :
    (ax huu hvv huv hvu)⁻¹ * sg huu huw hc t * ax huu hvv huv hvu =
      sg huu huw hc (t * (1 / 2)) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  refine ext_mulVec fun X ↦ ?_
  have hwu := form_swap huw
  have hwv := form_swap hvw
  have h1 : form w (axCol u v X) = form w X := by
    rw [form_axCol_right, hwu, hwv, zero_mul, zero_mul, smul_zero, smul_zero, add_zero, sub_zero]
  have h2 : ∀ r : ℝ, form u (sgCol u (r • w) (r ^ 2 • c) X) = form u X := fun r ↦
    form_left_sgCol huu (by rw [form_smul_right, huw, smul_zero]) X
  have h3 : ∀ r : ℝ, form v (sgCol u (r • w) (r ^ 2 • c) X) =
      form v X - (2 : ℝ) • (r • form w X + r ^ 2 • (c * form u X)) := fun r ↦ by
    rw [form_sgCol_right, form_smul_right, hvw, smul_zero, zero_mul, add_zero, hvu, smul_mul_assoc,
      one_mul, form_smul_left, smul_mul_assoc]
  rw [mul_mulVec, mul_mulVec, ax_mulVec, ax_mulVec, sg_mulVec, sg_mulVec]
  funext i
  rw [sgCol_apply, form_left_axCol huu huv, form_smul_left, h1, axCol_apply, axCol_apply, h2, h3,
    sgCol_apply, form_smul_left]
  simp only [Pi.smul_apply, smul_mul_assoc, mul_smul_comm, mul_add, mul_sub]
  module

end Unipotent

/-! ## The points of the boundary -/

section Boundary

/-- The other end of the geodesic from `ξ` through the centre. -/
noncomputable def antipode (ξ : Bdry K n) : Bdry K n :=
  Bdry.mk (-(ξ : V K n)) (by rw [norm_neg, ξ.norm_eq])

theorem val_antipode (ξ : Bdry K n) : (antipode ξ : V K n) = -(ξ : V K n) := rfl

theorem antipode_antipode (ξ : Bdry K n) : antipode (antipode ξ) = ξ :=
  Bdry.ext (by rw [val_antipode, val_antipode, neg_neg])

theorem ne_antipode (ξ : Bdry K n) : ξ ≠ antipode ξ := fun h ↦ by
  have h1 : (ξ : V K n) = -(ξ : V K n) := congrArg Bdry.val h
  have h2 : (2 : ℝ) • (ξ : V K n) = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    exact neg_add_cancel _
  have h3 : ‖(2 : ℝ) • (ξ : V K n)‖ = 2 := by
    rw [norm_smul, ξ.norm_eq, mul_one, Real.norm_of_nonneg zero_le_two]
  rw [h2, norm_zero] at h3
  exact two_ne_zero h3.symm

theorem hdot_self_eq_one (ξ : Bdry K n) : hdot (ξ : V K n) ξ = 1 := by
  rw [hdot_self, ξ.norm_eq, one_pow, one_smul]

theorem form_lift_self (ξ : Bdry K n) : form (lift (ξ : V K n)) (lift ξ) = 0 := by
  rw [form_lift, hdot_self_eq_one, sub_self]

theorem form_lift_antipode (ξ : Bdry K n) :
    form (lift (ξ : V K n)) (lift (antipode ξ)) = (2 : ℝ) • 1 := by
  rw [form_lift, val_antipode, hdot_neg_right, hdot_self_eq_one, sub_neg_eq_add, two_smul]

theorem form_antipode_lift (ξ : Bdry K n) :
    form (lift (antipode ξ : V K n)) (lift ξ) = (2 : ℝ) • 1 := by
  rw [form_lift, val_antipode, hdot_neg_left, hdot_self_eq_one, sub_neg_eq_add, two_smul]

theorem form_lift_ne_zero {ξ b : Bdry K n} (hb : b ≠ ξ) :
    form (lift (ξ : V K n)) (lift b) ≠ 0 := fun h ↦ by
  rw [form_lift] at h
  have h1 : ⟪(ξ : V K n), b⟫ = 1 := by
    rw [← inner_one_hdot, ← sub_eq_zero.1 h, real_inner_self_eq_norm_sq, norm_one, one_pow]
  have h2 := norm_sub_sq_real (ξ : V K n) b
  rw [h1, ξ.norm_eq, b.norm_eq] at h2
  have h3 : ‖(ξ : V K n) - b‖ ^ 2 = 0 := by
    rw [h2]
    norm_num
  exact hb (Bdry.ext (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3))).symm)

theorem smul_eq_of_mulVec {g : hypGroup K n} {ξ η : Bdry K n} {c : K} (hc : c ≠ 0)
    (h : g.1.1 *ᵥ lift (ξ : V K n) = colMul (lift (η : V K n)) c) : g • ξ = η :=
  Bdry.ext (by rw [Bdry.val_smul, frac, h, proj_colMul _ hc, proj_lift])

theorem smul_one_ne_zero {r : ℝ} (hr : r ≠ 0) : r • (1 : K) ≠ 0 := smul_ne_zero hr one_ne_zero

/-- The translation along the geodesic that ends at `ξ`. -/
noncomputable def axis (ξ : Bdry K n) : hypGroup K n :=
  ax (form_lift_self ξ) (form_lift_self (antipode ξ)) (form_lift_antipode ξ) (form_antipode_lift ξ)

theorem axis_smul (ξ : Bdry K n) : axis ξ • ξ = ξ :=
  smul_eq_of_mulVec (smul_one_ne_zero two_ne_zero) (ax_mulVec_left _ _ _ _)

theorem axis_smul_antipode (ξ : Bdry K n) : axis ξ • antipode ξ = antipode ξ :=
  smul_eq_of_mulVec (smul_one_ne_zero (by norm_num)) (ax_mulVec_right _ _ _ _)

theorem axis_antipode (ξ : Bdry K n) : axis (antipode ξ) = (axis ξ)⁻¹ := by
  refine ext_mulVec fun X ↦ ?_
  rw [axis, axis, ax_inv, ax_mulVec, ax_mulVec, antipode_antipode]

/-- Every point `b ≠ ξ` is the image of `-ξ` under an element that fixes `ξ` and is contracted by
the translation along the axis. -/
theorem exists_unipotent (ξ b : Bdry K n) (hb : b ≠ ξ) :
    ∃ s : hypGroup K n, s • ξ = ξ ∧ s • antipode ξ = b ∧
      Tendsto (fun k : ℕ ↦ (axis ξ ^ k)⁻¹ * s * axis ξ ^ k) atTop (𝓝 1) := by
  have huu := form_lift_self ξ
  have hvv := form_lift_self (antipode ξ)
  have huv := form_lift_antipode ξ
  have hvu := form_antipode_lift ξ
  have hδ := form_lift_ne_zero hb
  have hββ := form_lift_self b
  have hax : axis ξ = ax huu hvv huv hvu := rfl
  have hξ : ∀ g : hypGroup K n, g.1.1 *ᵥ lift (ξ : V K n) = lift (ξ : V K n) → g • ξ = ξ :=
    fun g hg ↦ smul_eq_of_mulVec one_ne_zero (hg.trans (funext fun i ↦ (mul_one _).symm))
  -- the vector over `b`, scaled so that its product with `(1, ξ)` is `2`
  obtain ⟨y, hy⟩ : ∃ y, y = colMul (lift (b : V K n))
      ((2 : ℝ) • (form (lift (ξ : V K n)) (lift b))⁻¹) := ⟨_, rfl⟩
  have hby : ∀ g : hypGroup K n, g.1.1 *ᵥ lift (antipode ξ : V K n) = y → g • antipode ξ = b :=
    fun g hg ↦ smul_eq_of_mulVec
      (smul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (inv_ne_zero hδ)) (hg.trans hy)
  have huy : form (lift (ξ : V K n)) y = (2 : ℝ) • 1 := by
    rw [hy, form_colMul_right, mul_smul_comm, mul_inv_cancel₀ hδ]
  have hyy : form y y = 0 := by
    rw [hy, form_colMul_right, form_colMul_left, hββ, mul_zero, zero_mul]
  generalize lift (ξ : V K n) = u at *
  generalize lift (antipode ξ : V K n) = v at *
  -- the two parameters
  obtain ⟨c, hc⟩ : ∃ c, c = -((1 / 4 : ℝ) • form v y) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (1 / 2 : ℝ) • (y - v) + colMul u c := ⟨_, rfl⟩
  have hyu : form y u = (2 : ℝ) • 1 := by
    rw [← star_form, huy, star_smul, star_trivial, star_one]
  have huw : form u w = 0 := by
    rw [hw, form_add_right, form_smul_right, form_sub_right, huy, huv, sub_self, smul_zero,
      form_colMul_right, huu, zero_mul, add_zero]
  have hvw : form v w = 0 := by
    rw [hw, form_add_right, form_smul_right, form_sub_right, hvv, sub_zero, form_colMul_right, hvu,
      smul_mul_assoc, one_mul, hc]
    module
  have hyw : form y w = -((1 / 2 : ℝ) • star (form v y)) - (1 / 2 : ℝ) • form v y := by
    rw [hw, form_add_right, form_smul_right, form_sub_right, hyy, ← star_form v y,
      form_colMul_right, hyu, smul_mul_assoc, one_mul, hc]
    module
  have hwy : form w y = -((1 / 2 : ℝ) • form v y) - (1 / 2 : ℝ) • star (form v y) := by
    rw [← star_form, hyw]
    simp only [star_sub, star_neg, star_smul, star_trivial, star_star]
  have hww : form w w = (1 / 2 : ℝ) • form w y := by
    calc form w w = form w ((1 / 2 : ℝ) • (y - v) + colMul u c) := by rw [← hw]
      _ = (1 / 2 : ℝ) • form w y := by
        rw [form_add_right, form_smul_right, form_sub_right, form_colMul_right, form_swap hvw,
          form_swap huw, sub_zero, zero_mul, add_zero]
  have hcw : c + star c = form w w := by
    rw [hww, hwy, hc, star_neg, star_smul, star_trivial]
    module
  refine ⟨sg huu huw hcw 1, hξ _ ?_, hby _ ?_, ?_⟩
  · rw [sg_mulVec]
    funext i
    simp [sgCol_apply, form_smul_left, form_swap huw, huu]
  · rw [sg_mulVec, one_smul, one_pow, one_smul]
    funext i
    rw [sgCol_apply, form_swap hvw, huv, zero_add, mul_smul_comm, mul_one, mul_smul_comm, mul_one,
      mul_smul_comm, hw]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, colMul_apply]
    module
  · have h1 : ∀ k : ℕ, (axis ξ ^ k)⁻¹ * sg huu huw hcw 1 * axis ξ ^ k =
        sg huu huw hcw ((1 / 2) ^ k) := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, inv_one, one_mul, mul_one]
      | succ k ih =>
        have h2 : (axis ξ ^ (k + 1))⁻¹ * sg huu huw hcw 1 * axis ξ ^ (k + 1) =
            (axis ξ)⁻¹ * ((axis ξ ^ k)⁻¹ * sg huu huw hcw 1 * axis ξ ^ k) * axis ξ := by
          rw [pow_succ, mul_inv_rev]
          simp only [mul_assoc]
        rw [h2, ih, hax, ax_inv_mul_sg_mul huu huw hcw hvv huv hvu hvw, ← pow_succ]
    have h2 : Tendsto (sg huu huw hcw) (𝓝 0) (𝓝 1) := by
      have h := (continuous_sg huu huw hcw).tendsto 0
      rwa [sg_zero] at h
    have h3 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (h2.comp h3).congr fun k ↦ (h1 k).symm

/-- **The translation along an axis and the unipotent elements that it contracts.** -/
noncomputable def northSouth (ξ : Bdry K n) : NorthSouth (hypGroup K n) (Bdry K n) where
  a := axis ξ
  p := ξ
  q := antipode ξ
  ne := ne_antipode ξ
  smul_p := axis_smul ξ
  smul_q := axis_smul_antipode ξ
  exists_fix_p b hb := exists_unipotent ξ b hb
  exists_fix_q b hb := by
    obtain ⟨s, h1, h2, h3⟩ := exists_unipotent (antipode ξ) b hb
    rw [antipode_antipode] at h2
    refine ⟨s, h1, h2, h3.congr fun k ↦ ?_⟩
    rw [axis_antipode, inv_pow, inv_inv]

end Boundary

/-! ## The rays from the centre -/

section Rays

theorem continuous_geo : Continuous fun x : Bdry K n × ℝ ↦ geo x.1 x.2 := by
  have h : Continuous Real.tanh := by
    have h1 : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [h1]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  exact Hyp.isOpenEmbedding_val.isInducing.continuous_iff.2
    ((h.comp continuous_snd).smul (Bdry.continuous_val.comp continuous_fst))

theorem coshD_smul_left (g : hypGroup K n) (x z : Hyp K n) : coshD (g • x) z =
    ‖form (g.1.1 *ᵥ (ch (x : V K n) • lift (x : V K n))) (ch (z : V K n) • lift (z : V K n))‖ := by
  rw [Matrix.mulVec_smul, mulVec_lift g x.norm_lt.le, form_smul_left, form_smul_right,
    form_colMul_left, form_lift, coshD, Hyp.val_smul, ch_frac g x.norm_lt, norm_smul, norm_smul,
    norm_mul, norm_star_eq, Real.norm_of_nonneg (ch_pos x.norm_lt).le,
    Real.norm_of_nonneg (ch_pos z.norm_lt).le]
  ring

/-- The point of the hyperboloid over `geo ξ t`. -/
theorem ch_smul_lift_geo (ξ : Bdry K n) (t : ℝ) :
    ch (geo ξ t : V K n) • lift (geo ξ t : V K n) =
      (Real.exp t / 2) • lift (ξ : V K n) + (Real.exp (-t) / 2) • lift (antipode ξ : V K n) := by
  have hs : Real.cosh t * Real.tanh t = Real.exp t / 2 - Real.exp (-t) / 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, mul_div_assoc', mul_div_cancel_left₀ _ (Real.cosh_pos t).ne',
      Real.sinh_eq, sub_div]
  have hc : Real.cosh t = Real.exp t / 2 + Real.exp (-t) / 2 := by rw [Real.cosh_eq, add_div]
  rw [ch_geo]
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Pi.smul_apply, Pi.add_apply, lift_zero]
    rw [hc, add_smul]
  · simp only [Pi.smul_apply, Pi.add_apply, lift_succ, val_geo, val_antipode, PiLp.smul_apply,
      PiLp.neg_apply, smul_neg, smul_smul]
    rw [hs, sub_smul, sub_eq_add_neg]

theorem norm_form_smul_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X Y : Fin (n + 1) → K) :
    ‖form (a • X) (b • Y)‖ = a * b * ‖form X Y‖ := by
  rw [form_smul_left, form_smul_right, norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb, mul_assoc]

/-- The image of the ray to `b` under `g` is asymptotic to the ray to `g b`. -/
theorem exists_shift (g : hypGroup K n) (b : Bdry K n) : ∃ s : ℝ,
    Tendsto (fun t : ℝ ↦ dist (g • geo b t) (geo (g • b) (t + s))) atTop (𝓝 0) := by
  have hd0 : den g (b : V K n) ≠ 0 := den_ne_zero g b.norm_eq.le
  have hdn : 0 < ‖den g (b : V K n)‖ := norm_pos_iff.2 hd0
  have h1 : g.1.1 *ᵥ lift (b : V K n) =
      colMul (lift ((g • b : Bdry K n) : V K n)) (den g b) := mulVec_lift g b.norm_eq.le
  have hrp : form (g.1.1 *ᵥ lift (antipode b : V K n)) (lift ((g • b : Bdry K n) : V K n)) *
      den g b = (2 : ℝ) • 1 := by
    rw [← form_colMul_right, ← h1, form_mulVec, form_antipode_lift]
  have hpp := form_lift_self (g • b)
  have hpq := form_lift_antipode (g • b)
  have hcol : ∀ t s : ℝ, coshD (g • geo b t) (geo (g • b) (t + s)) =
      ‖form ((Real.exp t / 2) • g.1.1 *ᵥ lift (b : V K n) +
          (Real.exp (-t) / 2) • g.1.1 *ᵥ lift (antipode b : V K n))
        ((Real.exp (t + s) / 2) • lift ((g • b : Bdry K n) : V K n) +
          (Real.exp (-(t + s)) / 2) • lift (antipode (g • b) : V K n))‖ := fun t s ↦ by
    rw [coshD_smul_left, ch_smul_lift_geo, ch_smul_lift_geo, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
  rw [h1] at hcol
  generalize lift ((g • b : Bdry K n) : V K n) = p at *
  generalize lift (antipode (g • b) : V K n) = q at *
  generalize g.1.1 *ᵥ lift (antipode b : V K n) = r at *
  generalize den g (b : V K n) = d at *
  have h2 : ‖(2 : ℝ) • (1 : K)‖ = 2 := by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg zero_le_two]
  have hn1 : ‖form (colMul p d) p‖ = 0 := by rw [form_colMul_left, hpp, mul_zero, norm_zero]
  have hn2 : ‖form (colMul p d) q‖ = ‖d‖ * 2 := by
    rw [form_colMul_left, hpq, norm_mul, norm_star_eq, h2]
  have hn3 : ‖form r p‖ * ‖d‖ = 2 := by rw [← norm_mul, hrp, h2]
  have hes : Real.exp (Real.log ‖d‖) = ‖d‖ := Real.exp_log hdn
  refine ⟨Real.log ‖d‖, ?_⟩
  generalize Real.log ‖d‖ = s at *
  -- the hyperbolic cosine of the distance is at most `1` plus something small
  have hle : ∀ t : ℝ, coshD (g • geo b t) (geo (g • b) (t + s)) ≤
      1 + Real.exp (-t) / 2 * (Real.exp (-(t + s)) / 2) * ‖form r q‖ := fun t ↦ by
    have he : ∀ x : ℝ, 0 ≤ Real.exp x / 2 := fun x ↦ by positivity
    have e1 : Real.exp t * Real.exp (-(t + s)) * ‖d‖ = 1 := by
      rw [← hes, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    have e2 : Real.exp (-t) * Real.exp (t + s) = ‖d‖ := by
      rw [← hes, ← Real.exp_add]
      congr 1
      ring
    rw [hcol, form_add_left, form_add_right, form_add_right]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    rw [norm_form_smul_smul (he _) (he _), norm_form_smul_smul (he _) (he _),
      norm_form_smul_smul (he _) (he _), norm_form_smul_smul (he _) (he _), hn1, hn2]
    refine le_of_eq ?_
    have e3 : Real.exp (-t) / 2 * (Real.exp (t + s) / 2) * ‖form r p‖ = 1 / 2 := by
      calc Real.exp (-t) / 2 * (Real.exp (t + s) / 2) * ‖form r p‖
          = Real.exp (-t) * Real.exp (t + s) * ‖form r p‖ / 4 := by ring
        _ = ‖form r p‖ * ‖d‖ / 4 := by rw [e2, mul_comm]
        _ = 1 / 2 := by
          rw [hn3]
          norm_num
    have e4 : Real.exp t / 2 * (Real.exp (-(t + s)) / 2) * (‖d‖ * 2) = 1 / 2 := by
      calc Real.exp t / 2 * (Real.exp (-(t + s)) / 2) * (‖d‖ * 2)
          = Real.exp t * Real.exp (-(t + s)) * ‖d‖ / 2 := by ring
        _ = 1 / 2 := by rw [e1]
    rw [e3, e4]
    ring
  have hlim : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t) / 2 * (Real.exp (-(t + s)) / 2) *
      ‖form r q‖) atTop (𝓝 1) := by
    have h3 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h4 : Tendsto (fun t : ℝ ↦ Real.exp (-(t + s))) atTop (𝓝 0) :=
      h3.comp (tendsto_atTop_add_const_right _ s tendsto_id)
    have h5 := (((h3.div_const 2).mul (h4.div_const 2)).mul_const ‖form r q‖).const_add 1
    rwa [zero_div, zero_mul, zero_mul, add_zero] at h5
  have hcosh : Tendsto (fun t : ℝ ↦ coshD (g • geo b t) (geo (g • b) (t + s))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ one_le_coshD _ _) hle
  have harc : Tendsto Real.arcosh (𝓝[Ici 1] 1) (𝓝 0) := by
    have h3 : Tendsto Real.arcosh (𝓝[Ici 1] 1) (𝓝 (Real.arcosh 1)) :=
      Real.continuousOn_arcosh 1 (mem_Ici.2 le_rfl)
    rwa [(Real.arcosh_eq_zero_iff le_rfl).2 rfl] at h3
  exact harc.comp (tendsto_nhdsWithin_iff.2
    ⟨hcosh, Eventually.of_forall fun _ ↦ one_le_coshD _ _⟩)

/-- **The rays from the centre**, for a subgroup of the group of the hyperbolic form. -/
noncomputable def rays (Γ : Subgroup (hypGroup K n)) : Rays Γ (Hyp K n) (Bdry K n) where
  ray := geo
  continuous_ray := continuous_geo
  asymptotic g b := exists_shift (g : hypGroup K n) b

end Rays

end GroupApproximation.Taut.Ergodic
