/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Space
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

/-!
# The boosts: the group is transitive on hyperbolic space

For a point `x` of the ball let `s = (1 - ‖x‖ ^ 2) ^ (-1/2)`. The matrix with first row `s (1, x*)`,
first column `s (1, x)` and remaining block `1 + s ^ 2 / (1 + s) x x*` preserves the hyperbolic form,
its inverse is the one for `-x`, and it takes the centre to `x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

/-- The part of a column of length `n + 1` after its first entry. -/
def tl (X : Fin (n + 1) → K) : V K n := WithLp.toLp 2 fun i => X i.succ

@[simp] theorem tl_apply (X : Fin (n + 1) → K) (i : Fin n) : tl X i = X i.succ := rfl

/-- `(1 - ‖x‖ ^ 2) ^ (-1/2)`, the hyperbolic cosine of the distance of `x` from the centre. -/
noncomputable def ch (x : V K n) : ℝ := (√(1 - ‖x‖ ^ 2))⁻¹

theorem one_sub_norm_sq_pos {x : V K n} (hx : ‖x‖ < 1) : 0 < 1 - ‖x‖ ^ 2 := by
  nlinarith [norm_nonneg x]

theorem ch_pos {x : V K n} (hx : ‖x‖ < 1) : 0 < ch x :=
  inv_pos.2 (Real.sqrt_pos.2 (one_sub_norm_sq_pos hx))

theorem norm_sq_eq_ch {x : V K n} (hx : ‖x‖ < 1) : ‖x‖ ^ 2 = 1 - (ch x)⁻¹ ^ 2 := by
  rw [ch, inv_inv, Real.sq_sqrt (one_sub_norm_sq_pos hx).le]
  ring

@[simp] theorem ch_neg (x : V K n) : ch (-x) = ch x := by simp [ch]

@[simp] theorem ch_zero : ch (0 : V K n) = 1 := by simp [ch]

variable [StarRing K]

theorem form_eq (X Y : Fin (n + 1) → K) : form X Y = star (X 0) * Y 0 - hdot (tl X) (tl Y) := rfl

variable [InnerProductSpace ℝ K]

/-- The boost, applied to a column. -/
noncomputable def boostCol (x : V K n) (X : Fin (n + 1) → K) : Fin (n + 1) → K :=
  Fin.cons (ch x • (X 0 + hdot x (tl X))) fun i =>
    x i * (ch x • X 0 + (ch x ^ 2 / (1 + ch x)) • hdot x (tl X)) + X i.succ

theorem boostCol_zero (x : V K n) (X : Fin (n + 1) → K) :
    boostCol x X 0 = ch x • (X 0 + hdot x (tl X)) := rfl

theorem tl_boostCol (x : V K n) (X : Fin (n + 1) → K) :
    tl (boostCol x X) =
      rmul x (ch x • X 0 + (ch x ^ 2 / (1 + ch x)) • hdot x (tl X)) + tl X := rfl

/-- The matrix of the boost. -/
noncomputable def boostMat (x : V K n) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    (Fin.cons (Fin.cons (ch x • (1 : K)) fun j => ch x • star (x j)) fun i =>
      Fin.cons (ch x • x i) fun j =>
        (if i = j then 1 else 0) + (ch x ^ 2 / (1 + ch x)) • (x i * star (x j)) :
      Fin (n + 1) → Fin (n + 1) → K) i j

variable [IsHypScalar K]

theorem boostMat_mulVec (x : V K n) (X : Fin (n + 1) → K) :
    boostMat x *ᵥ X = boostCol x X := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [boostMat, boostCol_zero, hdot, Finset.smul_sum, smul_add, smul_mul_assoc]
  · simp [boostMat, boostCol, hdot, add_mul, mul_add, Finset.sum_add_distrib, Finset.smul_sum,
      Finset.mul_sum, mul_assoc, smul_mul_assoc, mul_smul_comm]
    abel

theorem hdot_tl_boostCol {x : V K n} (hx : ‖x‖ < 1) (X : Fin (n + 1) → K) :
    hdot x (tl (boostCol x X)) =
      (ch x * (1 - (ch x)⁻¹ ^ 2)) • X 0 + ch x • hdot x (tl X) := by
  have hs := ch_pos hx
  have hs' : 1 + ch x ≠ 0 := by positivity
  rw [tl_boostCol, hdot_add_right, hdot_rmul_right, hdot_self, norm_sq_eq_ch hx, smul_mul_assoc,
    one_mul]
  match_scalars <;> field_simp
  ring

theorem boostCol_neg_boostCol {x : V K n} (hx : ‖x‖ < 1) (X : Fin (n + 1) → K) :
    boostCol (-x) (boostCol x X) = X := by
  have hs := ch_pos hx
  have hs' : 1 + ch x ≠ 0 := by positivity
  have h := hdot_tl_boostCol hx X
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [boostCol_zero, ch_neg, hdot_neg_left, h, boostCol_zero]
    match_scalars <;> field_simp <;> ring
  · change (-x) i * (ch (-x) • boostCol x X 0 +
      (ch (-x) ^ 2 / (1 + ch (-x))) • hdot (-x) (tl (boostCol x X))) + tl (boostCol x X) i = _
    rw [ch_neg, hdot_neg_left, h, boostCol_zero, tl_boostCol]
    simp only [PiLp.neg_apply, PiLp.add_apply, rmul_apply, tl_apply, neg_mul, mul_add,
      mul_smul_comm, smul_add, mul_neg, smul_neg]
    match_scalars <;> field_simp <;> ring

theorem form_boostCol {x : V K n} (hx : ‖x‖ < 1) (X Y : Fin (n + 1) → K) :
    form (boostCol x X) (boostCol x Y) = form X Y := by
  have hs := ch_pos hx
  have hs' : 1 + ch x ≠ 0 := by positivity
  rw [form_eq, form_eq, tl_boostCol x X, hdot_add_left, hdot_rmul_left, hdot_tl_boostCol hx,
    tl_boostCol, hdot_add_right, hdot_rmul_right, ← star_hdot x (tl X), boostCol_zero,
    boostCol_zero]
  simp only [star_add, star_smul, star_trivial, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_add]
  match_scalars <;> field_simp <;> ring

/-- The boost: an element of the group that takes the centre to `x`. -/
noncomputable def boost (x : Hyp K n) : hypGroup K n :=
  ⟨{ val := boostMat (x : V K n)
     inv := boostMat (-(x : V K n))
     val_inv := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [← Matrix.mulVec_mulVec, boostMat_mulVec, boostMat_mulVec, Matrix.one_mulVec]
      have h := boostCol_neg_boostCol (x := -(x : V K n)) (by simpa using x.norm_lt)
        (Pi.single i 1)
      rwa [neg_neg] at h
     inv_val := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [← Matrix.mulVec_mulVec, boostMat_mulVec, boostMat_mulVec, Matrix.one_mulVec,
        boostCol_neg_boostCol x.norm_lt] },
    fun X Y => by
      change form (boostMat (x : V K n) *ᵥ X) (boostMat (x : V K n) *ᵥ Y) = _
      rw [boostMat_mulVec, boostMat_mulVec, form_boostCol x.norm_lt]⟩

theorem boost_mulVec (x : Hyp K n) (X : Fin (n + 1) → K) :
    (boost x).1.1 *ᵥ X = boostCol (x : V K n) X := boostMat_mulVec _ _

theorem boost_inv_mulVec (x : Hyp K n) (X : Fin (n + 1) → K) :
    (boost x)⁻¹.1.1 *ᵥ X = boostCol (-(x : V K n)) X := boostMat_mulVec _ _

@[simp] theorem tl_lift (x : V K n) : tl (lift x) = x := rfl

theorem den_boost (x : Hyp K n) (y : V K n) :
    den (boost x) y = ch (x : V K n) • (1 + hdot (x : V K n) y) := by
  rw [den, boost_mulVec, boostCol_zero, lift_zero, tl_lift]

theorem den_boost_inv (x : Hyp K n) (y : V K n) :
    den (boost x)⁻¹ y = ch (x : V K n) • (1 - hdot (x : V K n) y) := by
  rw [den, boost_inv_mulVec, boostCol_zero, lift_zero, tl_lift, ch_neg, hdot_neg_left,
    sub_eq_add_neg]

@[simp] theorem boost_smul_zero (x : Hyp K n) : boost x • (0 : Hyp K n) = x := by
  have hs : ch (x : V K n) • (1 : K) ≠ 0 := smul_ne_zero (ch_pos x.norm_lt).ne' one_ne_zero
  ext i
  rw [Hyp.val_smul, frac, proj_apply, boost_mulVec, boostCol_zero, boostCol, Fin.cons_succ,
    Hyp.val_zero, tl_lift, hdot_zero_right, lift_zero, lift_succ, add_zero, smul_zero, add_zero,
    PiLp.zero_apply, add_zero, mul_assoc, mul_inv_cancel₀ hs, mul_one]

@[simp] theorem boost_inv_smul (x : Hyp K n) : (boost x)⁻¹ • x = 0 := by
  rw [inv_smul_eq_iff, boost_smul_zero]

instance : MulAction.IsPretransitive (hypGroup K n) (Hyp K n) :=
  ⟨fun x y => ⟨boost y * (boost x)⁻¹, by rw [mul_smul, boost_inv_smul, boost_smul_zero]⟩⟩

theorem boost_zero : boost (0 : Hyp K n) = 1 := by
  apply Subtype.ext
  apply Units.ext
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [boost_mulVec]
  change boostCol (0 : V K n) _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ _
  rw [Matrix.one_mulVec]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [boostCol]

theorem continuous_ch : Continuous fun x : Hyp K n => ch (x : V K n) := by
  unfold ch
  refine Continuous.inv₀ (by fun_prop) fun x => ?_
  exact (Real.sqrt_pos.2 (one_sub_norm_sq_pos x.norm_lt)).ne'

theorem continuous_boostMat {T : Type*} [TopologicalSpace T] {f : T → V K n} (hf : Continuous f)
    (hc : Continuous fun t => ch (f t)) (hp : ∀ t, 1 + ch (f t) ≠ 0) :
    Continuous fun t => boostMat (f t) := by
  have hi : ∀ i, Continuous fun t => f t i := fun i => (PiLp.continuous_apply 2 _ i).comp hf
  have hk : Continuous fun t => ch (f t) ^ 2 / (1 + ch (f t)) :=
    (hc.pow 2).div (continuous_const.add hc) hp
  refine continuous_matrix fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact hc.smul continuous_const
  · exact hc.smul (continuous_star.comp (hi j))
  · exact hc.smul (hi i)
  · exact continuous_const.add (hk.smul ((hi i).mul (continuous_star.comp (hi j))))

theorem continuous_boost : Continuous (boost : Hyp K n → hypGroup K n) := by
  have h1 : ∀ x : Hyp K n, 1 + ch (x : V K n) ≠ 0 := fun x => by
    have := ch_pos x.norm_lt
    positivity
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact continuous_boostMat Hyp.continuous_val continuous_ch h1
  · refine continuous_boostMat Hyp.continuous_val.neg ?_ ?_
    · simpa only [ch_neg] using continuous_ch
    · simpa only [ch_neg] using h1

end QuaternionicCayleyMERigidity.Lib.Taut
