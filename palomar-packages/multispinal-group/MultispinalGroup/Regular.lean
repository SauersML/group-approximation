/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MultispinalGroup.Average
public import MultispinalGroup.Folner
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# A group acts on its square summable functions

A group `P` acts on the space `Square P` of the square summable real functions on `P` by linear isometries: `regular P
g` sends `f` to the function `x ↦ f (g⁻¹ x)`. For a finite set `E` let `ind E` be the function that is `1` on `E` and
`0` elsewhere. Then the square of the distance from `ind E` to its image under `g` is twice the number of elements `x`
of `E` with `g⁻¹ x` outside `E` (`norm_move_sq`).
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace ENNReal

namespace MultispinalGroup

/-- The square summable real functions on `P`. -/
abbrev Square (P : Type) : Type := lp (fun _ : P => ℝ) 2

theorem two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat]
  norm_num

section Shift

variable {P : Type} [Group P]

theorem memℓp_shift (g : P) (f : Square P) : Memℓp (fun x : P => f (g⁻¹ * x)) 2 := by
  have h : Summable fun x : P => ‖f x‖ ^ (2 : ℝ≥0∞).toReal := (memℓp_gen_iff two_toReal_pos).1 (lp.memℓp f)
  have h1 : Summable ((fun x : P => ‖f x‖ ^ (2 : ℝ≥0∞).toReal) ∘ ⇑(Equiv.mulLeft g⁻¹)) :=
    (Equiv.summable_iff (Equiv.mulLeft g⁻¹)).2 h
  exact memℓp_gen h1

/-- The function `x ↦ f (g⁻¹ x)`. -/
noncomputable def shiftFun (g : P) (f : Square P) : Square P := ⟨fun x : P => f (g⁻¹ * x), memℓp_shift g f⟩

theorem shiftFun_apply (g : P) (f : Square P) (x : P) : shiftFun g f x = f (g⁻¹ * x) := rfl

theorem shiftFun_add (g : P) (f k : Square P) : shiftFun g (f + k) = shiftFun g f + shiftFun g k := by
  refine lp.ext (funext fun x => ?_)
  have h1 : (f + k) (g⁻¹ * x) = f (g⁻¹ * x) + k (g⁻¹ * x) := congrFun (FunLike.coe_add f k) (g⁻¹ * x)
  have h2 : (shiftFun g f + shiftFun g k) x = shiftFun g f x + shiftFun g k x :=
    congrFun (FunLike.coe_add (shiftFun g f) (shiftFun g k)) x
  exact h1.trans h2.symm

theorem shiftFun_smul (g : P) (c : ℝ) (f : Square P) : shiftFun g (c • f) = c • shiftFun g f := by
  refine lp.ext (funext fun x => ?_)
  have h1 : (c • f) (g⁻¹ * x) = c • f (g⁻¹ * x) := congrFun (FunLike.coe_smul c f) (g⁻¹ * x)
  have h2 : (c • shiftFun g f) x = c • shiftFun g f x := congrFun (FunLike.coe_smul c (shiftFun g f)) x
  exact h1.trans h2.symm

theorem shiftFun_mul (g h : P) (f : Square P) : shiftFun (g * h) f = shiftFun g (shiftFun h f) := by
  refine lp.ext (funext fun x => ?_)
  show f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
  rw [mul_inv_rev, mul_assoc]

theorem shiftFun_one (f : Square P) : shiftFun 1 f = f := by
  refine lp.ext (funext fun x => ?_)
  show f ((1 : P)⁻¹ * x) = f x
  rw [inv_one, one_mul]

theorem shiftFun_inv_left (g : P) (f : Square P) : shiftFun g⁻¹ (shiftFun g f) = f := by
  rw [← shiftFun_mul, inv_mul_cancel, shiftFun_one]

theorem shiftFun_inv_right (g : P) (f : Square P) : shiftFun g (shiftFun g⁻¹ f) = f := by
  rw [← shiftFun_mul, mul_inv_cancel, shiftFun_one]

/-- The shift as a linear map with an inverse. -/
noncomputable def shiftLinear (g : P) : Square P ≃ₗ[ℝ] Square P where
  toFun := shiftFun g
  map_add' := shiftFun_add g
  map_smul' := shiftFun_smul g
  invFun := shiftFun g⁻¹
  left_inv := shiftFun_inv_left g
  right_inv := shiftFun_inv_right g

theorem inner_shift (g : P) (f k : Square P) : ⟪shiftFun g f, shiftFun g k⟫_ℝ = ⟪f, k⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact Equiv.tsum_eq (Equiv.mulLeft g⁻¹) fun x : P => ⟪f x, k x⟫_ℝ

/-- The shift as a linear isometry with an inverse. -/
noncomputable def shiftIso (g : P) : Square P ≃ₗᵢ[ℝ] Square P := (shiftLinear g).isometryOfInner (inner_shift g)

theorem shiftIso_apply (g : P) (f : Square P) : shiftIso g f = shiftFun g f := rfl

variable (P) in
/-- The action of a group on its square summable functions. -/
noncomputable def regular : P →* (Square P ≃ₗᵢ[ℝ] Square P) where
  toFun := shiftIso
  map_one' := LinearIsometryEquiv.ext shiftFun_one
  map_mul' g h := LinearIsometryEquiv.ext (shiftFun_mul g h)

theorem regular_apply (g : P) (f : Square P) (x : P) : regular P g f x = f (g⁻¹ * x) := rfl

end Shift

/-! ### The function that is `1` on a finite set -/

section Indicator

variable {P : Type} [DecidableEq P]

theorem memℓp_ind (E : Finset P) : Memℓp (fun x : P => if x ∈ E then (1 : ℝ) else 0) 2 := by
  refine memℓp_gen (summable_of_ne_finset_zero (s := E) fun x hx => ?_)
  show ‖(if x ∈ E then (1 : ℝ) else 0)‖ ^ (2 : ℝ≥0∞).toReal = 0
  rw [ite_eq_right hx, norm_zero, Real.zero_rpow two_toReal_pos.ne']

/-- The function that is `1` on `E` and `0` elsewhere. -/
noncomputable def ind (E : Finset P) : Square P := ⟨fun x : P => if x ∈ E then (1 : ℝ) else 0, memℓp_ind E⟩

theorem ind_of_mem {E : Finset P} {x : P} (hx : x ∈ E) : ind E x = 1 := ite_eq_left hx

theorem ind_of_notMem {E : Finset P} {x : P} (hx : x ∉ E) : ind E x = 0 := ite_eq_right hx

theorem inner_one_right_real (a : ℝ) : ⟪a, (1 : ℝ)⟫_ℝ = a := by
  have h := real_inner_smul_left (1 : ℝ) (1 : ℝ) a
  rwa [smul_eq_mul, mul_one, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one] at h

variable [Group P]

/-- The inner product of `ind E` with its image under `g` is the number of elements `x` of `E` with `g⁻¹ x` in `E`. -/
theorem inner_regular_ind (E : Finset P) (g : P) :
    ⟪regular P g (ind E), ind E⟫_ℝ = ((E.filter fun x => g⁻¹ * x ∈ E).card : ℝ) := by
  have h1 : ∀ x ∉ E, ⟪regular P g (ind E) x, ind E x⟫_ℝ = 0 := fun x hx => by
    rw [ind_of_notMem hx, inner_zero_right]
  have h2 : ∀ x ∈ E, ⟪regular P g (ind E) x, ind E x⟫_ℝ = if g⁻¹ * x ∈ E then (1 : ℝ) else 0 := fun x hx => by
    rw [ind_of_mem hx, inner_one_right_real]
    rfl
  have h3 : ∑' x, ⟪regular P g (ind E) x, ind E x⟫_ℝ = ∑ x ∈ E, ⟪regular P g (ind E) x, ind E x⟫_ℝ := tsum_eq_sum h1
  rw [lp.inner_eq_tsum, h3, Finset.sum_congr rfl h2]
  exact Finset.sum_boole (fun x => g⁻¹ * x ∈ E) E

theorem norm_ind_sq (E : Finset P) : ‖ind E‖ ^ 2 = E.card := by
  have h := inner_regular_ind E 1
  have h1 : (E.filter fun x => (1 : P)⁻¹ * x ∈ E) = E :=
    Finset.filter_true_of_mem fun x hx => by
      rw [inv_one, one_mul]
      exact hx
  rwa [act_one (regular P) (ind E), real_inner_self_eq_norm_sq, h1] at h

/-- **How far `g` moves the function `ind E`.** -/
theorem norm_move_sq (E : Finset P) (g : P) : ‖regular P g (ind E) - ind E‖ ^ 2 = 2 * ((boundary E g⁻¹).card : ℝ) := by
  have h : (E.filter fun x => g⁻¹ * x ∈ E).card + (boundary E g⁻¹).card = E.card :=
    Finset.card_filter_add_card_filter_not fun x => g⁻¹ * x ∈ E
  have h1 : ((E.filter fun x => g⁻¹ * x ∈ E).card : ℝ) + ((boundary E g⁻¹).card : ℝ) = (E.card : ℝ) := by
    exact_mod_cast h
  rw [norm_sub_sq_real, inner_regular_ind, LinearIsometryEquiv.norm_map, norm_ind_sq]
  linarith

end Indicator

end MultispinalGroup
