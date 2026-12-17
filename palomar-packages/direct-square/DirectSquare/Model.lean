/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DirectSquare.PresentedRing
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `R` is not zero

`R` has a homomorphism to the ring of linear maps of the space of all functions
`f : ℝ → ℝ → ℂ`.  With `e p = exp (2 π i p)`, the letters go to

* `a`: multiply by `e p`; `u`: multiply by `e q`;
* `b`: `f (p - q, q)`; `r`: `f (p, q / 2)`; `t`: `f (p / 2, q / 2)`;
* `c`: `f (p, q - 1)`; `v`: `f (p - 1, q)`; `d` and `w`: nothing happens.

Half of `c` is the shift of `q` by `1/2`, and it commutes with `u` up to the factor
`e (1/2) = -1`.  This is the only place where a number is computed.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectSquare

noncomputable section

namespace Model

/-- The function `exp (2 π i p)`. -/
def e (p : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * p)

theorem e_add (p q : ℝ) : e (p + q) = e p * e q := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_zero : e 0 = 1 := by
  rw [e, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem e_half : e (1 / 2) = -1 := by
  have h : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [e, h, Complex.exp_pi_mul_I]

/-- The space of functions. -/
abbrev V : Type := ℝ → ℝ → ℂ

/-- The ring of linear maps. -/
abbrev T : Type := Module.End ℂ V

/-- Substitute, then multiply by a function. -/
def op (θ : ℝ → ℝ → ℂ) (g h : ℝ → ℝ → ℝ) : T where
  toFun f := fun p q ↦ θ p q * f (g p q) (h p q)
  map_add' f f' := by
    funext p q
    change θ p q * (f (g p q) (h p q) + f' (g p q) (h p q)) =
      θ p q * f (g p q) (h p q) + θ p q * f' (g p q) (h p q)
    rw [mul_add]
  map_smul' s f := by
    funext p q
    change θ p q * (s * f (g p q) (h p q)) = s * (θ p q * f (g p q) (h p q))
    rw [mul_left_comm]

theorem op_mul (θ θ' : ℝ → ℝ → ℂ) (g h g' h' : ℝ → ℝ → ℝ) :
    op θ g h * op θ' g' h' = op (fun p q ↦ θ p q * θ' (g p q) (h p q))
      (fun p q ↦ g' (g p q) (h p q)) (fun p q ↦ h' (g p q) (h p q)) := by
  apply LinearMap.ext
  intro f
  funext p q
  change θ p q * (θ' (g p q) (h p q) * f (g' (g p q) (h p q)) (h' (g p q) (h p q))) =
    θ p q * θ' (g p q) (h p q) * f (g' (g p q) (h p q)) (h' (g p q) (h p q))
  rw [mul_assoc]

theorem op_ext {θ θ' : ℝ → ℝ → ℂ} {g h g' h' : ℝ → ℝ → ℝ} (e1 : ∀ p q, θ p q = θ' p q)
    (e2 : ∀ p q, g p q = g' p q) (e3 : ∀ p q, h p q = h' p q) : op θ g h = op θ' g' h' := by
  rw [show θ = θ' from funext fun p ↦ funext (e1 p), show g = g' from funext fun p ↦ funext (e2 p),
    show h = h' from funext fun p ↦ funext (e3 p)]

theorem op_eq_one {θ : ℝ → ℝ → ℂ} {g h : ℝ → ℝ → ℝ} (e1 : ∀ p q, θ p q = 1)
    (e2 : ∀ p q, g p q = p) (e3 : ∀ p q, h p q = q) : op θ g h = 1 := by
  apply LinearMap.ext
  intro f
  funext p q
  change θ p q * f (g p q) (h p q) = f p q
  rw [e1, e2, e3, one_mul]

theorem neg_one_op (θ : ℝ → ℝ → ℂ) (g h : ℝ → ℝ → ℝ) :
    (-1 : T) * op θ g h = op (fun p q ↦ -θ p q) g h := by
  apply LinearMap.ext
  intro f
  funext p q
  change -(θ p q * f (g p q) (h p q)) = -θ p q * f (g p q) (h p q)
  rw [neg_mul]

/-- The values of the letters. -/
def val : Gen → T
  | .a => op (fun p _ ↦ e p) (fun p _ ↦ p) (fun _ q ↦ q)
  | .b => op (fun _ _ ↦ 1) (fun p q ↦ p - q) (fun _ q ↦ q)
  | .u => op (fun _ q ↦ e q) (fun p _ ↦ p) (fun _ q ↦ q)
  | .r => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q / 2)
  | .t => op (fun _ _ ↦ 1) (fun p _ ↦ p / 2) (fun _ q ↦ q / 2)
  | .c => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q - 1)
  | .v => op (fun _ _ ↦ 1) (fun p _ ↦ p - 1) (fun _ q ↦ q)
  | .d => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q)
  | .w => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q)

/-- The values of their inverses. -/
def inv : Gen → T
  | .a => op (fun p _ ↦ e (-p)) (fun p _ ↦ p) (fun _ q ↦ q)
  | .b => op (fun _ _ ↦ 1) (fun p q ↦ p + q) (fun _ q ↦ q)
  | .u => op (fun _ q ↦ e (-q)) (fun p _ ↦ p) (fun _ q ↦ q)
  | .r => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ 2 * q)
  | .t => op (fun _ _ ↦ 1) (fun p _ ↦ 2 * p) (fun _ q ↦ 2 * q)
  | .c => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q + 1)
  | .v => op (fun _ _ ↦ 1) (fun p _ ↦ p + 1) (fun _ q ↦ q)
  | .d => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q)
  | .w => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q)

theorem e_mul_neg (p : ℝ) : e p * e (-p) = 1 := by rw [← e_add, add_neg_cancel, e_zero]

theorem e_neg_mul (p : ℝ) : e (-p) * e p = 1 := by rw [← e_add, neg_add_cancel, e_zero]

theorem val_mul_inv (i : Gen) : val i * inv i = 1 := by
  cases i <;> simp only [val, inv, op_mul]
  case a => exact op_eq_one (fun p _ ↦ e_mul_neg p) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  case u => exact op_eq_one (fun _ q ↦ e_mul_neg q) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  all_goals exact op_eq_one (fun _ _ ↦ mul_one 1) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

theorem inv_mul_val (i : Gen) : inv i * val i = 1 := by
  cases i <;> simp only [val, inv, op_mul]
  case a => exact op_eq_one (fun p _ ↦ e_neg_mul p) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  case u => exact op_eq_one (fun _ q ↦ e_neg_mul q) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  all_goals exact op_eq_one (fun _ _ ↦ mul_one 1) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

/-- The letters as units. -/
def unit (i : Gen) : Tˣ := ⟨val i, inv i, val_mul_inv i, inv_mul_val i⟩

theorem e_two_halves (p : ℝ) : e (p / 2) * e (p / 2) = e p := by
  rw [← e_add, add_halves]

theorem e_sub_mul (p q : ℝ) : e q * e (p - q) = e p := by
  rw [← e_add, add_sub_cancel]

theorem e_sub_half (q : ℝ) : e q = -e (q - 1 / 2) := by
  have h : e q = e (q - 1 / 2) * e (1 / 2) := by rw [← e_add, sub_add_cancel]
  rw [h, e_half, mul_neg_one]

/-- Compute both sides and compare the three functions. -/
local macro "chk" : tactic => `(tactic|
  (simp only [val, op_mul] <;>
    exact op_ext (fun _ _ ↦ by ring1) (fun _ _ ↦ by ring1) (fun _ _ ↦ by ring1)))

/-- The 27 relations hold for these linear maps. -/
theorem sys_unit : Sys (-1) unit := by
  apply sys_of_val
  change ∀ p ∈ eqs (-1 : T) val (inv .t), p.1 = p.2
  simp only [eqs, List.forall_mem_cons]
  refine ⟨by chk, by chk, ?_, by chk, by chk, ?_, by chk, by chk,
    by chk, by chk, by chk, by chk, by chk, by chk, by chk,
    by chk, by chk, by chk, by chk, by chk, by chk, by chk,
    by chk, by chk, by chk, by chk, ?_, fun p hp ↦ absurd hp List.not_mem_nil⟩
  · -- `t (a a) = a t`
    simp only [val, op_mul]
    exact op_ext (fun p _ ↦ by rw [one_mul, mul_one, e_two_halves]) (fun _ _ ↦ by ring1)
      (fun _ _ ↦ by ring1)
  · -- `a b = u (b a)`
    simp only [val, op_mul]
    exact op_ext (fun p q ↦ by rw [mul_one, one_mul, e_sub_mul]) (fun _ _ ↦ by ring1)
      (fun _ _ ↦ by ring1)
  · -- `u` and half of `c`
    simp only [val, inv, op_mul]
    refine Eq.trans ?_ (neg_one_op _ _ _).symm
    refine op_ext (fun p q ↦ ?_) (fun _ _ ↦ by ring1) (fun _ _ ↦ by ring1)
    change e q * (1 * 1 * 1) = -(1 * 1 * 1 * e ((2 * q - 1) / 2))
    have h : (2 * q - 1) / 2 = q - 1 / 2 := by ring1
    rw [h, e_sub_half q]
    ring1

end Model

/-- The ring `R` is not zero. -/
theorem nontrivial_R : Nontrivial R := by
  have h : (1 / 2 : ℂ) • (1 : Model.T) + (1 / 2 : ℂ) • (1 : Model.T) = 1 := by
    rw [← add_smul, add_halves, one_smul]
  exact (lift _ h Model.unit Model.sys_unit).domain_nontrivial

end

end DirectSquare
