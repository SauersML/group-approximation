/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Energy.Several

/-!
# Raising all heights by an even number

Every state is a lift `(up ^ u) x` of exactly one state `x` with height `0` or `1` at the origin.  So
a sum over all states is a sum over these starts and over the integers `u` (`tsum_unfold`), and in a
sum of a function that does not change under lifts one may ask for height `0` or `1` at the start or
at the end of the way, with the same result (`tsum_transport`).

* `exactMoments`: a function that is multiplied by `exp (2 * θ)` when all heights are raised by 2 has
  a mean that is multiplied by `exp (lam * t)` in time `t`.
* `reversal`: means of functions of start and end, for the rule and for the rule with the time
  reversed.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Energy

variable {Ω I : Type*} {up : Equiv.Perm Ω} {h : Ω → ℤ}

/-! ### Powers of the lift -/

theorem zpow_succ_apply (u : ℤ) (x : Ω) : (up ^ (u + 1)) x = (up ^ u) (up x) := by
  rw [zpow_add_one, Equiv.Perm.mul_apply]

theorem zpow_pred_apply (u : ℤ) (x : Ω) : (up ^ (u - 1)) x = (up ^ u) (up⁻¹ x) := by
  rw [zpow_sub_one, Equiv.Perm.mul_apply]

theorem up_inv_apply (x : Ω) : up (up⁻¹ x) = x :=
  Equiv.apply_symm_apply up x

theorem height_zpow (hh : ∀ x, h (up x) = h x + 2) (u : ℤ) :
    ∀ x, h ((up ^ u) x) = h x + 2 * u := by
  induction u using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [zpow_succ_apply, ih, hh]
    ring
  | pred n ih =>
    intro x
    have e := hh (up⁻¹ x)
    rw [up_inv_apply] at e
    rw [zpow_pred_apply, ih, e]
    ring

theorem factor_zpow {a : ℝ} {f : Ω → ℝ} (hf : ∀ x, f (up x) = Real.exp a * f x) (u : ℤ) :
    ∀ x, f ((up ^ u) x) = Real.exp (a * u) * f x := by
  induction u using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [zpow_succ_apply, ih, hf, ← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  | pred n ih =>
    intro x
    have e := hf (up⁻¹ x)
    rw [up_inv_apply] at e
    have e' : f (up⁻¹ x) = Real.exp (-a) * f x := by
      rw [e, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [zpow_pred_apply, ih, e', ← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem map_zpow_apply {m : Ω → Ω} (hm : ∀ x, m (up x) = up (m x)) (u : ℤ) :
    ∀ x, m ((up ^ u) x) = (up ^ u) (m x) := by
  induction u using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [zpow_succ_apply, ih, hm, zpow_succ_apply]
  | pred n ih =>
    intro x
    have e : m (up⁻¹ x) = up⁻¹ (m x) := by
      apply up.injective
      rw [← hm, up_inv_apply, up_inv_apply]
    rw [zpow_pred_apply, ih, e, zpow_pred_apply]

theorem run_zpow {R : Rings Ω I} (hm : ∀ i x, R.move i (up x) = up (R.move i x)) (u : ℤ)
    (l : List I) : ∀ x, R.run ((up ^ u) x) l = (up ^ u) (R.run x l) := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih =>
    intro x
    have e1 : R.run ((up ^ u) x) (i :: l) = R.run (R.move i ((up ^ u) x)) l := rfl
    have e2 : R.run x (i :: l) = R.run (R.move i x) l := rfl
    rw [e1, e2, map_zpow_apply (hm i), ih]

/-! ### Sums over all states -/

/-- Exactly one lift has height `0` or `1`. -/
theorem tsum_start (k : ℤ) (a : ℝ≥0∞) :
    ∑' u : ℤ, (if k + 2 * u = 0 ∨ k + 2 * u = 1 then a else 0) = a := by
  rw [tsum_eq_single (-(k / 2)), if_pos (by omega)]
  intro u hu
  rw [if_neg (by omega)]

/-- A sum over all states, sorted by the lift with height `0` or `1`. -/
theorem tsum_unfold (hh : ∀ x, h (up x) = h x + 2) (Φ : Ω → ℝ≥0∞) :
    ∑' x, Φ x = ∑' x, if h x = 0 ∨ h x = 1 then ∑' u : ℤ, Φ ((up ^ u) x) else 0 := by
  have e1 : ∀ x, Φ x = ∑' u : ℤ,
      if h ((up ^ u) x) = 0 ∨ h ((up ^ u) x) = 1 then Φ x else 0 := by
    intro x
    have e : ∀ u : ℤ, (if h ((up ^ u) x) = 0 ∨ h ((up ^ u) x) = 1 then Φ x else 0) =
        if h x + 2 * u = 0 ∨ h x + 2 * u = 1 then Φ x else 0 := fun u ↦ by
      rw [height_zpow hh]
    rw [tsum_congr e, tsum_start]
  have e2 : ∀ u : ℤ, ∑' x, (if h ((up ^ u) x) = 0 ∨ h ((up ^ u) x) = 1 then Φ x else 0) =
      ∑' x, if h x = 0 ∨ h x = 1 then Φ ((up ^ (-u)) x) else 0 := by
    intro u
    rw [← (up ^ u).tsum_eq fun x ↦ if h x = 0 ∨ h x = 1 then Φ ((up ^ (-u)) x) else 0]
    refine tsum_congr fun x ↦ ?_
    have e : (up ^ (-u)) ((up ^ u) x) = x := by
      rw [zpow_neg]
      exact Equiv.symm_apply_apply (up ^ u) x
    rw [e]
  have e3 : ∑' x, Φ x = ∑' x, ∑' u : ℤ,
      if h ((up ^ u) x) = 0 ∨ h ((up ^ u) x) = 1 then Φ x else 0 := tsum_congr e1
  rw [e3, ENNReal.tsum_comm, tsum_congr e2, ENNReal.tsum_comm]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : h x = 0 ∨ h x = 1
  · simp only [if_pos hx]
    exact (Equiv.neg ℤ).tsum_eq fun u : ℤ ↦ Φ ((up ^ u) x)
  · simp only [if_neg hx, tsum_zero]

/-- **Start and end may be exchanged.**  If `r` commutes with lifts and `Ψ` does not change under
lifts, the condition on the height may be asked of `x` or of `r x`. -/
theorem tsum_transport (hh : ∀ x, h (up x) = h x + 2) (r : Ω → Ω)
    (hr : ∀ (u : ℤ) x, r ((up ^ u) x) = (up ^ u) (r x)) (Ψ : Ω → ℝ≥0∞)
    (hΨ : ∀ (u : ℤ) x, Ψ ((up ^ u) x) = Ψ x) :
    ∑' x, (if h x = 0 ∨ h x = 1 then Ψ x else 0) =
      ∑' x, if h (r x) = 0 ∨ h (r x) = 1 then Ψ x else 0 := by
  have e0 := tsum_unfold hh fun x ↦ if h (r x) = 0 ∨ h (r x) = 1 then Ψ x else 0
  refine Eq.trans (tsum_congr fun x ↦ ?_) e0.symm
  by_cases hx : h x = 0 ∨ h x = 1
  · rw [if_pos hx, if_pos hx]
    have e : ∀ u : ℤ, (if h (r ((up ^ u) x)) = 0 ∨ h (r ((up ^ u) x)) = 1 then
        Ψ ((up ^ u) x) else 0) =
        if h (r x) + 2 * u = 0 ∨ h (r x) + 2 * u = 1 then Ψ x else 0 := fun u ↦ by
      rw [hr, hΨ, height_zpow hh]
    rw [tsum_congr e, tsum_start]
  · rw [if_neg hx, if_neg hx]

/-! ### Exact moments -/

variable [Fintype I] {R : Rings Ω I} {μ : Ω → ℝ} {lam θ : ℝ}

/-- The part of `pathMean` that belongs to one list of rings, with the condition on the height asked
at the end. -/
theorem tsum_end (hμ : ∀ x, 0 ≤ μ x) (hR : R.Nonneg) (hh : ∀ x, h (up x) = h x + 2)
    (hw : ∀ x, μ (up x) = Real.exp (-(2 * θ)) * μ x)
    (hm : ∀ i x, R.move i (up x) = up (R.move i x)) {t : ℝ} (ht : 0 ≤ t) {φ : Ω → Ω → ℝ}
    (hφ : ∀ x y, φ (up x) (up y) = Real.exp (2 * θ) * φ x y) (l : List I) :
    ∑' x, (if h x = 0 ∨ h x = 1 then
        ENNReal.ofReal (μ x * R.weight t l * φ x (R.run x l)) else 0) =
      ∑' x, ENNReal.ofReal (μ x * R.weight t l) *
        if h (R.run x l) = 0 ∨ h (R.run x l) = 1 then ENNReal.ofReal (φ x (R.run x l)) else 0 := by
  have hf : ∀ x, φ (up x) (R.run (up x) l) = Real.exp (2 * θ) * φ x (R.run x l) := by
    intro x
    have e : R.run (up x) l = up (R.run x l) := by
      have e1 := run_zpow hm 1 l x
      rw [zpow_one] at e1
      exact e1
    rw [e, hφ]
  have inv : ∀ (u : ℤ) x,
      ENNReal.ofReal (μ ((up ^ u) x) * R.weight t l * φ ((up ^ u) x) (R.run ((up ^ u) x) l)) =
        ENNReal.ofReal (μ x * R.weight t l * φ x (R.run x l)) := by
    intro u x
    have e1 := factor_zpow hw u x
    have e2 := factor_zpow (f := fun x ↦ φ x (R.run x l)) hf u x
    have e3 : Real.exp (-(2 * θ) * u) * Real.exp (2 * θ * u) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    have e4 : φ ((up ^ u) x) (R.run ((up ^ u) x) l) =
        Real.exp (2 * θ * u) * φ x (R.run x l) := e2
    rw [e1, e4]
    congr 1
    linear_combination μ x * R.weight t l * φ x (R.run x l) * e3
  have e := tsum_transport hh (fun x ↦ R.run x l) (fun u x ↦ run_zpow hm u l x)
    (fun x ↦ ENNReal.ofReal (μ x * R.weight t l * φ x (R.run x l))) inv
  refine Eq.trans e (tsum_congr fun x ↦ ?_)
  by_cases hx : h (R.run x l) = 0 ∨ h (R.run x l) = 1
  · simp only [if_pos hx]
    exact ENNReal.ofReal_mul (mul_nonneg (hμ x) (Rings.weight_nonneg hR ht l))
  · simp only [if_neg hx, mul_zero]

/-- **Exact moments.** -/
theorem exactMoments (hg : GrowsAt R μ lam) (hh : ∀ x, h (up x) = h x + 2)
    (hw : ∀ x, μ (up x) = Real.exp (-(2 * θ)) * μ x)
    (hm : ∀ i x, R.move i (up x) = up (R.move i x)) : ExactMoments R μ h up lam θ := by
  intro f _ hf t ht
  have e1 := fun l ↦ tsum_end hg.nonneg hg.rates hh hw hm ht (φ := fun _ y ↦ f y)
    (fun _ y ↦ hf y) l
  have e2 := tsum_weight hg ht fun y ↦ if h y = 0 ∨ h y = 1 then ENNReal.ofReal (f y) else 0
  refine ((tsum_congr e1).trans e2).trans ?_
  refine congrArg₂ (· * ·) rfl (tsum_congr fun x ↦ ?_)
  by_cases hx : h x = 0 ∨ h x = 1
  · simp only [if_pos hx]
    exact (ENNReal.ofReal_mul (hg.nonneg x)).symm
  · simp only [if_neg hx, mul_zero]

/-! ### Reversal -/

open Classical in
/-- The sum over the rings, sorted by the state at the end. -/
theorem tsum_kernel (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc : 0 ≤ c) (x : Ω)
    (B : Ω → ℝ≥0∞) :
    ∑' l : List I, ENNReal.ofReal (c * R.weight t l) * B (R.run x l) =
      ∑' y, ENNReal.ofReal (c * R.semi t (fun z ↦ if z = y then 1 else 0) x) * B y := by
  have e1 : ∀ y, ENNReal.ofReal (c * R.semi t (fun z ↦ if z = y then 1 else 0) x) =
      ∑' l : List I, if R.run x l = y then ENNReal.ofReal (c * R.weight t l) else 0 := by
    intro y
    have b : ∀ z : Ω, |(if z = y then (1 : ℝ) else 0)| ≤ 1 := by
      intro z
      split_ifs
      · exact abs_one.le
      · rw [abs_zero]
        exact zero_le_one
    have s1 := ((Rings.tame_of_bounded (R := R) b).summable t x).hasSum.mul_left c
    have e : c * R.semi t (fun z ↦ if z = y then 1 else 0) x =
        ∑' l : List I, c * (R.weight t l * if R.run x l = y then (1 : ℝ) else 0) :=
      s1.tsum_eq.symm
    have n1 : ∀ l : List I, 0 ≤ c * (R.weight t l * if R.run x l = y then (1 : ℝ) else 0) := by
      intro l
      refine mul_nonneg hc (mul_nonneg (Rings.weight_nonneg hR ht l) ?_)
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    rw [e, ENNReal.ofReal_tsum_of_nonneg n1 s1.summable]
    refine tsum_congr fun l ↦ ?_
    by_cases hl : R.run x l = y
    · rw [if_pos hl, if_pos hl, mul_one]
    · rw [if_neg hl, if_neg hl, mul_zero, mul_zero, ENNReal.ofReal_zero]
  have e2 : ∀ y, ENNReal.ofReal (c * R.semi t (fun z ↦ if z = y then 1 else 0) x) * B y =
      ∑' l : List I, (if R.run x l = y then ENNReal.ofReal (c * R.weight t l) else 0) * B y := by
    intro y
    rw [e1, ENNReal.tsum_mul_right]
  rw [tsum_congr e2, ENNReal.tsum_comm]
  refine tsum_congr fun l ↦ ?_
  rw [tsum_eq_single (R.run x l), if_pos rfl]
  intro y hy
  rw [if_neg (Ne.symm hy), zero_mul]

/-- **Reversal.** -/
theorem reversal {I' : Type*} [Fintype I'] {R' : Rings Ω I'} (hR : R.Nonneg) (hR' : R'.Nonneg)
    (hμ : ∀ x, 0 ≤ μ x) (hh : ∀ x, h (up x) = h x + 2)
    (hw : ∀ x, μ (up x) = Real.exp (-(2 * θ)) * μ x)
    (hm : ∀ i x, R.move i (up x) = up (R.move i x)) (hrev : IsReverse R R' μ lam) :
    Reversal R R' μ h up lam θ := by
  classical
  intro φ _ hφ t ht
  obtain ⟨A, hA⟩ : ∃ A : Ω → Ω → ℝ≥0∞,
      ∀ x y, A x y = if h y = 0 ∨ h y = 1 then ENNReal.ofReal (φ x y) else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have e1 : pathMean R μ h t φ =
      ∑' x, ∑' y, ENNReal.ofReal (μ x * R.semi t (fun z ↦ if z = y then 1 else 0) x) * A x y := by
    have e : pathMean R μ h t φ = ∑' l : List I, ∑' x,
        ENNReal.ofReal (μ x * R.weight t l) * A x (R.run x l) := by
      refine tsum_congr fun l ↦ (tsum_end hμ hR hh hw hm ht hφ l).trans ?_
      exact tsum_congr fun x ↦ by rw [hA]
    rw [e, ENNReal.tsum_comm]
    refine tsum_congr fun x ↦ (tsum_kernel hR ht (hμ x) x (A x)).trans ?_
    exact tsum_congr fun y ↦ by congr!
  have e2 : pathMean R' μ h t (fun x y ↦ φ y x) =
      ∑' y, ∑' x, ENNReal.ofReal (μ y * R'.semi t (fun z ↦ if z = x then 1 else 0) y) * A x y := by
    have e : pathMean R' μ h t (fun x y ↦ φ y x) = ∑' l : List I', ∑' y,
        ENNReal.ofReal (μ y * R'.weight t l) * A (R'.run y l) y := by
      refine tsum_congr fun l ↦ tsum_congr fun y ↦ ?_
      rw [hA]
      by_cases hy : h y = 0 ∨ h y = 1
      · rw [if_pos hy, if_pos hy]
        exact ENNReal.ofReal_mul (mul_nonneg (hμ y) (Rings.weight_nonneg hR' ht l))
      · rw [if_neg hy, if_neg hy, mul_zero]
    rw [e, ENNReal.tsum_comm]
    refine tsum_congr fun y ↦ (tsum_kernel hR' ht (hμ y) y fun x ↦ A x y).trans ?_
    exact tsum_congr fun x ↦ by congr!
  have e3 : ∀ x y, ENNReal.ofReal (μ x * R.semi t (fun z ↦ if z = y then 1 else 0) x) =
      ENNReal.ofReal (Real.exp (lam * t)) *
        ENNReal.ofReal (μ y * R'.semi t (fun z ↦ if z = x then 1 else 0) y) := by
    intro x y
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    convert hrev t ht x y
  rw [e1, e2, ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [e3, mul_assoc]

end FiniteRangeExclusion.Growth.Energy
