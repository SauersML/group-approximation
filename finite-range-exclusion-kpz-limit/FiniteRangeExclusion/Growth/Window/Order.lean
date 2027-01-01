/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Sign.Statement
public import FiniteRangeExclusion.Growth.Window.Mixture
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Sum

/-!
# A generator that is a sum of order preserving maps keeps order

If the operators `A i` keep bounds, order and signs, and `r i ≥ 0`, then the semigroup of
`∑ r i (A i - 1)` keeps bounds, order and signs (`keepsOrder_of_sum`): up to a factor it is a power
series in `∑ r i A i` with nonnegative coefficients.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth.Window

open Sign (Op Bdd flow)

variable {X : Type*}

/-- The operator `A` has a bound `c` and keeps order and signs. -/
structure OrderOp [Preorder X] (c : ℝ) (A : Op X) : Prop where
  bdd : ∀ G M, (∀ h, |G h| ≤ M) → ∀ h, |A G h| ≤ c * M
  mono : ∀ G, Bdd G → Monotone G → Monotone (A G)
  nonneg : ∀ G, Bdd G → (∀ h, 0 ≤ G h) → ∀ h, 0 ≤ A G h

section Order

variable [Preorder X] {c : ℝ} {A : Op X}

theorem OrderOp.bdd_apply (hA : OrderOp c A) {G : X → ℝ} (hG : Bdd G) : Bdd (A G) := by
  obtain ⟨M, hM⟩ := hG
  exact ⟨c * M, hA.bdd G M hM⟩

theorem OrderOp.pow (hA : OrderOp c A) (n : ℕ) : OrderOp (c ^ n) (A ^ n) := by
  induction n with
  | zero =>
    have e : ∀ G, (A ^ 0) G = G := fun G ↦ by
      rw [pow_zero]
      rfl
    refine ⟨fun G M hG h ↦ ?_, fun G _ hG ↦ ?_, fun G _ hG h ↦ ?_⟩
    · rw [e, pow_zero, one_mul]
      exact hG h
    · rw [e]
      exact hG
    · rw [e]
      exact hG h
  | succ n ih =>
    have e : ∀ G, (A ^ (n + 1)) G = A ((A ^ n) G) := fun G ↦ by
      rw [pow_succ']
      rfl
    refine ⟨fun G M hG h ↦ ?_, fun G hb hG ↦ ?_, fun G hb hG h ↦ ?_⟩
    · rw [e, pow_succ', mul_assoc]
      exact hA.bdd _ _ (ih.bdd G M hG) h
    · rw [e]
      exact hA.mono _ (ih.bdd_apply hb) (ih.mono G hb hG)
    · rw [e]
      exact hA.nonneg _ (ih.bdd_apply hb) (ih.nonneg G hb hG) h

omit [Preorder X] in
theorem sum_smul_apply {ι : Type*} (S : Finset ι) (r : ι → ℝ) (A : ι → Op X) (G : X → ℝ) (h : X) :
    (∑ i ∈ S, r i • A i) G h = ∑ i ∈ S, r i * A i G h := by
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ rfl

theorem orderOp_sum {ι : Type*} (S : Finset ι) {r : ι → ℝ} {A : ι → Op X} (hr : ∀ i ∈ S, 0 ≤ r i)
    (hA : ∀ i ∈ S, OrderOp 1 (A i)) : OrderOp (∑ i ∈ S, r i) (∑ i ∈ S, r i • A i) := by
  have e := sum_smul_apply S r A
  refine ⟨fun G M hG h ↦ ?_, fun G hb hG x y hxy ↦ ?_, fun G hb hG h ↦ ?_⟩
  · rw [e, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hr i hi)]
    have h1 := (hA i hi).bdd G M hG h
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 (hr i hi)
  · rw [e, e]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left ((hA i hi).mono G hb hG hxy) (hr i hi)
  · rw [e]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hr i hi) ((hA i hi).nonneg G hb hG h)

/-! ### The power series -/

/-- A bound for the terms of the power series. -/
theorem OrderOp.term_le (hA : OrderOp c A) {G : X → ℝ} {M : ℝ} (hG : ∀ h, |G h| ≤ M) (t : ℝ) (n : ℕ)
    (h : X) : ‖t ^ n / n ! * (A ^ n) G h‖ ≤ (|t| * c) ^ n / n ! * M := by
  have h1 := (hA.pow n).bdd G M hG h
  have h2 : 0 ≤ |t| ^ n / n ! := div_nonneg (pow_nonneg (abs_nonneg t) n) (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  calc |t| ^ n / n ! * |(A ^ n) G h| ≤ |t| ^ n / n ! * (c ^ n * M) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = (|t| * c) ^ n / n ! * M := by
        rw [mul_pow]
        ring

theorem OrderOp.summable_term (hA : OrderOp c A) {G : X → ℝ} (hG : Bdd G) (t : ℝ) (h : X) :
    Summable fun n : ℕ ↦ ‖t ^ n / n ! * (A ^ n) G h‖ := by
  obtain ⟨M, hM⟩ := hG
  exact Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ hA.term_le hM t n h)
    ((Real.summable_pow_div_factorial (|t| * c)).mul_right M)

end Order

/-- Adding a multiple of the identity to the generator multiplies the semigroup by a number. -/
theorem flow_add_smul_one (A : Op X) (b t : ℝ) (G : X → ℝ) (h : X)
    (hs : Summable fun n : ℕ ↦ ‖t ^ n / n ! * (A ^ n) G h‖) :
    flow (A + b • (1 : Op X)) t G h = flow A t G h * Real.exp (t * b) := by
  have h1 : ∀ n : ℕ, t ^ n / n ! * ((A + b • (1 : Op X)) ^ n) G h =
      ∑ p ∈ antidiagonal n, (t ^ p.1 / p.1 ! * (A ^ p.1) G h) * ((p.2 ! : ℝ)⁻¹ * (t * b) ^ p.2) := by
    intro n
    have hc : Commute A (b • (1 : Op X)) := (Commute.one_right A).smul_right b
    rw [hc.add_pow', LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨i, j⟩ := p
    have h2 : i + j = n := mem_antidiagonal.1 hp
    subst h2
    have h3 : ((i + j).choose i • (A ^ i * (b • (1 : Op X)) ^ j)) G h =
        ((i + j).choose i : ℝ) * (b ^ j * (A ^ i) G h) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, smul_pow,
        one_pow, mul_smul_comm, mul_one, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    have h4 : ((i + j).choose i : ℝ) * i ! * j ! = (i + j)! := by
      have h5 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
      rw [Nat.add_sub_cancel_left] at h5
      exact_mod_cast h5
    have hi : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
    have hj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have hij : ((i + j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h6 : ((i + j).choose i : ℝ) / (i + j)! = (i ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹ := by
      rw [div_eq_iff hij, ← h4]
      field_simp
    change t ^ (i + j) / (i + j)! * ((i + j).choose i • (A ^ i * (b • (1 : Op X)) ^ j)) G h =
      (t ^ i / i ! * (A ^ i) G h) * ((j ! : ℝ)⁻¹ * (t * b) ^ j)
    rw [h3]
    calc t ^ (i + j) / (i + j)! * (((i + j).choose i : ℝ) * (b ^ j * (A ^ i) G h)) =
          ((i + j).choose i : ℝ) / (i + j)! * (t ^ (i + j) * (b ^ j * (A ^ i) G h)) := by ring
      _ = (t ^ i / i ! * (A ^ i) G h) * ((j ! : ℝ)⁻¹ * (t * b) ^ j) := by
          rw [h6, pow_add, mul_pow]
          ring
  have h2 := hasSum_exp_real (t * b)
  have h3 : Summable fun n : ℕ ↦ ‖(n ! : ℝ)⁻¹ * (t * b) ^ n‖ := h2.summable.norm
  have h4 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs h3
  rw [h2.tsum_eq] at h4
  rw [flow, tsum_congr h1, flow]
  exact h4.symm

section Order

variable [Preorder X] {c : ℝ} {A : Op X}

/-- The semigroup of an operator that keeps order, up to a multiple of the identity. -/
theorem OrderOp.keepsOrder (hA : OrderOp c A) (b : ℝ) : Sign.KeepsOrder (A + b • (1 : Op X)) := by
  have e : ∀ t G, Bdd G → ∀ h,
      flow (A + b • (1 : Op X)) t G h = flow A t G h * Real.exp (t * b) := fun t G hG h ↦
    flow_add_smul_one A b t G h (hA.summable_term hG t h)
  have hs : ∀ t G, Bdd G → ∀ h, Summable fun n : ℕ ↦ t ^ n / n ! * (A ^ n) G h := fun t G hG h ↦
    (hA.summable_term hG t h).of_norm
  have hc : ∀ (t : ℝ) (n : ℕ), 0 ≤ t → 0 ≤ t ^ n / n ! := fun t n ht ↦
    div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)
  refine ⟨fun t _ G hG ↦ ?_, fun t ht G hb hG x y hxy ↦ ?_, fun t ht G hb hG h ↦ ?_⟩
  · obtain ⟨M, hM⟩ := id hG
    refine ⟨(∑' n : ℕ, (|t| * c) ^ n / n ! * M) * Real.exp (t * b), fun h ↦ ?_⟩
    rw [e t G hG, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact tsum_of_norm_bounded
      ((Real.summable_pow_div_factorial (|t| * c)).mul_right M).hasSum fun n ↦ hA.term_le hM t n h
  · rw [e t G hb, e t G hb]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (hs t G hb x).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left ((hA.pow n).mono G hb hG hxy) (hc t n ht)) (hs t G hb y)
  · rw [e t G hb]
    exact mul_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hc t n ht) ((hA.pow n).nonneg G hb hG h))
      (Real.exp_pos _).le

/-- **A sum of order preserving maps, each at its own rate, keeps order.** -/
theorem keepsOrder_of_sum {ι : Type*} (S : Finset ι) {r : ι → ℝ} {A : ι → Op X}
    (hr : ∀ i ∈ S, 0 ≤ r i) (hA : ∀ i ∈ S, OrderOp 1 (A i)) :
    Sign.KeepsOrder (∑ i ∈ S, r i • (A i - 1)) := by
  have e : ∑ i ∈ S, r i • (A i - 1) = ∑ i ∈ S, r i • A i + (-∑ i ∈ S, r i) • (1 : Op X) := by
    refine LinearMap.ext fun G ↦ funext fun h ↦ ?_
    change _ = (∑ i ∈ S, r i • A i) G h + (-∑ i ∈ S, r i) * G h
    rw [sum_smul_apply, sum_smul_apply, neg_mul, Finset.sum_mul, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_sub (r i) (A i G h) (G h)
  rw [e]
  exact (orderOp_sum S hr hA).keepsOrder _

end Order

end FiniteRangeExclusion.Growth.Window
