/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Bond percolation on a finite network

Edges are labels with two ends. A configuration `ω : E → Bool` has the weight
`∏ e, (p e if ω e, else 1 - p e)`, and all probabilities are finite sums.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators Classical

namespace PercolationDecay.Net

variable {V E : Type*}

/-- `x` and `y` are the two ends of an open edge. -/
def Adj (ends : E → V × V) (ω : E → Bool) (x y : V) : Prop :=
  ∃ e, ω e = true ∧ (ends e = (x, y) ∨ ends e = (y, x))

/-- Connection by open edges. -/
def Conn (ends : E → V × V) (ω : E → Bool) (x y : V) : Prop :=
  Relation.ReflTransGen (Adj ends ω) x y

variable {ends : E → V × V} {ω ω' : E → Bool} {x y z : V}

theorem Adj.symm (h : Adj ends ω x y) : Adj ends ω y x := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

theorem Conn.refl (ends : E → V × V) (ω : E → Bool) (x : V) : Conn ends ω x x :=
  Relation.ReflTransGen.refl

theorem Conn.symm (h : Conn ends ω x y) : Conn ends ω y x := by
  induction h with
  | refl => exact Conn.refl _ _ _
  | tail _ h ih => exact ih.head h.symm

theorem Conn.trans (h : Conn ends ω x y) (h' : Conn ends ω y z) : Conn ends ω x z :=
  Relation.ReflTransGen.trans h h'

theorem Conn.mono (h : ∀ e, ω e = true → ω' e = true) (hc : Conn ends ω x y) :
    Conn ends ω' x y := by
  refine Relation.ReflTransGen.mono ?_ _ _ hc
  rintro a b ⟨e, he, hab⟩
  exact ⟨e, h e he, hab⟩

variable [Fintype E] [DecidableEq E]

/-- The weight of a configuration. -/
def wt (p : E → ℝ) (ω : E → Bool) : ℝ := ∏ e, if ω e then p e else 1 - p e

/-- Expectation under the product law. -/
def ex (p : E → ℝ) (f : (E → Bool) → ℝ) : ℝ := ∑ ω, wt p ω * f ω

/-- Indicator of a proposition. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_true {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := if_neg h

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind
  by_cases hP : P
  · simp [hP, h hP]
  · rw [if_neg hP]; split_ifs <;> norm_num

/-- `p` takes values in `[0, 1]`. -/
def IsProb (p : E → ℝ) : Prop := ∀ e, 0 ≤ p e ∧ p e ≤ 1

theorem wt_nonneg {p : E → ℝ} (hp : IsProb p) (ω : E → Bool) : 0 ≤ wt p ω := by
  refine prod_nonneg fun e _ => ?_
  split_ifs
  · exact (hp e).1
  · linarith [(hp e).2]

theorem sum_wt (p : E → ℝ) : ∑ ω, wt p ω = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun e (b : Bool) => if b then p e else 1 - p e)]
  exact prod_eq_one fun e _ => by simp

theorem ex_const (p : E → ℝ) (c : ℝ) : ex p (fun _ => c) = c := by
  rw [ex, ← sum_mul, sum_wt, one_mul]

theorem ex_mono {p : E → ℝ} (hp : IsProb p) {f g : (E → Bool) → ℝ}
    (h : ∀ ω, wt p ω ≠ 0 → f ω ≤ g ω) : ex p f ≤ ex p g := by
  refine sum_le_sum fun ω _ => ?_
  by_cases hw : wt p ω = 0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_left (h ω hw) (wt_nonneg hp ω)

theorem ex_congr {p : E → ℝ} {f g : (E → Bool) → ℝ}
    (h : ∀ ω, wt p ω ≠ 0 → f ω = g ω) : ex p f = ex p g := by
  refine sum_congr rfl fun ω _ => ?_
  by_cases hw : wt p ω = 0
  · simp [hw]
  · rw [h ω hw]

theorem ex_nonneg {p : E → ℝ} (hp : IsProb p) {f : (E → Bool) → ℝ}
    (h : ∀ ω, 0 ≤ f ω) : 0 ≤ ex p f :=
  sum_nonneg fun ω _ => mul_nonneg (wt_nonneg hp ω) (h ω)

theorem ex_add (p : E → ℝ) (f g : (E → Bool) → ℝ) :
    ex p (fun ω => f ω + g ω) = ex p f + ex p g := by
  simp only [ex, mul_add, sum_add_distrib]

theorem ex_sub (p : E → ℝ) (f g : (E → Bool) → ℝ) :
    ex p (fun ω => f ω - g ω) = ex p f - ex p g := by
  simp only [ex, mul_sub, sum_sub_distrib]

theorem ex_mul_left (p : E → ℝ) (c : ℝ) (f : (E → Bool) → ℝ) :
    ex p (fun ω => c * f ω) = c * ex p f := by
  simp only [ex, mul_sum]
  exact sum_congr rfl fun ω _ => by ring

theorem ex_sum {ι : Type*} (p : E → ℝ) (s : Finset ι) (f : ι → (E → Bool) → ℝ) :
    ex p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, ex p (f i) := by
  simp only [ex, mul_sum]
  exact sum_comm

theorem continuous_wt (ω : E → Bool) : Continuous fun p : E → ℝ => wt p ω := by
  unfold wt
  refine continuous_finsetProd _ fun e _ => ?_
  split_ifs
  · exact continuous_apply e
  · exact continuous_const.sub (continuous_apply e)

theorem continuous_ex (f : (E → Bool) → ℝ) : Continuous fun p : E → ℝ => ex p f :=
  continuous_finsetSum _ fun ω _ => (continuous_wt ω).mul continuous_const

/-- The weight splits at one edge. -/
theorem wt_split (p : E → ℝ) (e : E) (ω : E → Bool) :
    wt p ω = (if ω e then p e else 1 - p e) *
      ∏ f ∈ univ.erase e, (if ω f then p f else 1 - p f) :=
  (mul_prod_erase univ (fun f => if ω f then p f else 1 - p f) (mem_univ e)).symm

/-- Expectations are affine in the probability of one edge. -/
theorem ex_affine (p : E → ℝ) (e : E) (f : (E → Bool) → ℝ) :
    ex p f = (1 - p e) * ex (Function.update p e 0) f
      + p e * ex (Function.update p e 1) f := by
  simp only [ex, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  have h : ∀ c : ℝ, wt (Function.update p e c) ω = (if ω e then c else 1 - c) *
      ∏ g ∈ univ.erase e, (if ω g then p g else 1 - p g) := by
    intro c
    rw [wt_split (Function.update p e c) e]
    rw [Function.update_self]
    congr 1
    refine prod_congr rfl fun g hg => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hg)]
  rw [wt_split p e, h 0, h 1]
  cases ω e <;> simp <;> ring

end PercolationDecay.Net
