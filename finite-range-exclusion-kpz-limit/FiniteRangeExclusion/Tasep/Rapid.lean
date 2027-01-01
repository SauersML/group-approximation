/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Functions on `ℕ` that decay faster than every power
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Tasep

/-- `∑ (z+1)^r |f z|` converges for every `r`. -/
def Rapid (f : ℕ → ℝ) : Prop :=
  ∀ r : ℕ, Summable fun z : ℕ => ((z : ℝ) + 1) ^ r * |f z|

/-- Polynomial growth. -/
def PolyBound (g : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (r : ℕ), ∀ z : ℕ, |g z| ≤ C * ((z : ℝ) + 1) ^ r

/-- The sum of `f` from `z` on. -/
noncomputable def sumFrom (f : ℕ → ℝ) (z : ℕ) : ℝ := ∑' j : ℕ, f (z + j)

theorem Rapid.summable_abs {f : ℕ → ℝ} (h : Rapid f) : Summable fun z => |f z| := by
  simpa using h 0

theorem Rapid.summable {f : ℕ → ℝ} (h : Rapid f) : Summable f := h.summable_abs.of_abs

theorem Rapid.summable_shift {f : ℕ → ℝ} (h : Rapid f) (z : ℕ) :
    Summable fun j => f (z + j) :=
  h.summable.comp_injective (add_right_injective z)

theorem Rapid.sumFrom {f : ℕ → ℝ} (h : Rapid f) : Rapid (sumFrom f) := by
  intro r
  set H : ℕ × ℕ → ℝ := fun p => ((p.1 : ℝ) + 1) ^ r * |f (p.1 + p.2)| with hH
  have hH0 : ∀ p, 0 ≤ H p := fun p => by positivity
  have hsum : Summable H := by
    rw [← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff]
    refine (summable_sigma_of_nonneg fun p => hH0 _).2 ⟨fun m => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun p => hH0 _) (fun m => ?_) (h (r + 1))
    rw [tsum_fintype]
    have hb : ∀ p : antidiagonal m,
        (H ∘ (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ))) ⟨m, p⟩ ≤ ((m : ℝ) + 1) ^ r * |f m| := by
      intro p
      have hp := mem_antidiagonal.1 p.2
      have hle : (p : ℕ × ℕ).1 ≤ m := by omega
      change ((((p : ℕ × ℕ).1 : ℝ)) + 1) ^ r * |f ((p : ℕ × ℕ).1 + (p : ℕ × ℕ).2)| ≤ _
      rw [hp]
      gcongr
    refine (sum_le_sum fun p _ => hb p).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_coe, Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast
    ring
  have h2 := (summable_prod_of_nonneg hH0).1 hsum
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) h2.2
  have h3 : |FiniteRangeExclusion.Tasep.sumFrom f z| ≤ ∑' j, |f (z + j)| := by
    change |∑' j, f (z + j)| ≤ _
    have := norm_tsum_le_tsum_norm (f := fun j => f (z + j))
      (by simpa only [Real.norm_eq_abs] using (h.summable_shift z).abs)
    simpa only [Real.norm_eq_abs] using this
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  rw [hH, ← tsum_mul_left]

theorem Rapid.iterate {f : ℕ → ℝ} (h : Rapid f) (n : ℕ) :
    Rapid (FiniteRangeExclusion.Tasep.sumFrom^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    exact ih.sumFrom

theorem PolyBound.summable_mul {f g : ℕ → ℝ} (hg : PolyBound g) (hf : Rapid f) :
    Summable fun z => |g z * f z| := by
  obtain ⟨C, r, h⟩ := hg
  refine Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => ?_) ((hf r).mul_left C)
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h z) (abs_nonneg _)

/-- A product of summable nonnegative functions of the coordinates is summable. -/
theorem summable_pi_prod : ∀ {n : ℕ} (h : Fin n → ℕ → ℝ), (∀ i z, 0 ≤ h i z) →
    (∀ i, Summable (h i)) → Summable fun x : Fin n → ℕ => ∏ i, h i (x i) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => Summable.of_finite
  | succ n ih =>
    intro h h0 hs
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).summable_iff]
    refine ((hs 0).mul_of_nonneg (ih (fun i => h i.succ) (fun i => h0 i.succ) fun i => hs i.succ)
      (h0 0) (fun x => prod_nonneg fun i _ => h0 _ _)).congr fun p => ?_
    change h 0 p.1 * ∏ i : Fin n, h i.succ (p.2 i)
      = ∏ i : Fin (n + 1), h i ((Fin.cons p.1 p.2 : Fin (n + 1) → ℕ) i)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- The sum of a product over all `x` is the product of the sums. -/
theorem tsum_pi_prod : ∀ {n : ℕ} (h : Fin n → ℕ → ℝ), (∀ i, Summable fun z => |h i z|) →
    ∑' x : Fin n → ℕ, ∏ i, h i (x i) = ∏ i, ∑' z, h i z := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp
  | succ n ih =>
    intro h hs
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq, Fin.prod_univ_succ,
      ← ih (fun i => h i.succ) fun i => hs i.succ]
    have h1 : Summable fun z => ‖h 0 z‖ := by simpa only [Real.norm_eq_abs] using hs 0
    have h2 : Summable fun x : Fin n → ℕ => ‖∏ i, h i.succ (x i)‖ := by
      simp only [Real.norm_eq_abs, Finset.abs_prod]
      exact summable_pi_prod (fun i z => |h i.succ z|) (fun _ _ => abs_nonneg _) fun i => hs i.succ
    rw [tsum_mul_tsum_of_summable_norm h1 h2]
    refine tsum_congr fun p => ?_
    symm
    change h 0 p.1 * ∏ i : Fin n, h i.succ (p.2 i)
      = ∏ i : Fin (n + 1), h i ((Fin.cons p.1 p.2 : Fin (n + 1) → ℕ) i)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

end FiniteRangeExclusion.Tasep
