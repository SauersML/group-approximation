/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Comparison of energies along chains of moves

Let each move `e` of one jump process be a chain of at most `n` moves of another one, each with a
symmetrised rate of at least `ε`, and let each move of the second process be used at each place by
at most `m` of the chains.  Then the energy of the first process is at most `n ^ 2 * m / ε` times
that of the second (`chain_comparison`).  This is the Cauchy-Schwarz inequality along the chains, in
the way of P. Diaconis and L. Saloff-Coste.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Analytic

/-- If at most `m` elements of `E` have the same image, then the sum of `w` over the images is at
most `m` times the sum of `w`. -/
theorem sum_comp_le {E P : Type*} {w : P → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hw : Summable w) (π : E → P)
    {m : ℕ} (hm : ∀ p, w p ≠ 0 → ∀ s : Finset E, (∀ e ∈ s, π e = p) → s.card ≤ m)
    (s : Finset E) : ∑ e ∈ s, w (π e) ≤ m * ∑' p, w p := by
  classical
  have h1 : ∑ p ∈ s.image π, (m : ℝ) * w p ≤ ∑' p, (m : ℝ) * w p :=
    (hw.mul_left (m : ℝ)).sum_le_tsum _ fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw0 p)
  rw [tsum_mul_left] at h1
  rw [Finset.sum_comp w π]
  refine (Finset.sum_le_sum fun p _ ↦ ?_).trans h1
  rw [nsmul_eq_mul]
  by_cases hp : w p = 0
  · rw [hp, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (hw0 p)
    exact hm p hp _ fun e he ↦ (Finset.mem_filter.1 he).2

/-- The Cauchy-Schwarz inequality along one chain. -/
theorem norm_chain_sq_le (g : ℕ → ℂ) (n : ℕ) :
    ‖g n - g 0‖ ^ 2 ≤ n * ∑ i ∈ Finset.range n, ‖g (i + 1) - g i‖ ^ 2 := by
  have h1 : ‖g n - g 0‖ ≤ ∑ i ∈ Finset.range n, ‖g (i + 1) - g i‖ := by
    rw [← Finset.sum_range_sub g n]
    exact norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i ↦ ‖g (i + 1) - g i‖)
  rw [Finset.card_range] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **Comparison along chains.** -/
theorem chain_comparison {Ω E : Type*} {r : Ω → Ω → ℝ} {ε : ℝ} {n m : ℕ} {γ : E → ℕ → Ω} {G : Ω → ℂ}
    (hr : ∀ x y, x ≠ y → 0 ≤ r x y) (hε : 0 < ε)
    (hγ : ∀ e, ∀ i < n, γ e i = γ e (i + 1) ∨
      ε ≤ (r (γ e i) (γ e (i + 1)) + r (γ e (i + 1)) (γ e i)) / 2)
    (hm : ∀ i < n, ∀ x y, x ≠ y → ∀ s : Finset E,
      (∀ e ∈ s, γ e i = x ∧ γ e (i + 1) = y) → s.card ≤ m)
    (hG : Summable fun p : Ω × Ω ↦ r p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) :
    Summable (fun e ↦ ‖G (γ e n) - G (γ e 0)‖ ^ 2) ∧
      ε * ∑' e, ‖G (γ e n) - G (γ e 0)‖ ^ 2 ≤
        (n : ℝ) ^ 2 * m * ∑' p : Ω × Ω, r p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' p : Ω × Ω, r p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Ω × Ω → ℝ,
      w = fun p ↦ (r p.1 p.2 + r p.2 p.1) / 2 * ‖G p.2 - G p.1‖ ^ 2 := ⟨_, rfl⟩
  -- the symmetrised rates give the same energy
  have hwS : HasSum w S := by
    have h1 : HasSum (fun p : Ω × Ω ↦ r p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) S := by
      rw [hS]
      exact hG.hasSum
    have h2 : HasSum (fun p : Ω × Ω ↦ r p.2 p.1 * ‖G p.1 - G p.2‖ ^ 2) S :=
      (Equiv.prodComm Ω Ω).hasSum_iff.2 h1
    have h3 := (h1.add h2).div_const 2
    rw [add_self_div_two] at h3
    have e : w = fun p : Ω × Ω ↦
        (r p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2 + r p.2 p.1 * ‖G p.1 - G p.2‖ ^ 2) / 2 := by
      rw [hw]
      funext p
      rw [norm_sub_rev (G p.1) (G p.2)]
      ring
    rw [e]
    exact h3
  have hdiag : ∀ p, w p ≠ 0 → p.1 ≠ p.2 := by
    intro p hp h
    apply hp
    rw [hw]
    change (r p.1 p.2 + r p.2 p.1) / 2 * ‖G p.2 - G p.1‖ ^ 2 = 0
    rw [h, sub_self, norm_zero]
    ring
  have hw0 : ∀ p, 0 ≤ w p := by
    intro p
    by_cases hp : w p = 0
    · exact hp.ge
    · have hne := hdiag p hp
      have h1 := hr _ _ hne
      have h2 := hr _ _ hne.symm
      rw [hw]
      exact mul_nonneg (div_nonneg (add_nonneg h1 h2) zero_le_two) (sq_nonneg _)
  -- one step of a chain
  have hstep : ∀ e, ∀ i < n,
      ε * ‖G (γ e (i + 1)) - G (γ e i)‖ ^ 2 ≤ w (γ e i, γ e (i + 1)) := by
    intro e i hi
    rcases hγ e i hi with h | h
    · rw [← h, sub_self, norm_zero]
      refine le_of_eq_of_le ?_ (hw0 _)
      ring
    · rw [hw]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hsum : ∀ s : Finset E, ε * ∑ e ∈ s, ‖G (γ e n) - G (γ e 0)‖ ^ 2 ≤ (n : ℝ) ^ 2 * m * S := by
    intro s
    calc ε * ∑ e ∈ s, ‖G (γ e n) - G (γ e 0)‖ ^ 2
        ≤ ε * ∑ e ∈ s, (n : ℝ) * ∑ i ∈ Finset.range n, ‖G (γ e (i + 1)) - G (γ e i)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun e _ ↦ norm_chain_sq_le (fun i ↦ G (γ e i)) n) hε.le
      _ = (n : ℝ) * ∑ i ∈ Finset.range n, ∑ e ∈ s, ε * ‖G (γ e (i + 1)) - G (γ e i)‖ ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun e _ ↦ mul_left_comm _ _ _)
      _ ≤ (n : ℝ) * ∑ _i ∈ Finset.range n, (m : ℝ) * S := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (Nat.cast_nonneg _)
          have hi' : i < n := Finset.mem_range.1 hi
          refine (Finset.sum_le_sum fun e _ ↦ hstep e i hi').trans ?_
          rw [← hwS.tsum_eq]
          refine sum_comp_le hw0 hwS.summable (fun e ↦ (γ e i, γ e (i + 1))) (fun p hp t ht ↦ ?_) s
          exact hm i hi' p.1 p.2 (hdiag p hp) t fun e he ↦ Prod.ext_iff.1 (ht e he)
      _ = (n : ℝ) ^ 2 * m * S := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hbound : ∀ s : Finset E,
      ∑ e ∈ s, ‖G (γ e n) - G (γ e 0)‖ ^ 2 ≤ (n : ℝ) ^ 2 * m * S / ε :=
    fun s ↦ (le_div_iff₀' hε).2 (hsum s)
  have hnn : ∀ e, 0 ≤ ‖G (γ e n) - G (γ e 0)‖ ^ 2 := fun e ↦ sq_nonneg _
  rw [← hS]
  exact ⟨summable_of_sum_le hnn hbound,
    (le_div_iff₀' hε).1 (Real.tsum_le_of_sum_le hnn hbound)⟩

end FiniteRangeExclusion.Growth.Analytic
