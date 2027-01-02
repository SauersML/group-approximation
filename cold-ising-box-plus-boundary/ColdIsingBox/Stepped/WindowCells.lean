/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockCounts
public import ColdIsingBox.Stepped.CellBlocks

/-!
# The error terms of a field, gathered between its clear times
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open ColdIsing.Words.Kinds (cellTerm)

variable {s : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ : ℕ} {τ : ℕ → ℤ}

theorem exists_window : ∀ (m : ℕ) (t : ℤ), τ 0 ≤ t → t < τ m →
    ∃ i < m, τ i ≤ t ∧ t < τ (i + 1) := by
  intro m
  induction m with
  | zero => intro t h₁ h₂; omega
  | succ m ih =>
    intro t h₁ h₂
    rcases lt_or_ge t (τ m) with c | c
    · obtain ⟨i, hi, w⟩ := ih t h₁ c
      exact ⟨i, by omega, w⟩
    · exact ⟨m, by omega, c, h₂⟩

/-- **The error terms between clear times.** -/
theorem sum_windows (h : NearPath s σ a) (room : 7 ≤ r) (load : 27 ≤ N₀) {m : ℕ}
    (clear : ∀ i ≤ m, Clear r N₀ s a ∅ (τ i)) (Pl : Finset (Plaq 2)) (U : Finset (Cell 2))
    (hPl : ∀ q ∈ Pl, q ∈ surface a ∧ q.under ∈ bad a ∧ τ 0 ≤ ptime s q.under ∧
      ptime s q.under < τ m)
    (hU : ∀ u ∈ U, N₀ < Groups.plaqs a u ∧ τ 0 ≤ tm s u ∧ tm s u < τ m)
    (dP : Plaq 2 → ℝ) (dU : Cell 2 → ℝ) (M D : ℕ → ℝ) (D0 : ∀ i < m, 0 ≤ D i)
    (hdP : ∀ q ∈ Pl, ∀ i < m, τ i ≤ ptime s q.under → ptime s q.under < τ (i + 1) → D i ≤ dP q)
    (hdU : ∀ u ∈ U, ∀ i < m, τ i ≤ tm s u → tm s u < τ (i + 1) → D i ≤ dU u)
    (hM : ∀ i < m, 18 * ∑ t ∈ Ico (τ i) (τ (i + 1)), ((texc s a t : ℝ) + 1) ≤ M i) :
    ∑ q ∈ Pl, Real.exp (-(dP q) / 4) + ∑ u ∈ U, cellTerm (Groups.plaqs a u) (dU u) ≤
      ∑ i ∈ range m, 2 * cellTerm (M i) (D i) := by
  have pick : ∀ t : ℤ, ∃ i : ℕ, τ 0 ≤ t → t < τ m → i < m ∧ τ i ≤ t ∧ t < τ (i + 1) := by
    intro t
    by_cases c : τ 0 ≤ t ∧ t < τ m
    · obtain ⟨i, hi, w⟩ := exists_window m t c.1 c.2
      exact ⟨i, fun _ _ ↦ ⟨hi, w⟩⟩
    · exact ⟨0, fun c₁ c₂ ↦ absurd ⟨c₁, c₂⟩ c⟩
  choose f hf using pick
  have fP : ∀ q ∈ Pl, _ := fun q hq ↦ hf (ptime s q.under) (hPl q hq).2.2.1 (hPl q hq).2.2.2
  have fU : ∀ u ∈ U, _ := fun u hu ↦ hf (tm s u) (hU u hu).2.1 (hU u hu).2.2
  -- the large cells lie away from the clear times
  have deep : ∀ u ∈ U, ∀ i ≤ m, ¬(τ i - r + 3 ≤ tm s u ∧ tm s u ≤ τ i + r - 3) := by
    intro u hu i hi c
    have few : Groups.plaqs a u ≤ 27 :=
      straight_plaqs_le h fun t t1 t2 ↦ (clear i hi).straight t (by omega) (by omega)
    have := (hU u hu).1
    omega
  have total : ∀ i < m, (0 : ℤ) ≤ ∑ t ∈ Ico (τ i) (τ (i + 1)), (texc s a t + 1) :=
    fun i _ ↦ sum_nonneg fun t _ ↦ by
      have := texc_nonneg h t
      omega
  have cast : ∀ i < m, (18 * ∑ t ∈ Ico (τ i) (τ (i + 1)), (texc s a t + 1) : ℤ) ≤ M i := by
    intro i hi
    refine le_trans (le_of_eq ?_) (hM i hi)
    push_cast
    ring
  refine sum_gather (range m) Pl U (fun q ↦ f (ptime s q.under)) (fun u ↦ f (tm s u))
    (fun q hq ↦ mem_range.2 (fP q hq).1) (fun u hu ↦ mem_range.2 (fU u hu).1) dP
    (fun u ↦ (Groups.plaqs a u : ℝ)) dU M D (fun _ _ ↦ Nat.cast_nonneg _)
    (fun i hi ↦ D0 i (mem_range.1 hi))
    (fun q hq ↦ hdP q hq _ (fP q hq).1 (fP q hq).2.1 (fP q hq).2.2)
    (fun u hu ↦ hdU u hu _ (fU u hu).1 (fU u hu).2.1 (fU u hu).2.2)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rw [mem_range] at hi
    have card := card_plaq_window (A := τ i) (B := τ (i + 1)) h
      (Pl := Pl.filter fun q ↦ f (ptime s q.under) = i) fun q hq ↦ by
        obtain ⟨q1, q2⟩ := mem_filter.1 hq
        have w := fP q q1
        rw [q2] at w
        exact ⟨(hPl q q1).1, (hPl q q1).2.1, w.2.1, w.2.2⟩
    have le : ((Pl.filter fun q ↦ f (ptime s q.under) = i).card : ℤ) ≤
        18 * ∑ t ∈ Ico (τ i) (τ (i + 1)), (texc s a t + 1) := by
      have := total i hi
      omega
    have le' : ((Pl.filter fun q ↦ f (ptime s q.under) = i).card : ℝ) ≤
        ((18 * ∑ t ∈ Ico (τ i) (τ (i + 1)), (texc s a t + 1) : ℤ) : ℝ) := by exact_mod_cast le
    exact le'.trans (cast i hi)
  · rw [mem_range] at hi
    have loads := sum_plaqs_window (A := τ i) (B := τ (i + 1)) h
      (U := U.filter fun u ↦ f (tm s u) = i) fun u hu ↦ by
        obtain ⟨u1, u2⟩ := mem_filter.1 hu
        have w := fU u u1
        rw [u2] at w
        have one := deep u u1 i (by omega)
        have two := deep u u1 (i + 1) (by omega)
        omega
    have le' : ∑ u ∈ U.filter (fun u ↦ f (tm s u) = i), (Groups.plaqs a u : ℝ) ≤
        ((18 * ∑ t ∈ Ico (τ i) (τ (i + 1)), (texc s a t + 1) : ℤ) : ℝ) := by
      exact_mod_cast loads
    exact le'.trans (cast i hi)

end ColdIsing.Stepped
