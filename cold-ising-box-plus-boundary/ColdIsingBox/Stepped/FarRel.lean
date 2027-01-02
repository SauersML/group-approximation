/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.FarSum
public import ColdIsingBox.Stepped.NearWeight

/-!
# The relevant sets which go far, plaquette by plaquette (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

/-- A base cell of a piece. -/
def pbase : Piece 2 → Cell 2
  | .cell x => x
  | .face x _ => x

theorem gap_pbase {p : Piece 2} {u : Cell 2} (h : u ∈ near {p}) : Groups.gap (pbase p) u ≤ 1 := by
  obtain ⟨v, ⟨q, hq, hvq⟩, hvu⟩ := h
  rw [Set.mem_singleton_iff.1 hq] at hvq
  have hv : ∀ j, u j ≤ v j ∧ v j ≤ u j + 1 := hvu
  have close : ∀ x : Cell 2, (∀ j, x j ≤ v j ∧ v j ≤ x j + 1) → Groups.gap x u ≤ 1 := by
    intro x hx
    refine Groups.gap_le_iff.2 fun j ↦ ?_
    have := hx j
    have := hv j
    omega
  cases p with
  | cell x => exact close x hvq
  | face x i => exact close x hvq.2

theorem gap_add_le (x y z : Cell 2) : Groups.gap x z ≤ Groups.gap x y + Groups.gap y z := by
  refine Groups.gap_le_iff.2 fun j ↦ ?_
  have a := Groups.natAbs_le_gap x y j
  have b := Groups.natAbs_le_gap y z j
  omega

/-- **The relevance of the sets which go far**, bounded plaquette by plaquette and large cell by
large cell. -/
theorem sum_far_nR {c β : ℝ} (hc : 80 ≤ c) (hβ : 8 * c ≤ β) (rm N₀ : ℕ)
    (S : Finset (Finset (Cell 2))) (b : Cell 2 → Col) (linked : ∀ R ∈ S, FootLinked R)
    (D : Finset (Cell 2) → ℕ)
    (Pl : Finset (Plaq 2)) (hP : ∀ R ∈ S, ∀ q ∈ relPlaq rm R b, q ∈ Pl)
    (U : Finset (Cell 2)) (hU : ∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs b), p.1 ∈ U)
    (dP : Plaq 2 → ℕ) (hdP : ∀ R ∈ S, ∀ q ∈ relPlaq rm R b, dP q ≤ R.card + (rm + 1) + D R)
    (dU : Cell 2 → ℕ) (hdU : ∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs b),
      dU p.1 ≤ R.card + (2 * Nat.sqrt (Groups.plaqs b p.1) + 2) + D R) :
    ∑ R ∈ S, Real.exp (-(c / 4) * R.card) * Real.exp (-(β * D R / 64)) * nR rm N₀ b R ≤
      (∑ q ∈ Pl, 2 * (2 * ((rm + 1 : ℕ) : ℝ) + 1) ^ 2 *
          Real.exp (-(c / 8) * ((dP q : ℝ) - (rm + 1 : ℕ)))) +
        ∑ u ∈ U, 2 * (2 * ((2 * Nat.sqrt (Groups.plaqs b u) + 2 : ℕ) : ℝ) + 1) ^ 2 *
          Real.exp (-(c / 16) * ((dU u : ℝ) -
            (2 * Nat.sqrt (Groups.plaqs b u) + 2 : ℕ))) := by
  obtain ⟨w, hw⟩ : ∃ w : Finset (Cell 2) → ℝ,
      ∀ R, w R = Real.exp (-(c / 4) * R.card) * Real.exp (-(β * D R / 64)) := ⟨_, fun _ ↦ rfl⟩
  have w0 : ∀ R, 0 ≤ w R := fun R ↦ by
    rw [hw]
    positivity
  have split : ∑ R ∈ S, Real.exp (-(c / 4) * R.card) * Real.exp (-(β * D R / 64)) *
        nR rm N₀ b R =
      (∑ R ∈ S, w R * (relPlaq rm R b).ncard) +
        ∑ R ∈ S, w R * (relBig N₀ R (Groups.plaqs b)).ncard := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun R _ ↦ ?_
    unfold nR
    rw [hw, Nat.cast_add, mul_add]
  rw [split]
  refine add_le_add ?_ ?_
  · have e : ∀ R ∈ S, w R * (relPlaq rm R b).ncard =
        ∑ q ∈ Pl, if q ∈ relPlaq rm R b then w R else 0 := by
      intro R hR
      have h₁ : relPlaq rm R b = ↑(Pl.filter fun q ↦ q ∈ relPlaq rm R b) := by
        ext q
        rw [coe_filter]
        exact ⟨fun h ↦ ⟨hP R hR q h, h⟩, fun h ↦ h.2⟩
      conv_lhs => rw [h₁, Set.ncard_coe_finset]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl e, sum_comm]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter]
    have main := sum_far_le (c := c) (β := β) (by linarith) hβ (pbase q.under) (rm + 1) (dP q)
      (S.filter fun R ↦ q ∈ relPlaq rm R b) D
      (fun R hR ↦ by
        obtain ⟨m, rel⟩ := mem_filter.1 hR
        obtain ⟨-, -, u, nr, v, hv, g⟩ := rel
        have one := gap_pbase nr
        have two := gap_add_le (pbase q.under) u v
        exact ⟨linked R m, v, hv, by omega⟩)
      (fun R hR ↦ by
        obtain ⟨m, rel⟩ := mem_filter.1 hR
        exact hdP R m q rel)
    refine le_trans (le_of_eq (sum_congr rfl fun R _ ↦ hw R)) main
  · have card : ∀ R ∈ S, w R * (relBig N₀ R (Groups.plaqs b)).ncard ≤
        ∑ u ∈ U, if (∃ v, (u, v) ∈ relBig N₀ R (Groups.plaqs b)) then w R * R.card else 0 := by
      intro R hR
      have sub : relBig N₀ R (Groups.plaqs b) ⊆
          ↑((U.filter fun u ↦ ∃ v, (u, v) ∈ relBig N₀ R (Groups.plaqs b)) ×ˢ R) := by
        intro p hp
        rw [coe_product, Set.mem_prod, coe_filter]
        exact ⟨⟨hU R hR p hp, p.2, hp⟩, hp.1⟩
      have le := Set.ncard_le_ncard sub (finite_toSet _)
      rw [Set.ncard_coe_finset, card_product] at le
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have le' : ((relBig N₀ R (Groups.plaqs b)).ncard : ℝ) ≤
          (U.filter fun u ↦ ∃ v, (u, v) ∈ relBig N₀ R (Groups.plaqs b)).card * R.card := by
        exact_mod_cast le
      refine (mul_le_mul_of_nonneg_left le' (w0 R)).trans (le_of_eq ?_)
      ring
    refine (sum_le_sum card).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun u _ ↦ ?_
    rw [← sum_filter]
    have main := sum_far_le (c := c / 2) (β := β) (by linarith) (by linarith) u
      (2 * Nat.sqrt (Groups.plaqs b u) + 2) (dU u)
      (S.filter fun R ↦ ∃ v, (u, v) ∈ relBig N₀ R (Groups.plaqs b)) D
      (fun R hR ↦ by
        obtain ⟨m, v, rel⟩ := mem_filter.1 hR
        refine ⟨linked R m, v, rel.1, ?_⟩
        have g : (Groups.gap u v : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs b u) := rel.2.2
        have lt : Real.sqrt (Groups.plaqs b u) ≤ Nat.sqrt (Groups.plaqs b u) + 1 :=
          Real.real_sqrt_le_nat_sqrt_succ
        have : (Groups.gap u v : ℝ) ≤ 2 * (Nat.sqrt (Groups.plaqs b u) : ℝ) + 2 := by linarith
        exact_mod_cast this)
      (fun R hR ↦ by
        obtain ⟨m, v, rel⟩ := mem_filter.1 hR
        exact hdU R m (u, v) rel)
    have e : -(c / 2 / 8) = -(c / 16) := by ring
    rw [e] at main
    refine le_trans (sum_le_sum fun R _ ↦ ?_) main
    have size : (R.card : ℝ) ≤ Real.exp (c / 8 * R.card) := by
      have one := Real.add_one_le_exp (c / 8 * R.card)
      have n0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
      have : (R.card : ℝ) ≤ c / 8 * R.card := le_mul_of_one_le_left n0 (by linarith)
      linarith
    have split' : Real.exp (-(c / 2 / 4) * R.card) =
        Real.exp (-(c / 4) * R.card) * Real.exp (c / 8 * R.card) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hw, split', mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left size (Real.exp_pos _).le) (Real.exp_pos _).le

end ColdIsing.Stepped
