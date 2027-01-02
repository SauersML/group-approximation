/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Glue
public import ColdIsingBox.Stepped.Confine

/-!
# Plaquettes and loads of a window of times
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s A B : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col}

theorem platesOver_le_two_pexc (h : NearPath s σ a) {p : Piece 2} (hp : p ∈ bad a) :
    (platesOver a p : ℤ) ≤ 2 * pexc a p := by
  have one := one_le_pexc h hp
  cases p with
  | cell x =>
    have two := two_le_pexc_cell h hp
    have f : flatCount (Piece.cell x) = 1 := rfl
    unfold pexc at two ⊢
    rw [f] at two ⊢
    omega
  | face x i =>
    rw [pexc_face] at one ⊢
    omega

/-- The plaquettes over bad pieces of the times in `[A, B)`. -/
theorem sum_platesOver_window (h : NearPath s σ a) {P : Finset (Piece 2)}
    (hP : ∀ p ∈ P, p ∈ bad a ∧ A ≤ ptime s p ∧ ptime s p < B) :
    ∑ p ∈ P, (platesOver a p : ℤ) ≤ 2 * ∑ t ∈ Ico A B, (texc s a t + 1) := by
  have maps : ∀ p ∈ P, ptime s p ∈ Ico A B := fun p hp ↦ mem_Ico.2 (hP p hp).2
  rw [← sum_fiberwise_of_maps_to maps, mul_sum]
  refine sum_le_sum fun t _ ↦ ?_
  have le := sum_le_texc h t (T := P.filter fun p ↦ ptime s p = t) fun p hp ↦ by
    obtain ⟨p1, p2⟩ := mem_filter.1 hp
    exact ⟨(hP p p1).1, p2⟩
  refine le_trans (sum_le_sum fun p hp ↦
    platesOver_le_two_pexc h (hP p (mem_filter.1 hp).1).1) ?_
  rw [← mul_sum]
  omega

/-- The number of plaquettes of a window. -/
theorem card_plaq_window (h : NearPath s σ a) {Pl : Finset (Plaq 2)}
    (hPl : ∀ q ∈ Pl, q ∈ surface a ∧ q.under ∈ bad a ∧ A ≤ ptime s q.under ∧
      ptime s q.under < B) :
    (Pl.card : ℤ) ≤ 2 * ∑ t ∈ Ico A B, (texc s a t + 1) := by
  have sum := sum_platesOver_window (A := A) (B := B) h (P := Pl.image Plaq.under) fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    exact (hPl q hq).2
  refine le_trans ?_ sum
  rw [← Nat.cast_sum, ← ncard_eq_sum_over h.column, Nat.cast_le, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun q hq ↦ ⟨(hPl q hq).1, mem_image_of_mem _ hq⟩) ?_
  refine ((Pl.image Plaq.under).finite_toSet.biUnion fun p _ ↦
    finite_fiber h.column p).subset fun q hq ↦ ?_
  exact Set.mem_iUnion₂.2 ⟨q.under, mem_coe.2 hq.2, hq.1, rfl⟩

/-- The loads of the cells of a window. -/
theorem sum_plaqs_window (h : NearPath s σ a) {U : Finset (Cell 2)}
    (hU : ∀ u ∈ U, A + 3 ≤ tm s u ∧ tm s u + 3 ≤ B) :
    ∑ u ∈ U, (Groups.plaqs a u : ℤ) ≤ 18 * ∑ t ∈ Ico A B, (texc s a t + 1) := by
  have sum := sum_platesOver_window (A := A) (B := B) h (P := U.biUnion (badAround a))
    fun p hp ↦ by
      obtain ⟨u, hu, hp⟩ := mem_biUnion.1 hp
      rw [mem_badAround] at hp
      have t := ptime_near (s := s) hp.2
      have w := hU u hu
      exact ⟨hp.1, by omega, by omega⟩
  have nine : ∑ u ∈ U, (Groups.plaqs a u : ℤ) ≤
      9 * ∑ p ∈ U.biUnion (badAround a), (platesOver a p : ℤ) := by
    have e : ∀ u ∈ U, (Groups.plaqs a u : ℤ) =
        ∑ p ∈ U.biUnion (badAround a),
          if p ∈ badAround a u then (platesOver a p : ℤ) else 0 := by
      intro u hu
      rw [plaqs_eq_sum h, Nat.cast_sum, sum_ite_mem,
        inter_eq_right.2 (subset_biUnion_of_mem (badAround a) hu)]
    rw [sum_congr rfl e, sum_comm, mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have nine : ∀ c : Cell 2, (Groups.cube c 1).card = 9 := fun c ↦ by
      rw [Groups.card_cube]
      norm_num
    have le : (U.filter fun u ↦ p ∈ badAround a u).card ≤ 9 := by
      have sub : ∃ c : Cell 2, (U.filter fun u ↦ p ∈ badAround a u) ⊆ Groups.cube c 1 := by
        refine ⟨match p with | .cell x => x | .face x _ => x, fun u hu ↦ ?_⟩
        have near' := (mem_badAround.1 (mem_filter.1 hu).2).2
        have m := mem_around near'
        have flip : ∀ c : Cell 2, c ∈ Groups.cube u 1 → u ∈ Groups.cube c 1 := by
          intro c hc
          rw [Groups.mem_cube] at hc ⊢
          refine Groups.gap_le_iff.2 fun i ↦ ?_
          have := Groups.gap_le_iff.1 hc i
          omega
        unfold around at m
        rcases mem_union.1 m with m | m
        · obtain ⟨c, hc, rfl⟩ := mem_image.1 m
          exact flip c hc
        · obtain ⟨c, hc, rfl⟩ := mem_image.1 m
          exact flip c.1 (mem_product.1 hc).1
      obtain ⟨c, sub⟩ := sub
      exact (card_le_card sub).trans (nine c).le
    exact_mod_cast le
  linarith

end ColdIsing.Stepped
