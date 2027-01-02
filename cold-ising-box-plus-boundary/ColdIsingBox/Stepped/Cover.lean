/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Short

/-!
# Decorations near straight times (P7 L13)

Only decorations which reach a time far from all excess matter for cutting the field, and those
have a bounded relevance.  The other relevant decorations near a window are few.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s t : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r rm N₀ ℓ E : ℕ}
  {R : Finset (Cell 2)} {S D : Finset (Finset (Cell 2))}

/-- The cells of a small linked set are close in time. -/
theorem abs_tm_linked (linked : FootLinked R) (card : R.card ≤ N₀) {v w : Cell 2} (hv : v ∈ R)
    (hw : w ∈ R) : |tm s w - tm s v| ≤ 2 * N₀ := by
  have g := gap_le_card linked hv hw
  have := abs_tm_sub_le (s := s) v w
  omega

/-- The plaquettes over the bad pieces of some times are counted by the excess of those times. -/
theorem exists_plaq (h : NearPath s σ a) (V : Finset ℤ) :
    ∃ Pl : Finset (Plaq 2),
      (∀ q ∈ surface a, q.under ∈ bad a → ptime s q.under ∈ V → q ∈ Pl) ∧
      (Pl.card : ℤ) ≤ ∑ v ∈ V, 2 * (texc s a v + 1) := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (Piece 2),
      P = V.biUnion (fun v ↦ (finite_tpieces h v).toFinset) := ⟨_, rfl⟩
  have count : {q ∈ surface a | q.under ∈ P}.ncard = ∑ p ∈ P, platesOver a p :=
    ncard_eq_sum_over h.column P
  have mem : ∀ q ∈ surface a, q.under ∈ bad a → ptime s q.under ∈ V → q.under ∈ P := by
    intro q _ b v
    rw [hP, mem_biUnion]
    exact ⟨_, v, (mem_toFinset_tpieces h _ _).2 ⟨b, rfl⟩⟩
  have finite : {q ∈ surface a | q.under ∈ P}.Finite := by
    refine (P.finite_toSet.biUnion fun p _ ↦ finite_fiber h.column p).subset
      fun q hq ↦ ?_
    exact Set.mem_iUnion₂.2 ⟨q.under, Finset.mem_coe.2 hq.2, hq.1, rfl⟩
  refine ⟨finite.toFinset, fun q hq b v ↦ (Set.Finite.mem_toFinset finite).2
    ⟨hq, mem q hq b v⟩, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ finite, count, Nat.cast_sum, hP,
    sum_biUnion]
  · refine sum_le_sum fun v _ ↦ ?_
    have tot := sum_le_texc h v (T := (finite_tpieces h v).toFinset)
      fun p hp ↦ (mem_toFinset_tpieces h v p).1 hp
    have each : ∑ p ∈ (finite_tpieces h v).toFinset, (platesOver a p : ℤ) ≤
        ∑ p ∈ (finite_tpieces h v).toFinset, 2 * pexc a p := by
      refine sum_le_sum fun p hp ↦ ?_
      have one := one_le_pexc h ((mem_toFinset_tpieces h v p).1 hp).1
      have : (platesOver a p : ℤ) = pexc a p + flatCount p := by
        unfold pexc
        ring
      have : flatCount p ≤ 1 := by cases p <;> simp [flatCount]
      omega
    rw [← mul_sum] at each
    omega
  · intro v _ w _ ne
    change Disjoint (finite_tpieces h v).toFinset (finite_tpieces h w).toFinset
    rw [disjoint_left]
    intro p hv hw
    rw [mem_toFinset_tpieces h] at hv hw
    exact ne (hv.2.symm.trans hw.2)

/-- A relevant plaquette of a set is close to it in time. -/
theorem ptime_relPlaq (linked : FootLinked R) (card : R.card ≤ N₀) {v : Cell 2} (hv : v ∈ R)
    {q : Plaq 2} (hq : q ∈ relPlaq rm R a) :
    q ∈ surface a ∧ q.under ∈ bad a ∧
      |ptime s q.under - tm s v| ≤ 2 * N₀ + 2 * rm + 3 := by
  obtain ⟨sf, b, u, nr, w, hw, g⟩ := hq
  refine ⟨sf, b, ?_⟩
  have one := ptime_badAround (s := s) (a := a) (u := u) (p := q.under)
    (mem_badAround.2 ⟨b, nr⟩)
  have two := abs_le.1 (abs_tm_sub_le (s := s) u w)
  have three := abs_le.1 (abs_tm_linked (s := s) linked card hv hw)
  rw [abs_le]
  omega

/-- **Near a straight time the relevance is bounded.** -/
theorem nR_straight (h : NearPath s σ a) {D₀ : ℕ} {u : ℤ} (cl : Clear D₀ N₀ s a ∅ u)
    (deep : r + 2 * N₀ + 2 * rm + 4 ≤ D₀) (linked : FootLinked R) (card : R.card ≤ N₀)
    {w : Cell 2} (hw : w ∈ R) (close : |tm s w - u| ≤ r) : nR rm N₀ a R ≤ 4 * D₀ := by
  have c := abs_le.1 close
  have big : relBig N₀ R (Groups.plaqs a) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
    obtain ⟨m, load, g⟩ := hp
    have := abs_le.1 (abs_tm_linked (s := s) linked card hw m)
    exact cl.quiet p.1 p.2 load (abs_le.2 (by omega)) g
  obtain ⟨Pl, mem, count⟩ := exists_plaq h (Ico (u - D₀) (u + D₀))
  have sub : relPlaq rm R a ⊆ (Pl : Set (Plaq 2)) := by
    intro q hq
    obtain ⟨sf, b, near⟩ := ptime_relPlaq (s := s) linked card hw hq
    have := abs_le.1 near
    exact mem q sf b (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  have le := Set.ncard_le_ncard sub Pl.finite_toSet
  rw [Set.ncard_coe_finset] at le
  have zero : ∑ v ∈ Ico (u - D₀) (u + D₀), 2 * (texc s a v + 1) = 4 * (D₀ : ℤ) := by
    have : ∀ v ∈ Ico (u - D₀) (u + D₀), 2 * (texc s a v + 1) = 2 := by
      intro v hv
      rw [Finset.mem_Ico] at hv
      rw [cl.straight v hv.1 hv.2]
      ring
    rw [sum_congr rfl this, sum_const, Int.card_Ico, nsmul_eq_mul]
    have e : (u + D₀ - (u - D₀)).toNat = 2 * D₀ := by omega
    rw [e]
    push_cast
    ring
  unfold nR
  rw [big, Set.ncard_empty, add_zero]
  omega

/-- The excess of the times of a range inside three windows. -/
theorem sum_texc_le_three (h : NearPath s σ a) (window : ∀ t, wexc s a t ℓ ≤ E) (A : ℤ)
    (V : Finset ℤ) (sub : ∀ v ∈ V, A ≤ v ∧ v < A + 3 * ℓ) : ∑ v ∈ V, texc s a v ≤ 3 * E := by
  have three := wexc_le_mul window 3 A
  have e : wexc s a A (3 * ℓ) =
      ∑ v ∈ (range (3 * ℓ)).image (fun i : ℕ ↦ A + (i : ℤ)), texc s a v := by
    rw [sum_image fun _ _ _ _ e ↦ by simpa using e]
    rfl
  have le : ∑ v ∈ V, texc s a v ≤ wexc s a A (3 * ℓ) := by
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_) fun v _ _ ↦ texc_nonneg h v
    have := sub v hv
    exact mem_image.2 ⟨(v - A).toNat, mem_range.2 (by omega), by omega⟩
  exact le.trans (by exact_mod_cast three)

/-- **Few relevant sets reach a given set of times.** -/
theorem card_reach (h : NearPath s σ a) (hN : 108 ≤ N₀) (t : ℤ)
    (window : ∀ t, wexc s a t ℓ ≤ E) (len : 7 ≤ ℓ) (loadE : 8 * E + 4 + 2 * N₀ ≤ ℓ)
    (deep : 2 * N₀ + 2 * rm + 4 ≤ ℓ) (Z : Finset ℤ) (hZ : ∀ v ∈ Z, t < v ∧ v < t + ℓ)
    (hS : ∀ R ∈ S, FootLinked R ∧ R.card ≤ N₀ ∧ 0 < nR rm N₀ a R ∧ ∃ w ∈ R, tm s w ∈ Z) :
    (S.card : ℝ) ≤ Real.exp (5 * N₀) * (2 * (2 * rm + 5) ^ 2 *
      (2 * (3 * E + Z.card * (4 * N₀ + 4 * rm + 7))) + 98 * (72 * E)) := by
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℕ, D₁ = 2 * N₀ + 2 * rm + 3 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset ℤ, V = Z.biUnion (fun v ↦ Icc (v - D₁) (v + D₁)) := ⟨_, rfl⟩
  have cardV : V.card ≤ Z.card * (4 * N₀ + 4 * rm + 7) := by
    rw [hV]
    refine card_biUnion_le_card_mul _ _ _ fun v _ ↦ ?_
    rw [Int.card_Icc]
    omega
  obtain ⟨Pl, memPl, countPl⟩ := exists_plaq h V
  have Pl_le : (Pl.card : ℤ) ≤ 2 * (3 * E + Z.card * (4 * N₀ + 4 * rm + 7)) := by
    refine countPl.trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have one := sum_texc_le_three h window (t - ℓ) V fun v hv ↦ by
      rw [hV, mem_biUnion] at hv
      obtain ⟨z, hz, m⟩ := hv
      rw [Finset.mem_Icc] at m
      have := hZ z hz
      omega
    have two : (V.card : ℤ) ≤ Z.card * (4 * N₀ + 4 * rm + 7) := by exact_mod_cast cardV
    omega
  obtain ⟨B, memB, inB, loadB⟩ := exists_big_window h hN t window len
  have hP : ∀ R ∈ S, ∀ q ∈ relPlaq rm R a, q ∈ Pl := by
    intro R hR q hq
    obtain ⟨linked, card, -, w, hw, wZ⟩ := hS R hR
    obtain ⟨sf, b, near⟩ := ptime_relPlaq (s := s) linked card hw hq
    have := abs_le.1 near
    refine memPl q sf b ?_
    rw [hV, mem_biUnion]
    exact ⟨_, wZ, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have hU : ∀ R ∈ S, ∀ p ∈ relBig N₀ R (Groups.plaqs a), p.1 ∈ B := by
    intro R hR p hp
    obtain ⟨linked, card, -, w, hw, wZ⟩ := hS R hR
    obtain ⟨m, load, g⟩ := hp
    have small := load_le h window len (u := p.1) (by omega)
    have gs : (Groups.gap p.1 p.2 : ℤ) ≤ 4 * E + 2 := by
      have sq := Nat.sqrt_le_self (Groups.plaqs a p.1)
      have lt : Real.sqrt (Groups.plaqs a p.1) ≤ Nat.sqrt (Groups.plaqs a p.1) + 1 :=
        Real.real_sqrt_le_nat_sqrt_succ
      have : (Groups.gap p.1 p.2 : ℝ) ≤ 2 * (Nat.sqrt (Groups.plaqs a p.1) : ℝ) + 2 := by
        linarith
      have : Groups.gap p.1 p.2 ≤ 2 * Nat.sqrt (Groups.plaqs a p.1) + 2 := by exact_mod_cast this
      omega
    have one := abs_le.1 (abs_tm_sub_le (s := s) p.1 p.2)
    have two := abs_le.1 (abs_tm_linked (s := s) linked card hw m)
    have := hZ _ wZ
    exact memB p.1 load (by omega) (by omega)
  have reach := sum_relevance_reach (rm := rm) (N₀ := N₀) (b := a) (S := S) (c := 20) le_rfl
    h.column (fun R hR ↦ (hS R hR).1) Pl hP (B := max 108 (2 * E))
    (fun u ↦ by
      rcases le_or_gt (Groups.plaqs a u) 108 with c | c
      · exact c.trans (le_max_left _ _)
      · exact (load_le h window len c).trans (le_max_right _ _)) B hU
  have e : -((20 : ℝ) / 4) = -5 := by norm_num
  rw [e] at reach
  have low : (S.card : ℝ) * Real.exp (-5 * N₀) ≤
      ∑ R ∈ S, Real.exp (-5 * R.card) * nR rm N₀ a R := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun R hR ↦ ?_
    obtain ⟨-, card, pos, -⟩ := hS R hR
    have one : (1 : ℝ) ≤ nR rm N₀ a R := by exact_mod_cast pos
    have two : Real.exp (-5 * N₀) ≤ Real.exp (-5 * R.card) := by
      refine Real.exp_le_exp.2 ?_
      have : (R.card : ℝ) ≤ N₀ := by exact_mod_cast card
      linarith
    exact two.trans (le_mul_of_one_le_right (Real.exp_pos _).le one)
  have top : Real.exp (-5) * (2 * (2 * rm + 5) ^ 2 * Pl.card +
        98 * ∑ u ∈ B, (Groups.plaqs a u : ℝ)) ≤
      2 * (2 * rm + 5) ^ 2 * (2 * (3 * E + Z.card * (4 * N₀ + 4 * rm + 7))) + 98 * (72 * E) := by
    have one : Real.exp (-5) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have two : (Pl.card : ℝ) ≤ 2 * (3 * E + Z.card * (4 * N₀ + 4 * rm + 7)) := by
      exact_mod_cast Pl_le
    have three : ∑ u ∈ B, (Groups.plaqs a u : ℝ) ≤ 72 * E := by exact_mod_cast loadB
    have nn : (0 : ℝ) ≤ 2 * (2 * rm + 5) ^ 2 * Pl.card +
        98 * ∑ u ∈ B, (Groups.plaqs a u : ℝ) := by positivity
    refine (mul_le_of_le_one_left nn one).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left two (by positivity))
      (mul_le_mul_of_nonneg_left three (by norm_num))
  have all := (low.trans reach).trans top
  have inv : Real.exp (5 * N₀) * Real.exp (-5 * N₀) = 1 := by
    rw [← Real.exp_add]
    have : (5 : ℝ) * N₀ + -5 * N₀ = 0 := by ring
    rw [this, Real.exp_zero]
  have := mul_le_mul_of_nonneg_left all (Real.exp_pos (5 * N₀)).le
  rw [mul_left_comm, inv, mul_one] at this
  exact this

end ColdIsing.Stepped
