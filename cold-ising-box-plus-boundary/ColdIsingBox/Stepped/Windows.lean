/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Lower

/-!
# Fields with little excess in every window (P7 L13)

Such a field has many clear times in every window, so decorations which cut it into short blocks
carry most of the weight.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ : ℕ}

/-- The extra plaquettes of pieces in a window are at most the excess of the window. -/
theorem sum_xexc_le_window (h : NearPath s σ a) (A : ℤ) (n : ℕ) (P : Finset (Piece 2))
    (hP : ∀ p ∈ P, p ∈ bad a ∧ A ≤ ptime s p ∧ ptime s p < A + n) :
    ∑ p ∈ P, xexc a p ≤ wexc s a A n := by
  have maps : ∀ p ∈ P, (ptime s p - A).toNat ∈ range n := by
    intro p hp
    have := hP p hp
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to maps]
  unfold wexc
  refine sum_le_sum fun i _ ↦ le_trans ?_ (sum_xexc_le_texc h (A + i))
  refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p hp _ ↦ ?_
  · obtain ⟨m, e⟩ := mem_filter.1 hp
    have := hP p m
    exact (mem_toFinset_tpieces h _ _).2 ⟨this.1, by omega⟩
  · exact xexc_nonneg h ((mem_toFinset_tpieces h _ _).1 hp).1

theorem wexc_add (A : ℤ) (m n : ℕ) :
    wexc s a A (m + n) = wexc s a A m + wexc s a (A + m) n := by
  unfold wexc
  rw [sum_range_add]
  refine congrArg₂ _ rfl (sum_congr rfl fun i _ ↦ ?_)
  rw [Nat.cast_add, add_assoc]

theorem wexc_le_mul {ℓ E : ℕ} (window : ∀ t, wexc s a t ℓ ≤ E) (k : ℕ) (A : ℤ) :
    wexc s a A (k * ℓ) ≤ k * E := by
  induction k with
  | zero => simp [wexc]
  | succ k ih =>
    rw [Nat.succ_mul, wexc_add, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (window _)

/-- The pieces of a large cell are close to it in time. -/
theorem ptime_badAround {u : Cell 2} {p : Piece 2} (hp : p ∈ badAround a u) :
    tm s u - 3 ≤ ptime s p ∧ ptime s p ≤ tm s u + 3 := by
  have m : p ∈ around u := mem_around (mem_badAround.1 hp).2
  have close : ∀ x ∈ Groups.cube u 1, |tm s x - tm s u| ≤ 2 := by
    intro x hx
    have g := Groups.mem_cube.1 hx
    have := abs_tm_sub_le (s := s) u x
    omega
  unfold around at m
  rw [mem_union, mem_image, mem_image] at m
  rcases m with ⟨x, hx, rfl⟩ | ⟨⟨x, i⟩, hx, rfl⟩
  · have := abs_le.1 (close x hx)
    rw [ptime_cell]
    omega
  · have := abs_le.1 (close x (mem_product.1 hx).1)
    fin_cases i
    · have e : ptime s (Piece.face x 0) = tm s x := ptime_zero x
      simp only [Fin.zero_eta]
      omega
    · have e : ptime s (Piece.face x 1) = tm s x - 1 := ptime_one x
      simp only [Fin.mk_one]
      omega

/-- With little excess in every window all large loads are small. -/
theorem load_le (h : NearPath s σ a) {ℓ E : ℕ} (window : ∀ t, wexc s a t ℓ ≤ E) (len : 7 ≤ ℓ)
    {u : Cell 2} (hu : 108 < Groups.plaqs a u) : Groups.plaqs a u ≤ 2 * E := by
  have one := plaqs_le_xexc h hu
  have two := sum_xexc_le_window h (tm s u - 3) ℓ (badAround a u) fun p hp ↦ by
    have := ptime_badAround (s := s) hp
    exact ⟨(mem_badAround.1 hp).1, by omega, by omega⟩
  have := window (tm s u - 3)
  omega

/-- The large loads near a window are few. -/
theorem exists_big_window (h : NearPath s σ a) (hN : 108 ≤ N₀) (t : ℤ) {ℓ E : ℕ}
    (window : ∀ t, wexc s a t ℓ ≤ E) (len : 7 ≤ ℓ) :
    ∃ B : Finset (Cell 2),
      (∀ u, N₀ < Groups.plaqs a u → t - ℓ ≤ tm s u → tm s u ≤ t + 2 * ℓ → u ∈ B) ∧
      (∀ u ∈ B, N₀ < Groups.plaqs a u ∧ t - ℓ ≤ tm s u ∧ tm s u ≤ t + 2 * ℓ) ∧
      ∑ u ∈ B, (Groups.plaqs a u : ℤ) ≤ 72 * E := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (Piece 2), P = (range (4 * ℓ)).biUnion
      (fun i : ℕ ↦ (finite_tpieces h (t - ℓ - 3 + i)).toFinset) := ⟨_, rfl⟩
  have memP : ∀ p, p ∈ bad a → t - ℓ - 3 ≤ ptime s p → ptime s p < t - ℓ - 3 + (4 * ℓ : ℕ) →
      p ∈ P := by
    intro p hp lo hi
    rw [hP, mem_biUnion]
    refine ⟨(ptime s p - (t - ℓ - 3)).toNat, mem_range.2 (by omega), ?_⟩
    exact (mem_toFinset_tpieces h _ _).2 ⟨hp, by omega⟩
  have inP : ∀ p ∈ P, p ∈ bad a ∧ t - ℓ - 3 ≤ ptime s p ∧
      ptime s p < t - ℓ - 3 + (4 * ℓ : ℕ) := by
    intro p hp
    rw [hP, mem_biUnion] at hp
    obtain ⟨i, hi, m⟩ := hp
    rw [mem_range] at hi
    obtain ⟨b, e⟩ := (mem_toFinset_tpieces h _ _).1 m
    exact ⟨b, by omega, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (Cell 2), B = (P.biUnion fun p ↦ pcells p).filter
      (fun u ↦ N₀ < Groups.plaqs a u ∧ t - ℓ ≤ tm s u ∧ tm s u ≤ t + 2 * ℓ) := ⟨_, rfl⟩
  have reduce : ∀ u, N₀ < Groups.plaqs a u → t - ℓ ≤ tm s u → tm s u ≤ t + 2 * ℓ →
      (Groups.plaqs a u : ℤ) ≤ 2 * ∑ p ∈ P, if u ∈ near {p} then xexc a p else 0 := by
    intro u hu lo hi
    refine (plaqs_le_xexc h (by omega)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p hp _ ↦ ?_
    · obtain ⟨b, nr⟩ := mem_badAround.1 hp
      have := ptime_badAround (s := s) hp
      exact mem_filter.2 ⟨memP p b (by omega) (by omega), nr⟩
    · exact xexc_nonneg h (inP p (mem_filter.1 hp).1).1
  have memB : ∀ u, N₀ < Groups.plaqs a u → t - ℓ ≤ tm s u → tm s u ≤ t + 2 * ℓ → u ∈ B := by
    intro u hu lo hi
    rw [hB, mem_filter]
    refine ⟨?_, hu, lo, hi⟩
    have le := reduce u hu lo hi
    by_contra c
    rw [sum_eq_zero fun p hp ↦ if_neg fun m ↦ c (mem_biUnion.2 ⟨p, hp, mem_pcells.2 m⟩)] at le
    omega
  have inB : ∀ u ∈ B, N₀ < Groups.plaqs a u ∧ t - ℓ ≤ tm s u ∧ tm s u ≤ t + 2 * ℓ := by
    intro u hu
    rw [hB, mem_filter] at hu
    exact hu.2
  have load : ∑ u ∈ B, (Groups.plaqs a u : ℤ) ≤ 72 * E := by
    refine (sum_le_sum fun u hu ↦ reduce u (inB u hu).1 (inB u hu).2.1 (inB u hu).2.2).trans ?_
    rw [← mul_sum, sum_comm]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun p ↦ 9 * xexc a p) fun p hp ↦ ?_)
      zero_le_two).trans ?_
    · have nn := xexc_nonneg h (inP p hp).1
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ nn
      obtain ⟨x, hx⟩ : ∃ x : Cell 2, ∀ u ∈ near {p}, u ∈ Groups.cube x 1 := by
        have key : ∀ x : Cell 2, (∀ v ∈ p.verts, ∀ j, x j ≤ v j ∧ v j ≤ x j + 1) →
            ∀ u ∈ near {p}, u ∈ Groups.cube x 1 := by
          rintro x hx u ⟨v, ⟨q, hq, hvq⟩, hvu⟩
          rw [Set.mem_singleton_iff.1 hq] at hvq
          have hv : ∀ j, u j ≤ v j ∧ v j ≤ u j + 1 := hvu
          refine Groups.mem_cube.2 (Groups.gap_le_iff.2 fun j ↦ ?_)
          have := hx v hvq j
          have := hv j
          omega
        cases p with
        | cell x => exact ⟨x, key x fun v hv ↦ hv⟩
        | face x i => exact ⟨x, key x fun v hv ↦ hv.2⟩
      have c : (B.filter fun u ↦ u ∈ near {p}).card ≤ 9 := by
        refine (card_le_card fun u hu ↦ hx u (mem_filter.1 hu).2).trans (le_of_eq ?_)
        rw [Groups.card_cube]
        norm_num
      exact_mod_cast c
    · rw [← mul_sum]
      have one := sum_xexc_le_window h (t - ℓ - 3) (4 * ℓ) P inP
      have two := wexc_le_mul window 4 (t - ℓ - 3)
      omega
  exact ⟨B, memB, inB, load⟩

/-- **A field with little excess in every window has many clear times in every window.** -/
theorem card_clear_window (h : NearPath s σ a) (hN : 108 ≤ N₀) (t : ℤ) {ℓ E : ℕ}
    (window : ∀ t, wexc s a t ℓ ≤ E) (reach : r + 8 * E + 4 ≤ ℓ) (len : 7 ≤ ℓ) :
    ∃ C : Finset ℤ, (∀ u ∈ C, t < u ∧ u < t + ℓ) ∧ (∀ u ∈ C, Clear r N₀ s a ∅ u) ∧
      (ℓ : ℤ) ≤ C.card + 1 + (2 * r + 1) * (3 * E) + (2 * r + 10) * (72 * E) := by
  obtain ⟨C, hC⟩ : ∃ C : Finset ℤ, C = (Ioo t (t + ℓ)).filter (Clear r N₀ s a ∅) :=
    ⟨_, rfl⟩
  have memC : ∀ u, u ∈ C ↔ (t < u ∧ u < t + ℓ) ∧ Clear r N₀ s a ∅ u := by
    intro u
    rw [hC, mem_filter, mem_Ioo]
  refine ⟨C, fun u hu ↦ ((memC u).1 hu).1, fun u hu ↦ ((memC u).1 hu).2, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = ((range (3 * ℓ)).image
      (fun i : ℕ ↦ t - r + (i : ℤ))).filter (fun v ↦ texc s a v ≠ 0) := ⟨_, rfl⟩
  obtain ⟨B, memB, inB, load⟩ := exists_big_window h hN t window len
  have cover : Ioo t (t + ℓ) ⊆ C ∪ (T.biUnion fun v ↦ timesNear r v) ∪
      (B.biUnion fun u ↦ timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u)) := by
    intro j hj
    rw [mem_Ioo] at hj
    by_contra miss
    rw [mem_union, mem_union, not_or, not_or] at miss
    obtain ⟨⟨m0, m1⟩, m2⟩ := miss
    refine m0 ((memC j).2 ⟨hj, fun v hv hv' ↦ ?_, fun u w hu hw hg ↦ ?_, fun R hR ↦ ?_⟩)
    · by_contra ne
      refine m1 (mem_biUnion.2 ⟨v, ?_, mem_timesNear.2 (abs_le.2 (by omega))⟩)
      rw [hT, mem_filter, mem_image]
      exact ⟨⟨(v - (t - r)).toNat, mem_range.2 (by omega), by omega⟩, ne⟩
    · have small := load_le h window len (u := u) (by omega)
      have sq := Nat.sqrt_le_self (Groups.plaqs a u)
      have gs : (Groups.gap u w : ℤ) ≤ 2 * Nat.sqrt (Groups.plaqs a u) + 2 := by
        have lt : Real.sqrt (Groups.plaqs a u) ≤ Nat.sqrt (Groups.plaqs a u) + 1 :=
          Real.real_sqrt_le_nat_sqrt_succ
        have : (Groups.gap u w : ℝ) ≤ 2 * (Nat.sqrt (Groups.plaqs a u) : ℝ) + 2 := by linarith
        exact_mod_cast this
      have a1 := abs_tm_sub_le (s := s) u w
      rw [abs_le] at a1 hw
      refine m2 (mem_biUnion.2 ⟨u, memB u hu (by omega) (by omega), mem_timesNear.2 ?_⟩)
      rw [abs_le]
      push_cast
      omega
    · exact absurd hR (notMem_empty R)
  have c1 : ((T.biUnion fun v ↦ timesNear r v).card : ℤ) ≤ (2 * r + 1) * (3 * E) := by
    have tc : (T.card : ℤ) ≤ 3 * E := by
      have three := wexc_le_mul window 3 (t - r)
      have e : wexc s a (t - r) (3 * ℓ) =
          ∑ v ∈ (range (3 * ℓ)).image (fun i : ℕ ↦ t - r + (i : ℤ)), texc s a v := by
        rw [sum_image fun _ _ _ _ e ↦ by simpa using e]
        rfl
      have le : (T.card : ℤ) ≤ wexc s a (t - r) (3 * ℓ) := by
        rw [e, card_eq_sum_ones, Nat.cast_sum, hT, sum_filter]
        refine sum_le_sum fun v _ ↦ ?_
        have := texc_nonneg h v
        split_ifs <;> omega
      exact le.trans (by exact_mod_cast three)
    have := card_biUnion_le_card_mul T (fun v ↦ timesNear r v) (2 * r + 1)
      fun v _ ↦ (card_timesNear r v).le
    have : ((T.biUnion fun v ↦ timesNear r v).card : ℤ) ≤ T.card * (2 * r + 1) := by
      exact_mod_cast this
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left tc (by omega)
  have c2 : ((B.biUnion fun u ↦
      timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u)).card : ℤ) ≤
        (2 * r + 10) * (72 * E) := by
    have le := card_biUnion_le (s := B)
      (t := fun u ↦ timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u))
    have each : ∀ u ∈ B, (timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u)).card ≤
        (2 * r + 10) * Groups.plaqs a u := by
      intro u hu
      have big : N₀ < Groups.plaqs a u := (inB u hu).1
      have sq := Nat.sqrt_le_self (Groups.plaqs a u)
      rw [card_timesNear]
      have : (2 * r + 10) * Groups.plaqs a u =
          2 * r * Groups.plaqs a u + 10 * Groups.plaqs a u := by ring
      have : 2 * r ≤ 2 * r * Groups.plaqs a u := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have tot := le.trans (sum_le_sum each)
    rw [← mul_sum] at tot
    have : ((B.biUnion fun u ↦
        timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u)).card : ℤ) ≤
          (2 * r + 10) * ∑ u ∈ B, (Groups.plaqs a u : ℤ) := by
      exact_mod_cast tot
    exact this.trans (mul_le_mul_of_nonneg_left load (by omega))
  have n := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [Int.card_Ioo] at n
  omega

end ColdIsing.Stepped
