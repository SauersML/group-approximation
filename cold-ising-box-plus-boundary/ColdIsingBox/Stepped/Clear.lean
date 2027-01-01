/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Drift
public import ColdIsingBox.Ising.GroupsOfWalls
public import ColdIsingBox.Stepped.Local

/-!
# Clear times, and the duration of a defect

A time `j` is *clear* if the field is straight within `r` of `j`, no cell with a large load
reaches the times within `r` of `j`, and no decoration comes within `r` of `j`.  A field which is
straight outside the times `[0, n)` and has no clear time inside has a duration bounded by its
excess and the sizes of its decorations (lemma L7 of `DESIGN-P7.md`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ : ℕ} {D : Finset (Finset (Cell 2))}

/-- **A clear time.** -/
structure Clear (r N₀ : ℕ) (s : ℤ) (a : Cell 2 → Col) (D : Finset (Finset (Cell 2)))
    (j : ℤ) : Prop where
  straight : ∀ t, j - r ≤ t → t < j + r → texc s a t = 0
  quiet : ∀ u w, N₀ < Groups.plaqs a u → |tm s w - j| ≤ r →
    ¬(Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u)
  apart : ∀ R ∈ D, ∀ w ∈ R, (r : ℤ) < |tm s w - j|

/-- The additional plaquettes over `p` beyond the one of a straight face. -/
noncomputable def xexc (a : Cell 2 → Col) : Piece 2 → ℤ
  | .cell x => pexc a (.cell x)
  | .face x i => pexc a (.face x i) - 1

theorem xexc_nonneg (h : NearPath s σ a) {p : Piece 2} (hp : p ∈ bad a) : 0 ≤ xexc a p := by
  have := one_le_pexc h hp
  cases p <;> simp only [xexc] <;> omega

theorem plates_le_xexc (h : NearPath s σ a) {p : Piece 2} (hp : p ∈ bad a) :
    2 * (platesOver a p : ℤ) ≤ 3 * xexc a p + 2 := by
  have := one_le_pexc h hp
  cases p with
  | cell x =>
    have := two_le_pexc_cell h hp
    have e : pexc a (.cell x) = platesOver a (.cell x) - 1 := rfl
    simp only [xexc]
    omega
  | face x i =>
    have e := pexc_face (a := a) x i
    simp only [xexc]
    omega

/-- The excess beyond the straight faces of one time. -/
theorem sum_xexc_le_texc (h : NearPath s σ a) (t : ℤ) :
    ∑ p ∈ (finite_tpieces h t).toFinset, xexc a p ≤ texc s a t := by
  rw [texc_eq h]
  obtain ⟨x, i, hb, ht⟩ := exists_face h t
  have mem : Piece.face x i ∈ (finite_tpieces h t).toFinset :=
    (mem_toFinset_tpieces h t _).2 ⟨hb, ht⟩
  rw [← add_sum_erase _ _ mem, ← add_sum_erase _ (pexc a) mem]
  have rest : ∑ p ∈ (finite_tpieces h t).toFinset.erase (.face x i), xexc a p ≤
      ∑ p ∈ (finite_tpieces h t).toFinset.erase (.face x i), pexc a p := by
    refine sum_le_sum fun p _ ↦ ?_
    cases p <;> simp only [xexc] <;> omega
  have e : xexc a (.face x i) = pexc a (.face x i) - 1 := rfl
  omega

/-- The bad pieces of the times `[0, n)`. -/
noncomputable def winPieces (h : NearPath s σ a) (n : ℕ) : Finset (Piece 2) :=
  (range n).biUnion fun i ↦ (finite_tpieces h (i : ℤ)).toFinset

theorem mem_winPieces (h : NearPath s σ a) {n : ℕ} {p : Piece 2} :
    p ∈ winPieces h n ↔ p ∈ bad a ∧ 0 ≤ ptime s p ∧ ptime s p < n := by
  unfold winPieces
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [mem_range] at hi
    rw [mem_toFinset_tpieces h] at hp
    exact ⟨hp.1, by omega, by omega⟩
  · rintro ⟨hb, h0, h1⟩
    refine ⟨(ptime s p).toNat, mem_range.2 (by omega), (mem_toFinset_tpieces h _ _).2 ⟨hb, ?_⟩⟩
    omega

theorem sum_xexc_le_wexc (h : NearPath s σ a) (n : ℕ) :
    ∑ p ∈ winPieces h n, xexc a p ≤ wexc s a 0 n := by
  unfold winPieces wexc
  rw [sum_biUnion]
  · refine sum_le_sum fun i _ ↦ ?_
    rw [zero_add]
    exact sum_xexc_le_texc h i
  · intro i _ j _ ne
    change Disjoint (finite_tpieces h (i : ℤ)).toFinset (finite_tpieces h (j : ℤ)).toFinset
    rw [disjoint_left]
    intro p hi hj
    rw [mem_toFinset_tpieces h] at hi hj
    exact ne (by omega)

/-- Outside the window there is no excess beyond the straight faces. -/
theorem xexc_out (h : NearPath s σ a) {n : ℕ} (out : ∀ t : ℤ, t < 0 ∨ n ≤ t → texc s a t = 0)
    {p : Piece 2} (hp : p ∈ bad a) (hw : p ∉ winPieces h n) : xexc a p = 0 := by
  rw [mem_winPieces] at hw
  have o : ptime s p < 0 ∨ (n : ℤ) ≤ ptime s p := by
    by_contra c
    exact hw ⟨hp, by omega, by omega⟩
  have le := sum_xexc_le_texc h (ptime s p)
  rw [out _ o] at le
  have := single_le_sum (f := xexc a) (fun q hq ↦
    xexc_nonneg h ((mem_toFinset_tpieces h _ _).1 hq).1)
    ((mem_toFinset_tpieces h (ptime s p) p).2 ⟨hp, rfl⟩)
  have := xexc_nonneg h hp
  omega

/-! ## The load of a cell -/

/-- The pieces which can have a vertex in common with the cell `u`. -/
noncomputable def around (u : Cell 2) : Finset (Piece 2) :=
  (Groups.cube u 1).image Piece.cell ∪
    (Groups.cube u 1 ×ˢ (univ : Finset (Fin 2))).image fun q ↦ Piece.face q.1 q.2

theorem card_around (u : Cell 2) : (around u).card ≤ 27 := by
  have c : (Groups.cube u 1).card = 9 := by
    rw [Groups.card_cube]
    norm_num
  refine (card_union_le _ _).trans ?_
  have a := card_image_le (s := Groups.cube u 1) (f := (Piece.cell : Cell 2 → Piece 2))
  have b := card_image_le (s := Groups.cube u 1 ×ˢ (univ : Finset (Fin 2)))
    (f := fun q ↦ Piece.face q.1 q.2)
  rw [card_product, c, card_univ, Fintype.card_fin] at b
  omega

theorem mem_around {p : Piece 2} {u : Cell 2} (h : u ∈ near {p}) : p ∈ around u := by
  obtain ⟨v, ⟨q, hq, hvq⟩, hvu⟩ := h
  rw [Set.mem_singleton_iff.1 hq] at hvq
  have hv : ∀ j, u j ≤ v j ∧ v j ≤ u j + 1 := hvu
  have close : ∀ x : Cell 2, (∀ j, x j ≤ v j ∧ v j ≤ x j + 1) → x ∈ Groups.cube u 1 := by
    intro x hx
    refine Groups.mem_cube.2 (Groups.gap_le_iff.2 fun j ↦ ?_)
    have := hx j
    have := hv j
    omega
  unfold around
  rw [mem_union, mem_image, mem_image]
  cases p with
  | cell x => exact Or.inl ⟨x, close x hvq, rfl⟩
  | face x i => exact Or.inr ⟨(x, i), mem_product.2 ⟨close x hvq.2, mem_univ _⟩, rfl⟩

/-- The bad pieces with a vertex in common with `u`. -/
noncomputable def badAround (a : Cell 2 → Col) (u : Cell 2) : Finset (Piece 2) :=
  (around u).filter fun p ↦ p ∈ bad a ∧ u ∈ near {p}

theorem mem_badAround {p : Piece 2} {u : Cell 2} :
    p ∈ badAround a u ↔ p ∈ bad a ∧ u ∈ near {p} := by
  unfold badAround
  rw [mem_filter]
  exact and_iff_right_of_imp fun h ↦ mem_around h.2

theorem plaqs_eq_sum (h : NearPath s σ a) (u : Cell 2) :
    Groups.plaqs a u = ∑ p ∈ badAround a u, platesOver a p := by
  rw [← ncard_eq_sum_over h.column, Groups.plaqs]
  refine congrArg Set.ncard (Set.ext fun q ↦ ?_)
  change q ∈ surface a ∧ q.under ∈ bad a ∧ u ∈ near {q.under} ↔
    q ∈ surface a ∧ q.under ∈ badAround a u
  rw [mem_badAround]

/-- A large load is mostly excess. -/
theorem plaqs_le_xexc (h : NearPath s σ a) {u : Cell 2} (hu : 108 < Groups.plaqs a u) :
    (Groups.plaqs a u : ℤ) ≤ 2 * ∑ p ∈ badAround a u, xexc a p := by
  have e : (Groups.plaqs a u : ℤ) = ∑ p ∈ badAround a u, (platesOver a p : ℤ) := by
    rw [plaqs_eq_sum h, Nat.cast_sum]
  have le : ∑ p ∈ badAround a u, 2 * (platesOver a p : ℤ) ≤
      ∑ p ∈ badAround a u, (3 * xexc a p + 2) :=
    sum_le_sum fun p hp ↦ plates_le_xexc h (mem_badAround.1 hp).1
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← e] at le
  have c : (badAround a u).card ≤ 27 := (card_filter_le _ _).trans (card_around u)
  omega

/-- The cells with a large load. -/
def bigCells (N₀ : ℕ) (a : Cell 2 → Col) : Set (Cell 2) := {u | N₀ < Groups.plaqs a u}

theorem exists_big (h : NearPath s σ a) {n : ℕ}
    (out : ∀ t : ℤ, t < 0 ∨ n ≤ t → texc s a t = 0) (hN : 108 ≤ N₀) :
    ∃ B : Finset (Cell 2), (∀ u, u ∈ B ↔ u ∈ bigCells N₀ a) ∧
      ∑ u ∈ B, (Groups.plaqs a u : ℤ) ≤ 18 * wexc s a 0 n := by
  have reduce : ∀ u, N₀ < Groups.plaqs a u →
      (Groups.plaqs a u : ℤ) ≤ 2 * ∑ p ∈ winPieces h n, if u ∈ near {p} then xexc a p else 0 := by
    intro u hu
    refine (plaqs_le_xexc h (by omega)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← sum_filter]
    have e : ∑ p ∈ badAround a u, xexc a p =
        ∑ p ∈ (badAround a u).filter (· ∈ winPieces h n), xexc a p := by
      refine (sum_subset (filter_subset _ _) fun p hp np ↦ ?_).symm
      exact xexc_out h out (mem_badAround.1 hp).1 fun c ↦ np (mem_filter.2 ⟨hp, c⟩)
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p hp _ ↦ ?_
    · rw [mem_filter] at hp ⊢
      exact ⟨hp.2, (mem_badAround.1 hp.1).2⟩
    · exact xexc_nonneg h ((mem_winPieces h).1 (mem_filter.1 hp).1).1
  obtain ⟨B, hB⟩ : ∃ B : Finset (Cell 2), B = ((winPieces h n).biUnion fun p ↦ pcells p).filter
      fun u ↦ N₀ < Groups.plaqs a u := ⟨_, rfl⟩
  have mem : ∀ u, u ∈ B ↔ u ∈ bigCells N₀ a := by
    intro u
    rw [hB, mem_filter]
    refine and_iff_right_of_imp fun hu ↦ ?_
    have le := reduce u hu
    by_contra c
    rw [sum_eq_zero fun p hp ↦ if_neg fun m ↦ c (mem_biUnion.2 ⟨p, hp, mem_pcells.2 m⟩)] at le
    change N₀ < Groups.plaqs a u at hu
    omega
  refine ⟨B, mem, ?_⟩
  refine (sum_le_sum fun u hu ↦ reduce u ((mem u).1 hu)).trans ?_
  rw [← mul_sum, sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun p ↦ 9 * xexc a p) fun p hp ↦ ?_)
    zero_le_two).trans ?_
  · have nn := xexc_nonneg h ((mem_winPieces h).1 hp).1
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
    have := sum_xexc_le_wexc h n
    omega

/-! ## The duration -/

/-- The times within `r` of `t`. -/
noncomputable def timesNear (r : ℕ) (t : ℤ) : Finset ℤ := Icc (t - r) (t + r)

theorem mem_timesNear {r : ℕ} {t j : ℤ} : j ∈ timesNear r t ↔ |t - j| ≤ r := by
  unfold timesNear
  rw [mem_Icc, abs_le]
  omega

theorem card_timesNear (r : ℕ) (t : ℤ) : (timesNear r t).card = 2 * r + 1 := by
  unfold timesNear
  rw [Int.card_Icc]
  omega

theorem abs_tm_sub_le (u w : Cell 2) : |tm s w - tm s u| ≤ 2 * (Groups.gap u w : ℤ) := by
  have a := Groups.natAbs_le_gap u w 0
  have b := Groups.natAbs_le_gap u w 1
  unfold tm
  rw [abs_le]
  omega

/-- **L7, the duration.**  A field which is straight outside `[0, n)` and has no clear time
inside is short compared with its excess and the sizes of its decorations. -/
theorem duration_le (h : NearPath s σ a) {n : ℕ}
    (out : ∀ t : ℤ, t < 0 ∨ n ≤ t → texc s a t = 0) (hN : 108 ≤ N₀)
    (none : ∀ j : ℤ, 0 < j → j < n → ¬Clear r N₀ s a D j) :
    (n : ℤ) ≤ 1 + (38 * r + 200) * wexc s a 0 n + (2 * r + 1) * ∑ R ∈ D, (R.card : ℤ) := by
  obtain ⟨B, hB, hsum⟩ := exists_big h out hN
  have E0 := wexc_nonneg h 0 n
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = ((range n).image (Nat.cast : ℕ → ℤ)).filter
      (fun t ↦ texc s a t ≠ 0) := ⟨_, rfl⟩
  -- every time inside is covered
  obtain ⟨cover, hcover⟩ : ∃ cover : Finset ℤ, cover =
      (T.biUnion fun t ↦ timesNear r t) ∪
      (B.biUnion fun u ↦ timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u)) ∪
      (D.biUnion fun R ↦ R.biUnion fun w ↦ timesNear r (tm s w)) := ⟨_, rfl⟩
  have sub : Ioo (0 : ℤ) n ⊆ cover := by
    intro j hj
    rw [mem_Ioo] at hj
    have nc := none j hj.1 hj.2
    by_contra miss
    rw [hcover, mem_union, mem_union, not_or, not_or] at miss
    obtain ⟨⟨m1, m2⟩, m3⟩ := miss
    refine nc ⟨fun t ht ht' ↦ ?_, fun u w hu hw hg ↦ ?_, fun R hR w hw ↦ ?_⟩
    · by_contra ne
      have win : 0 ≤ t ∧ t < n := by
        by_contra c
        exact ne (out t (by omega))
      refine m1 (mem_biUnion.2 ⟨t, ?_, mem_timesNear.2 (abs_le.2 (by omega))⟩)
      rw [hT, mem_filter, mem_image]
      exact ⟨⟨t.toNat, mem_range.2 (by omega), by omega⟩, ne⟩
    · refine m2 (mem_biUnion.2 ⟨u, (hB u).2 hu, mem_timesNear.2 ?_⟩)
      have gs : (Groups.gap u w : ℤ) ≤ 2 * Nat.sqrt (Groups.plaqs a u) + 2 := by
        have lt : Real.sqrt (Groups.plaqs a u) ≤ Nat.sqrt (Groups.plaqs a u) + 1 :=
          Real.real_sqrt_le_nat_sqrt_succ
        have : (Groups.gap u w : ℝ) ≤ 2 * (Nat.sqrt (Groups.plaqs a u) : ℝ) + 2 := by linarith
        exact_mod_cast this
      have a1 := abs_tm_sub_le (s := s) u w
      rw [abs_le] at a1 hw ⊢
      push_cast
      omega
    · by_contra c
      rw [not_lt] at c
      exact m3 (mem_biUnion.2 ⟨R, hR, mem_biUnion.2 ⟨w, hw, mem_timesNear.2 c⟩⟩)
  have c1 : ((T.biUnion fun t ↦ timesNear r t).card : ℤ) ≤ (2 * r + 1) * wexc s a 0 n := by
    have tc : (T.card : ℤ) ≤ wexc s a 0 n := by
      have e : wexc s a 0 n = ∑ t ∈ (range n).image (Nat.cast : ℕ → ℤ), texc s a t := by
        rw [sum_image fun _ _ _ _ e ↦ Int.ofNat_inj.1 e]
        exact sum_congr rfl fun i _ ↦ by rw [zero_add]
      rw [e, card_eq_sum_ones, Nat.cast_sum, hT, sum_filter]
      refine sum_le_sum fun t _ ↦ ?_
      have := texc_nonneg h t
      split_ifs <;> omega
    have := card_biUnion_le_card_mul T (fun t ↦ timesNear r t) (2 * r + 1)
      fun t _ ↦ (card_timesNear r t).le
    have : ((T.biUnion fun t ↦ timesNear r t).card : ℤ) ≤ T.card * (2 * r + 1) := by
      exact_mod_cast this
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left tc (by omega)
  have c2 : ((B.biUnion fun u ↦
      timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u)).card : ℤ) ≤
        (2 * r + 10) * ∑ u ∈ B, (Groups.plaqs a u : ℤ) := by
    have le := card_biUnion_le (s := B)
      (t := fun u ↦ timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u))
    have each : ∀ u ∈ B, (timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u)).card ≤
        (2 * r + 10) * Groups.plaqs a u := by
      intro u hu
      have big : N₀ < Groups.plaqs a u := (hB u).1 hu
      have sq := Nat.sqrt_le_self (Groups.plaqs a u)
      rw [card_timesNear]
      have : (2 * r + 10) * Groups.plaqs a u =
          2 * r * Groups.plaqs a u + 10 * Groups.plaqs a u := by ring
      have : 2 * r ≤ 2 * r * Groups.plaqs a u := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have := le.trans (sum_le_sum each)
    rw [← mul_sum] at this
    have : ((B.biUnion fun u ↦
        timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u)).card : ℤ) ≤
          (2 * r + 10) * ((∑ u ∈ B, Groups.plaqs a u : ℕ) : ℤ) := by
      exact_mod_cast this
    rwa [Nat.cast_sum] at this
  have c3 : ((D.biUnion fun R ↦ R.biUnion fun w ↦ timesNear r (tm s w)).card : ℤ) ≤
      (2 * r + 1) * ∑ R ∈ D, (R.card : ℤ) := by
    have le : (D.biUnion fun R ↦ R.biUnion fun w ↦ timesNear r (tm s w)).card ≤
        ∑ R ∈ D, R.card * (2 * r + 1) := by
      refine card_biUnion_le.trans (sum_le_sum fun R _ ↦ ?_)
      exact card_biUnion_le_card_mul _ _ _ fun w _ ↦ (card_timesNear r _).le
    rw [← sum_mul] at le
    have : ((D.biUnion fun R ↦ R.biUnion fun w ↦ timesNear r (tm s w)).card : ℤ) ≤
        ((∑ R ∈ D, R.card : ℕ) : ℤ) * (2 * r + 1) := by exact_mod_cast le
    rw [Nat.cast_sum] at this
    rwa [mul_comm]
  have card := card_le_card sub
  rw [Int.card_Ioo] at card
  have split : cover.card ≤ (T.biUnion fun t ↦ timesNear r t).card +
      (B.biUnion fun u ↦ timesNear (r + 4 * Nat.sqrt (Groups.plaqs a u) + 4) (tm s u)).card +
      (D.biUnion fun R ↦ R.biUnion fun w ↦ timesNear r (tm s w)).card := by
    rw [hcover]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have c4 : (2 * (r : ℤ) + 10) * ∑ u ∈ B, (Groups.plaqs a u : ℤ) ≤
      (2 * r + 10) * (18 * wexc s a 0 n) := mul_le_mul_of_nonneg_left hsum (by omega)
  have total : (n : ℤ) ≤ 1 + (2 * r + 1) * wexc s a 0 n + (2 * r + 10) * (18 * wexc s a 0 n) +
      (2 * r + 1) * ∑ R ∈ D, (R.card : ℤ) := by
    omega
  have e : (38 * (r : ℤ) + 200) * wexc s a 0 n = (2 * r + 1) * wexc s a 0 n +
      (2 * r + 10) * (18 * wexc s a 0 n) + 19 * wexc s a 0 n := by ring
  omega

end ColdIsing.Stepped
