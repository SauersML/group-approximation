/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Box
public import ColdIsingBox.Stepped.OneWall

/-!
# The pieces of a normal block in a window of times

The base of a normal block is one infinite wall.  Outside the ends it consists of the tail faces.
The plates over the bad pieces of a window of times are bounded by the excess and the length of
the window.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ} {B : Block r N₀ s} {c₁ c₂ K R : ℤ}

/-- The bad pieces of the times from `a` to `b`. -/
noncomputable def winP (B : Block r N₀ s) (a b : ℤ) : Finset (Piece 2) :=
  (Ico a b).biUnion fun t ↦ (finite_tpieces B.good.near t).toFinset

theorem mem_winP {a b : ℤ} {p : Piece 2} :
    p ∈ winP B a b ↔ p ∈ bad B.b ∧ a ≤ ptime s p ∧ ptime s p < b := by
  unfold winP
  rw [mem_biUnion]
  constructor
  · rintro ⟨t, ht, hp⟩
    rw [mem_toFinset_tpieces B.good.near _ p] at hp
    rw [Finset.mem_Ico] at ht
    exact ⟨hp.1, by omega, by omega⟩
  · rintro ⟨hp, l, u⟩
    exact ⟨ptime s p, Finset.mem_Ico.2 ⟨l, u⟩,
      (mem_toFinset_tpieces B.good.near _ p).2 ⟨hp, rfl⟩⟩

theorem sum_pexc_winP {a b : ℤ} (l : a ≤ 0) (u : (B.n : ℤ) ≤ b) :
    ∑ p ∈ winP B a b, pexc B.b p ≤ B.exc + (b - a) := by
  have h := B.good.near
  have disj : (Ico a b : Set ℤ).PairwiseDisjoint fun t ↦
      (finite_tpieces B.good.near t).toFinset := by
    intro t _ t' _ ne
    change Disjoint (finite_tpieces h t).toFinset (finite_tpieces h t').toFinset
    rw [disjoint_left]
    intro p hp hp'
    rw [mem_toFinset_tpieces h _ p] at hp hp'
    exact ne (hp.2.symm.trans hp'.2)
  have e : ∑ p ∈ winP B a b, pexc B.b p = ∑ t ∈ Ico a b, (texc s B.b t + 1) := by
    unfold winP
    rw [sum_biUnion disj]
    exact sum_congr rfl fun t _ ↦ by rw [texc_eq h, sub_add_cancel]
  have z : ∑ t ∈ Ico a b, texc s B.b t = ∑ t ∈ Ico (0 : ℤ) B.n, texc s B.b t := by
    refine (sum_subset (Ico_subset_Ico l u) fun t _ n ↦ B.straight t ?_).symm
    rw [Finset.mem_Ico] at n
    omega
  have x : B.exc = ∑ t ∈ Ico (0 : ℤ) B.n, texc s B.b t := by
    unfold Block.exc
    refine sum_bij (fun (i : ℕ) _ ↦ (i : ℤ)) (fun i hi ↦ ?_) (fun i _ k _ e ↦ ?_)
      (fun t ht ↦ ?_) fun i _ ↦ rfl
    · rw [mem_range] at hi
      rw [Finset.mem_Ico]
      omega
    · omega
    · rw [Finset.mem_Ico] at ht
      exact ⟨t.toNat, mem_range.2 (by omega), by omega⟩
  have n0 : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  rw [e, sum_add_distrib, z, ← x, sum_const, nsmul_eq_mul, mul_one, Int.card_Ico,
    Int.toNat_of_nonneg (by omega)]

/-- A bad piece has at least one plate, and at most one more than its excess. -/
theorem plates_bounds (B : Block r N₀ s) {p : Piece 2} (hp : p ∈ bad B.b) :
    1 ≤ platesOver B.b p ∧ (platesOver B.b p : ℤ) ≤ 2 * pexc B.b p := by
  have e := one_le_pexc B.good.near hp
  cases p with
  | cell x =>
    have f : flatCount (Piece.cell x) = 1 := rfl
    unfold pexc at e ⊢
    rw [f] at e ⊢
    omega
  | face x i =>
    rw [pexc_face] at e ⊢
    omega

theorem sum_plates_winP {a b : ℤ} (l : a ≤ 0) (u : (B.n : ℤ) ≤ b) :
    ∑ p ∈ winP B a b, (platesOver B.b p : ℤ) ≤ 2 * (B.exc + (b - a)) := by
  refine (sum_le_sum fun p hp ↦ (plates_bounds B (mem_winP.1 hp).1).2).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_pexc_winP l u) zero_le_two

theorem card_winP {a b : ℤ} (l : a ≤ 0) (u : (B.n : ℤ) ≤ b) :
    ((winP B a b).card : ℤ) ≤ B.exc + (b - a) := by
  refine le_trans ?_ (sum_pexc_winP (B := B) l u)
  rw [card_eq_sum_ones, Nat.cast_sum]
  exact sum_le_sum fun p hp ↦ by
    rw [Nat.cast_one]
    exact one_le_pexc B.good.near (mem_winP.1 hp).1

/-- The pieces of a finite wall are between the ends. -/
theorem finite_window {w : Set (Piece 2)} (hw : IsWall (bad B.b) w) (fin : w.Finite)
    {p : Piece 2} (hp : p ∈ w) : p ∈ winP B 0 B.n := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have bp : p ∈ bad B.b := P.subset hw hp
  have t : 0 ≤ ptime s p ∧ ptime s p < B.n := by
    by_contra c
    exact infinite_of_straight B.good.few B.good.near hw hp (B.straight _ (by omega)) fin
  exact mem_winP.2 ⟨bp, t⟩

/-- The base of a normal block is one infinite wall of the block. -/
theorem base_wall (h : B.Normal) (F : Frame B c₁ c₂ K R) :
    IsWall (bad B.b) (bad (rest B.b)) ∧ (bad (rest B.b)).Infinite ∧
      (∀ m ≤ c₁ + s - 2, lface c₁ m ∈ bad (rest B.b)) ∧
        ∀ m, c₂ + B.n + s ≤ m → lface c₂ m ∈ bad (rest B.b) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have fw := B.good.few
  obtain ⟨lo1, lo2⟩ := F.low
  obtain ⟨hi1, hi2⟩ := F.high
  obtain ⟨K0, R0⟩ := F.pos
  have lb : ∀ m ≤ c₁ + s - 2, lface c₁ m ∈ bad B.b := fun m hm ↦ lface_bad F (by
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega)
  have rb : ∀ m, c₂ + B.n + s ≤ m → lface c₂ m ∈ bad B.b := fun m hm ↦ rface_bad F (by
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega)
  have far : -K ≤ c₁ + s - 2 := by
    have := F.west ![-K, c₁ - 1] (by simp) (by simp; omega) (by simp; omega)
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    omega
  obtain ⟨w, hw, m0⟩ := P.exists_wall (lb _ le_rfl)
  have all := wall_line hw lb le_rfl m0
  have inf : w.Infinite := by
    have i : Function.Injective fun k : ℕ ↦ lface c₁ (c₁ + s - 2 - k) := by
      intro a b e
      unfold lface at e
      injection e with e
      have := congrFun e 0
      simp only [Matrix.cons_val_zero] at this
      omega
    exact (Set.infinite_range_of_injective i).mono
      (Set.range_subset_iff.2 fun k ↦ all _ (by omega))
  have ne : lface c₁ (c₁ + s - 2) ∈ bad (rest B.b) := by
    exact P.subset ((P.wall_rest ha fw).2 ⟨hw, inf⟩) m0
  have W := (P.wall_rest ha fw).1 (isWall_rest h ne)
  have e : bad (rest B.b) = w := infinite_wall_unique h W.1 W.2 hw inf
  refine ⟨W.1, W.2, fun m hm ↦ e ▸ all m hm, fun m hm ↦ ?_⟩
  obtain ⟨w', hw', m1⟩ := P.exists_wall (rb _ le_rfl)
  have all' := wall_line_up hw' rb le_rfl m1
  have inf' : w'.Infinite := by
    have i : Function.Injective fun k : ℕ ↦ lface c₂ (c₂ + B.n + s + k) := by
      intro a b e
      unfold lface at e
      injection e with e
      have := congrFun e 0
      simp only [Matrix.cons_val_zero] at this
      omega
    exact (Set.infinite_range_of_injective i).mono
      (Set.range_subset_iff.2 fun k ↦ all' _ (by omega))
  rw [infinite_wall_unique h W.1 W.2 hw' inf']
  exact all' m hm

/-- Near its base, a normal block is its base. -/
theorem near_base (h : B.Normal) (F : Frame B c₁ c₂ K R) {x : Cell 2}
    (hx : x ∈ near (bad (rest B.b))) : B.b x = rest B.b x := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  obtain ⟨W, inf, -, -⟩ := base_wall h F
  exact P.eq_rest ha B.good.few W inf x hx

/-- A bad piece well before the start is a face of the left tail. -/
theorem left_piece (F : Frame B c₁ c₂ K R) {q : Piece 2} (hq : q ∈ bad B.b)
    (t : ptime s q ≤ -3) : ∃ m ≤ c₁ + s - 2, q = lface c₁ m := by
  cases q with
  | cell x =>
    rw [ptime_cell] at t
    exact absurd ⟨_, F.left x (by omega)⟩ hq
  | face x i =>
    obtain ⟨m, y, e⟩ : ∃ m y : ℤ, x = ![m, y] := ⟨_, _, pair_eta x⟩
    subst e
    fin_cases i
    · exfalso
      change ptime s (.face ![m, y] 0) ≤ -3 at t
      change B.b ![m, y] ≠ B.b (![m, y] + dir 0) at hq
      have p : ptime s (.face ![m, y] 0) = tm s ![m, y] := by
        change tm s ![m, y] - 0 = _
        omega
      have u := tm_add_dir_zero (s := s) ![m, y]
      refine hq ?_
      rw [F.left _ (by omega), F.left _ (by omega), pair_add_dir_zero]
      simp
    · change ptime s (.face ![m, y] 1) ≤ -3 at t
      change B.b ![m, y] ≠ B.b (![m, y] + dir 1) at hq
      have p : ptime s (.face ![m, y] 1) = tm s ![m, y] - 1 := rfl
      have u := tm_add_dir_one (s := s) ![m, y]
      rw [F.left _ (by omega), F.left _ (by omega), pair_add_dir_one] at hq
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hq
      have e : y = c₁ - 1 := by
        by_contra c
        exact hq (congrArg flat (if_congr (by omega) rfl rfl))
      simp only [p, tm, Matrix.cons_val_zero, Matrix.cons_val_one] at t
      refine ⟨m, by omega, ?_⟩
      unfold lface
      rw [e]
      rfl

/-- A bad piece well after the end is a face of the right tail. -/
theorem right_piece (F : Frame B c₁ c₂ K R) {q : Piece 2} (hq : q ∈ bad B.b)
    (t : (B.n : ℤ) + 2 ≤ ptime s q) : ∃ m, c₂ + B.n + s ≤ m ∧ q = lface c₂ m := by
  cases q with
  | cell x =>
    rw [ptime_cell] at t
    exact absurd ⟨_, F.right x (by omega)⟩ hq
  | face x i =>
    obtain ⟨m, y, e⟩ : ∃ m y : ℤ, x = ![m, y] := ⟨_, _, pair_eta x⟩
    subst e
    fin_cases i
    · exfalso
      change (B.n : ℤ) + 2 ≤ ptime s (.face ![m, y] 0) at t
      change B.b ![m, y] ≠ B.b (![m, y] + dir 0) at hq
      have p : ptime s (.face ![m, y] 0) = tm s ![m, y] := by
        change tm s ![m, y] - 0 = _
        omega
      have u := tm_add_dir_zero (s := s) ![m, y]
      refine hq ?_
      rw [F.right _ (by omega), F.right _ (by omega), pair_add_dir_zero]
      simp
    · change (B.n : ℤ) + 2 ≤ ptime s (.face ![m, y] 1) at t
      change B.b ![m, y] ≠ B.b (![m, y] + dir 1) at hq
      have p : ptime s (.face ![m, y] 1) = tm s ![m, y] - 1 := rfl
      have u := tm_add_dir_one (s := s) ![m, y]
      rw [F.right _ (by omega), F.right _ (by omega), pair_add_dir_one] at hq
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hq
      have e : y = c₂ - 1 := by
        by_contra c
        exact hq (congrArg flat (if_congr (by omega) rfl rfl))
      simp only [p, tm, Matrix.cons_val_zero, Matrix.cons_val_one] at t
      refine ⟨m, by omega, ?_⟩
      unfold lface
      rw [e]
      rfl

/-- The cell at the time `t` in the row `y`. -/
def tcell (s t y : ℤ) : Cell 2 := ![t + y + s, y]

theorem tm_tcell (t y : ℤ) : tm s (tcell s t y) = t := by
  simp only [tm, tcell, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

theorem eq_tcell (x : Cell 2) : x = tcell s (tm s x) (x 1) := by
  funext j
  fin_cases j
  · change x 0 = tm s x + x 1 + s
    unfold tm
    omega
  · rfl

end ColdIsing.Stepped
