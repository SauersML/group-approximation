/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Normal
public import ColdIsingBox.Stepped.CoreInf

/-!
# A normal block has exactly one infinite wall

The two tails of a normal block are half lines which go to infinity in opposite directions.  An
infinite wall contains one of them.  It contains the other one too: else the height, changed only
across the faces of the wall, would be constant around a large rectangle which crosses the wall
once.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ} {B : Block r N₀ s}

theorem pair_add_dir_zero (m n : ℤ) : (![m, n] : Cell 2) + dir 0 = ![m + 1, n] := by
  funext j
  fin_cases j <;> simp [dir]

theorem pair_add_dir_one (m n : ℤ) : (![m, n] : Cell 2) + dir 1 = ![m, n + 1] := by
  funext j
  fin_cases j <;> simp [dir]

theorem pair_eta (x : Cell 2) : x = ![x 0, x 1] := by
  funext j
  fin_cases j <;> rfl

/-- A function on the integers which does not change between `a` and `b`. -/
theorem int_const {f : ℤ → ℤ} {a b : ℤ} (le : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → f (k + 1) = f k) : f b = f a := by
  have key : ∀ k : ℕ, a + k ≤ b → f (a + k) = f a := by
    intro k
    induction k with
    | zero => exact fun _ ↦ by rw [Nat.cast_zero, add_zero]
    | succ k ih =>
      intro u
      push_cast at u ⊢
      rw [← add_assoc, h _ (by omega) (by omega), ih (by omega)]
  have e : a + ((b - a).toNat : ℤ) = b := by omega
  have := key (b - a).toNat e.le
  rwa [e] at this

/-- Where the two tails are. -/
structure Frame (B : Block r N₀ s) (c₁ c₂ K R : ℤ) : Prop where
  left : ∀ x : Cell 2, tm s x ≤ 0 → B.b x = flat (if c₁ ≤ x 1 then 0 else 1)
  right : ∀ x : Cell 2, (B.n : ℤ) ≤ tm s x → B.b x = flat (if c₂ ≤ x 1 then 0 else 1)
  top : ∀ x : Cell 2, R ≤ x 1 → B.b x = flat 0
  bottom : ∀ x : Cell 2, x 1 ≤ -R → B.b x = flat 1
  west : ∀ x : Cell 2, x 0 ≤ -K → -R - 1 ≤ x 1 → x 1 ≤ R + 1 → tm s x ≤ -2
  east : ∀ x : Cell 2, K ≤ x 0 → -R - 1 ≤ x 1 → x 1 ≤ R + 1 → (B.n : ℤ) + 2 ≤ tm s x
  low : -R + 1 < c₁ ∧ -R + 1 < c₂
  high : c₁ + 1 < R ∧ c₂ + 1 < R
  pos : 0 ≤ K ∧ 0 ≤ R

theorem exists_frame (h : B.Normal) : ∃ c₁ c₂ K R, Frame B c₁ c₂ K R := by
  have pu : (B.u + 0 + s) % 2 = 0 := by
    have a := B.at_start.1
    exact a
  have pv : (B.v + B.n + s) % 2 = 0 := by
    have a := B.at_end.1
    exact a
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℤ, 2 * c = B.u - s := ⟨(B.u - s) / 2, by omega⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℤ, 2 * c = B.v - B.n - s := ⟨(B.v - B.n - s) / 2, by omega⟩
  have left : ∀ x : Cell 2, tm s x ≤ 0 → B.b x = flat (if c₁ ≤ x 1 then 0 else 1) := by
    intro x c
    rw [h.left x c]
    change flat (if lineP 0 B.u (tm s x) < sm x then 0 else 1) = _
    congr 1
    refine if_congr ?_ rfl rfl
    unfold lineP tm sm
    omega
  have right : ∀ x : Cell 2, (B.n : ℤ) ≤ tm s x → B.b x = flat (if c₂ ≤ x 1 then 0 else 1) := by
    intro x c
    rw [h.right x c]
    change flat (if lineP B.n B.v (tm s x) < sm x then 0 else 1) = _
    congr 1
    refine if_congr ?_ rfl rfl
    unfold lineP tm sm
    omega
  -- the exceptional cells and the heights of the path between the ends
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ x ∈ B.good.near.finite.toFinset, |x 1| ≤ M := by
    obtain ⟨M, hM⟩ := (B.good.near.finite.toFinset.image fun x : Cell 2 ↦ |x 1|).bddAbove
    exact ⟨M, fun x hx ↦ hM (mem_coe.2 (mem_image_of_mem (fun y : Cell 2 ↦ |y 1|) hx))⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, ∀ t ∈ Icc (0 : ℤ) B.n, |B.σ t| ≤ S := by
    obtain ⟨S, hS⟩ := ((Icc (0 : ℤ) B.n).image fun t ↦ |B.σ t|).bddAbove
    exact ⟨S, fun t ht ↦ hS (mem_coe.2 (mem_image_of_mem (fun y ↦ |B.σ y|) ht))⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = |M| + |S| + |c₁| + |c₂| + |s| + B.n + 5 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = R + |s| + B.n + 5 := ⟨_, rfl⟩
  have a1 := abs_cases M
  have a2 := abs_cases S
  have a3 := abs_cases c₁
  have a4 := abs_cases c₂
  have a5 := abs_cases s
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have middle : ∀ x : Cell 2, 0 < tm s x → tm s x < B.n → R ≤ |x 1| →
      B.b x = flat (if B.σ (tm s x) < sm x then 0 else 1) := by
    intro x t0 tn big
    by_contra ne
    have m : x ∈ B.good.near.finite.toFinset := B.good.near.finite.mem_toFinset.2 ne
    have := hM x m
    omega
  have path : ∀ x : Cell 2, 0 < tm s x → tm s x < B.n → |B.σ (tm s x)| ≤ S := fun x t0 tn ↦
    hS _ (mem_Icc.2 ⟨t0.le, tn.le⟩)
  refine ⟨c₁, c₂, K, R, ⟨left, right, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx l u ↦ ?_,
    fun x hx l u ↦ ?_, by omega, by omega, by omega⟩⟩
  · rcases le_or_gt (tm s x) 0 with t | t
    · rw [left x t, if_pos (by omega)]
    rcases le_or_gt (B.n : ℤ) (tm s x) with t' | t'
    · rw [right x t', if_pos (by omega)]
    have b := abs_le.1 (path x t t')
    rw [middle x t t' (hx.trans (le_abs_self _))]
    unfold tm at t
    rw [if_pos (show B.σ (tm s x) < sm x by unfold sm; omega)]
  · rcases le_or_gt (tm s x) 0 with t | t
    · rw [left x t, if_neg (by omega)]
    rcases le_or_gt (B.n : ℤ) (tm s x) with t' | t'
    · rw [right x t', if_neg (by omega)]
    have b := abs_le.1 (path x t t')
    rw [middle x t t' (le_trans (by omega) (neg_le_abs _))]
    unfold tm at t'
    rw [if_neg (show ¬B.σ (tm s x) < sm x by unfold sm; omega)]
  · unfold tm
    omega
  · unfold tm
    omega

/-- The face of the left tail. -/
def lface (c₁ m : ℤ) : Piece 2 := .face ![m, c₁ - 1] 1

variable {c₁ c₂ K R : ℤ}

/-- A tail face is bad. -/
theorem lface_bad (F : Frame B c₁ c₂ K R) {m : ℤ} (hm : tm s ![m, c₁ - 1] ≤ -1) :
    lface c₁ m ∈ bad B.b := by
  change B.b ![m, c₁ - 1] ≠ B.b (![m, c₁ - 1] + dir 1)
  have t : tm s (![m, c₁ - 1] + dir 1) ≤ 0 := by
    rw [tm_add_dir_one]
    omega
  rw [F.left _ (by omega), F.left _ t, pair_add_dir_one, sub_add_cancel]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have a : ¬c₁ ≤ c₁ - 1 := by omega
  intro e
  have := congrFun e 0
  simp [a, flat] at this

theorem rface_bad (F : Frame B c₁ c₂ K R) {m : ℤ} (hm : (B.n : ℤ) + 1 ≤ tm s ![m, c₂ - 1]) :
    lface c₂ m ∈ bad B.b := by
  change B.b ![m, c₂ - 1] ≠ B.b (![m, c₂ - 1] + dir 1)
  have t : (B.n : ℤ) ≤ tm s (![m, c₂ - 1] + dir 1) := by
    rw [tm_add_dir_one]
    omega
  rw [F.right _ (by omega), F.right _ t, pair_add_dir_one, sub_add_cancel]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have a : ¬c₂ ≤ c₂ - 1 := by omega
  intro e
  have := congrFun e 0
  simp [a, flat] at this

/-- Two consecutive tail faces are linked. -/
theorem linked_lface {S : Set (Piece 2)} {c m : ℤ} (h : lface c m ∈ S) (h' : lface c (m + 1) ∈ S) :
    Walls.Linked S (lface c m) (lface c (m + 1)) ∧
      Walls.Linked S (lface c (m + 1)) (lface c m) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have v : (![m + 1, c] : Cell 2) ∈ (lface c m).verts ∧
      (![m + 1, c] : Cell 2) ∈ (lface c (m + 1)).verts := by
    constructor
    · refine ⟨by simp, fun j ↦ ?_⟩
      fin_cases j <;> simp
    · refine ⟨by simp, fun j ↦ ?_⟩
      fin_cases j <;> simp
  exact ⟨⟨h, h', _, v.1, v.2⟩, ⟨h', h, _, v.2, v.1⟩⟩

/-- A wall which has one face of a half line of bad faces has all of it. -/
theorem wall_line {S w : Set (Piece 2)} (hw : IsWall S w) {c M : ℤ}
    (down : ∀ m ≤ M, lface c m ∈ S) {m₀ : ℤ} (le : m₀ ≤ M) (h : lface c m₀ ∈ w) :
    ∀ m ≤ M, lface c m ∈ w := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have step : ∀ m, m + 1 ≤ M → (lface c m ∈ w ↔ lface c (m + 1) ∈ w) := by
    intro m hm
    obtain ⟨l, -⟩ := linked_lface (down m (by omega)) (down (m + 1) hm)
    obtain ⟨-, -, v, v1, v2⟩ := l
    exact ⟨fun a ↦ P.mem_wall hw (down _ hm) v2 ⟨_, a, v1⟩,
      fun a ↦ P.mem_wall hw (down _ (by omega)) v1 ⟨_, a, v2⟩⟩
  have all : ∀ m ≤ M, (lface c m ∈ w ↔ lface c M ∈ w) := by
    intro m hm
    have key : ∀ j : ℕ, (lface c (M - j) ∈ w ↔ lface c M ∈ w) := by
      intro j
      induction j with
      | zero => rw [Nat.cast_zero, sub_zero]
      | succ j ih =>
        have a := step (M - (j + 1 : ℕ)) (by omega)
        rw [show M - ((j + 1 : ℕ) : ℤ) + 1 = M - (j : ℤ) by push_cast; ring] at a
        exact a.trans ih
    have e : M - ((M - m).toNat : ℤ) = m := by omega
    have := key (M - m).toNat
    rwa [e] at this
  exact fun m hm ↦ (all m hm).2 ((all m₀ le).1 h)

/-- The same for the right tail. -/
theorem wall_line_up {S w : Set (Piece 2)} (hw : IsWall S w) {c M : ℤ}
    (up : ∀ m, M ≤ m → lface c m ∈ S) {m₀ : ℤ} (le : M ≤ m₀) (h : lface c m₀ ∈ w) :
    ∀ m, M ≤ m → lface c m ∈ w := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have step : ∀ m, M ≤ m → (lface c m ∈ w ↔ lface c (m + 1) ∈ w) := by
    intro m hm
    obtain ⟨l, -⟩ := linked_lface (up m hm) (up (m + 1) (by omega))
    obtain ⟨-, -, v, v1, v2⟩ := l
    exact ⟨fun a ↦ P.mem_wall hw (up _ (by omega)) v2 ⟨_, a, v1⟩,
      fun a ↦ P.mem_wall hw (up _ hm) v1 ⟨_, a, v2⟩⟩
  have all : ∀ m, M ≤ m → (lface c m ∈ w ↔ lface c M ∈ w) := by
    intro m hm
    have key : ∀ j : ℕ, (lface c (M + j) ∈ w ↔ lface c M ∈ w) := by
      intro j
      induction j with
      | zero => rw [Nat.cast_zero, add_zero]
      | succ j ih =>
        have a := step (M + (j : ℤ)) (by omega)
        rw [show M + ((j + 1 : ℕ) : ℤ) = M + (j : ℤ) + 1 by push_cast; ring]
        exact a.symm.trans ih
    have e : M + ((m - M).toNat : ℤ) = m := by omega
    have := key (m - M).toNat
    rwa [e] at this
  exact fun m hm ↦ (all m hm).2 ((all m₀ le).1 h)

/-- **An infinite wall of a normal block contains a far face of the left tail.** -/
theorem lface_mem_infinite (F : Frame B c₁ c₂ K R) {w : Set (Piece 2)}
    (hw : IsWall (bad B.b) w) (inf : w.Infinite) : lface c₁ (-K) ∈ w := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨lo1, lo2⟩ := F.low
  obtain ⟨hi1, hi2⟩ := F.high
  obtain ⟨K0, R0⟩ := F.pos
  have tW : ∀ m y : ℤ, m ≤ -K → -R - 1 ≤ y → y ≤ R + 1 → tm s ![m, y] ≤ -2 :=
    fun m y a b c ↦ F.west ![m, y] (by simpa using a) (by simpa using b) (by simpa using c)
  have tE : ∀ m y : ℤ, K ≤ m → -R - 1 ≤ y → y ≤ R + 1 → (B.n : ℤ) + 2 ≤ tm s ![m, y] :=
    fun m y a b c ↦ F.east ![m, y] (by simpa using a) (by simpa using b) (by simpa using c)
  have lb : ∀ m ≤ -K, lface c₁ m ∈ bad B.b := fun m hm ↦
    lface_bad F (by have := tW m (c₁ - 1) hm (by omega) (by omega); omega)
  have rb : ∀ m, K ≤ m → lface c₂ m ∈ bad B.b := fun m hm ↦
    rface_bad F (by have := tE m (c₂ - 1) hm (by omega) (by omega); omega)
  -- the wall has a far face of one of the tails
  have far : (∃ m ≤ -K, lface c₁ m ∈ w) ∨ ∃ m, K ≤ m ∧ lface c₂ m ∈ w := by
    obtain ⟨box, hbox⟩ : ∃ box : Finset (Piece 2), box =
        (Fintype.piFinset fun _ : Fin 2 ↦ Icc (-(K + R + 2)) (K + R + 2)).image Piece.cell ∪
        ((Fintype.piFinset fun _ : Fin 2 ↦ Icc (-(K + R + 2)) (K + R + 2)) ×ˢ
          (univ : Finset (Fin 2))).image (fun q ↦ Piece.face q.1 q.2) := ⟨_, rfl⟩
    obtain ⟨p, pw, pb⟩ := inf.exists_notMem_finset box
    have bp : p ∈ bad B.b := P.subset hw pw
    have inbox : ∀ x : Cell 2, -K < x 0 → x 0 < K → -R - 1 ≤ x 1 → x 1 ≤ R + 1 →
        x ∈ Fintype.piFinset fun _ : Fin 2 ↦ Icc (-(K + R + 2)) (K + R + 2) := by
      intro x a b c d
      rw [Fintype.mem_piFinset]
      intro j
      rw [mem_Icc]
      fin_cases j
      · change -(K + R + 2) ≤ x 0 ∧ x 0 ≤ K + R + 2
        omega
      · change -(K + R + 2) ≤ x 1 ∧ x 1 ≤ K + R + 2
        omega
    cases p with
    | cell x =>
      exfalso
      have irr : ¬Regular (B.b x) := bp
      have rows : -R < x 1 ∧ x 1 < R := by
        constructor <;> by_contra c
        · exact irr ⟨1, F.bottom x (by omega)⟩
        · exact irr ⟨0, F.top x (by omega)⟩
      have cols : -K < x 0 ∧ x 0 < K := by
        constructor <;> by_contra c
        · exact irr ⟨_, F.left x (by
            have := F.west x (by omega) (by omega) (by omega)
            omega)⟩
        · exact irr ⟨_, F.right x (by
            have := F.east x (by omega) (by omega) (by omega)
            omega)⟩
      exact pb (hbox ▸ mem_union_left _ (mem_image_of_mem _
        (inbox x cols.1 cols.2 (by omega) (by omega))))
    | face x i =>
      have ne : B.b x ≠ B.b (x + dir i) := bp
      have y1 : (x + dir i) 1 = x 1 ∨ (x + dir i) 1 = x 1 + 1 := by
        fin_cases i <;> simp [dir]
      have y0 : (x + dir i) 0 = x 0 ∨ (x + dir i) 0 = x 0 + 1 := by
        fin_cases i <;> simp [dir]
      have rows : -R ≤ x 1 ∧ x 1 < R := by
        constructor <;> by_contra c
        · exact ne ((F.bottom x (by omega)).trans (F.bottom _ (by omega)).symm)
        · exact ne ((F.top x (by omega)).trans (F.top _ (by omega)).symm)
      by_cases cols : -K < x 0 ∧ x 0 < K
      · exact (pb (hbox ▸ mem_union_right _ (mem_image.2 ⟨(x, i), mem_product.2
          ⟨inbox x cols.1 cols.2 (by omega) (by omega), mem_univ _⟩, rfl⟩))).elim
      obtain ⟨m, y, e⟩ : ∃ m y : ℤ, x = ![m, y] := ⟨_, _, pair_eta x⟩
      subst e
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at rows cols
      have side : m ≤ -K ∨ K ≤ m := by omega
      fin_cases i
      · exfalso
        change B.b ![m, y] ≠ B.b (![m, y] + dir 0) at ne
        rw [pair_add_dir_zero] at ne
        rcases side with c | c
        · have a := tW m y c (by omega) (by omega)
          have b : tm s ![m + 1, y] ≤ 0 := by
            have := tm_add_dir_zero (s := s) ![m, y]
            rw [pair_add_dir_zero] at this
            omega
          refine ne ?_
          rw [F.left _ (by omega), F.left _ b]
          simp
        · have a := tE m y c (by omega) (by omega)
          have b : (B.n : ℤ) ≤ tm s ![m + 1, y] := by
            have := tm_add_dir_zero (s := s) ![m, y]
            rw [pair_add_dir_zero] at this
            omega
          refine ne ?_
          rw [F.right _ (by omega), F.right _ b]
          simp
      · change B.b ![m, y] ≠ B.b (![m, y] + dir 1) at ne
        rw [pair_add_dir_one] at ne
        have step : tm s ![m, y + 1] = tm s ![m, y] - 1 := by
          have := tm_add_dir_one (s := s) ![m, y]
          rwa [pair_add_dir_one] at this
        rcases side with c | c
        · have a := tW m y c (by omega) (by omega)
          rw [F.left _ (by omega), F.left _ (show tm s ![m, y + 1] ≤ 0 by omega)] at ne
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at ne
          have e : y = c₁ - 1 := by
            by_contra q
            refine ne (congrArg flat (if_congr ?_ rfl rfl))
            omega
          refine Or.inl ⟨m, c, ?_⟩
          rw [e] at pw
          exact pw
        · have a := tE m y c (by omega) (by omega)
          rw [F.right _ (by omega), F.right _ (show (B.n : ℤ) ≤ tm s ![m, y + 1] by omega)] at ne
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at ne
          have e : y = c₂ - 1 := by
            by_contra q
            refine ne (congrArg flat (if_congr ?_ rfl rfl))
            omega
          refine Or.inr ⟨m, c, ?_⟩
          rw [e] at pw
          exact pw
  -- a potential of the height across the wall
  obtain ⟨f, hf⟩ : ∃ f : Cell 2 → ℤ, ∀ x, f x = B.b x 0 := ⟨_, fun _ ↦ rfl⟩
  have df : ∀ x i, Piece.face x i ∉ bad B.b → diff f x i = 0 := by
    intro x i hx
    have e : B.b x = B.b (x + dir i) := by
      by_contra ne
      exact hx ne
    unfold diff
    rw [hf, hf, e, sub_self]
  obtain ⟨g, hg⟩ := exists_potential _ (P.closed_cut hw (P.closed_diff f) df)
  have gin : ∀ x i, Piece.face x i ∈ w → g (x + dir i) - g x = f (x + dir i) - f x := by
    intro x i hx
    have e : diff g x i = cut w (diff f) x i := by rw [hg]
    unfold cut at e
    rw [if_pos hx] at e
    exact e
  have gout : ∀ x i, Piece.face x i ∉ w → g (x + dir i) = g x := by
    intro x i hx
    have e : diff g x i = cut w (diff f) x i := by rw [hg]
    unfold cut at e
    rw [if_neg hx] at e
    exact sub_eq_zero.1 e
  have good : ∀ x i, B.b x = B.b (x + dir i) → g (x + dir i) = g x := fun x i e ↦
    gout x i fun q ↦ P.subset hw q e
  have col : ∀ m a b : ℤ, a ≤ b → (∀ y, a ≤ y → y < b → g ![m, y + 1] = g ![m, y]) →
      g ![m, b] = g ![m, a] := fun m a b le h ↦ int_const (f := fun y ↦ g ![m, y]) le h
  have row : ∀ y : ℤ, (∀ x : ℤ, B.b ![x, y] = B.b ![x + 1, y]) → g ![K, y] = g ![-K, y] := by
    intro y h
    refine int_const (f := fun x ↦ g ![x, y]) (by omega) fun k _ _ ↦ ?_
    have := good ![k, y] 0 (by rw [pair_add_dir_zero]; exact h k)
    rwa [pair_add_dir_zero] at this
  have up : ∀ m y : ℤ, B.b ![m, y] = B.b ![m, y + 1] → g ![m, y + 1] = g ![m, y] := by
    intro m y h
    have := good ![m, y] 1 (by rw [pair_add_dir_one]; exact h)
    rwa [pair_add_dir_one] at this
  have bottom : g ![K, -R] = g ![-K, -R] :=
    row (-R) fun x ↦ (F.bottom _ (by simp)).trans (F.bottom _ (by simp)).symm
  have top : g ![K, R] = g ![-K, R] :=
    row R fun x ↦ (F.top _ (by simp)).trans (F.top _ (by simp)).symm
  -- the two vertical sides
  have vertical : ∀ (m c : ℤ), -R + 1 < c → c + 1 < R →
      (∀ y, -R ≤ y → y ≤ R → B.b ![m, y] = flat (if c ≤ y then 0 else 1)) →
      lface c m ∉ w → g ![m, R] = g ![m, -R] := by
    intro m c l u shape notin
    refine col m (-R) R (by omega) fun y a b ↦ ?_
    by_cases e : y = c - 1
    · have := gout ![m, y] 1 (by rw [e]; exact notin)
      rwa [pair_add_dir_one] at this
    · refine up m y ?_
      rw [shape y a (by omega), shape (y + 1) (by omega) (by omega)]
      exact congrArg flat (if_congr (by omega) rfl rfl)
  have crossing : ∀ (m c : ℤ), -R + 1 < c → c + 1 < R →
      (∀ y, -R ≤ y → y ≤ R → B.b ![m, y] = flat (if c ≤ y then 0 else 1)) →
      lface c m ∈ w → g ![m, R] = g ![m, -R] - 1 := by
    intro m c l u shape isin
    have low : g ![m, c - 1] = g ![m, -R] := by
      refine col m (-R) (c - 1) (by omega) fun y a b ↦ up m y ?_
      rw [shape y a (by omega), shape (y + 1) (by omega) (by omega)]
      exact congrArg flat (if_congr (by omega) rfl rfl)
    have high : g ![m, R] = g ![m, c] := by
      refine col m c R (by omega) fun y a b ↦ up m y ?_
      rw [shape y (by omega) (by omega), shape (y + 1) (by omega) (by omega)]
      exact congrArg flat (if_congr (by omega) rfl rfl)
    have jump := gin ![m, c - 1] 1 isin
    have a : ¬c ≤ c - 1 := by omega
    rw [pair_add_dir_one, sub_add_cancel, hf, hf, shape c (by omega) (by omega),
      shape (c - 1) (by omega) (by omega)] at jump
    simp only [a, le_refl, if_true, if_false] at jump
    have f0 : flat 0 0 = 0 := by simp [flat]
    have f1 : flat 1 0 = 1 := by simp [flat]
    rw [f0, f1] at jump
    omega
  have shapeW : ∀ y, -R ≤ y → y ≤ R → B.b ![-K, y] = flat (if c₁ ≤ y then 0 else 1) := by
    intro y a b
    have := tW (-K) y le_rfl (by omega) (by omega)
    rw [F.left _ (by omega)]
    simp
  have shapeE : ∀ y, -R ≤ y → y ≤ R → B.b ![K, y] = flat (if c₂ ≤ y then 0 else 1) := by
    intro y a b
    have := tE K y le_rfl (by omega) (by omega)
    rw [F.right _ (by omega)]
    simp
  -- the wall crosses both sides or none
  rcases far with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
  · exact wall_line hw lb hm h (-K) le_rfl
  have hr : lface c₂ K ∈ w := wall_line_up hw rb hm h K le_rfl
  by_contra hl
  have a := vertical (-K) c₁ lo1 hi1 shapeW hl
  have b := crossing K c₂ lo2 hi2 shapeE hr
  omega

/-- **A normal block has exactly one infinite wall.** -/
theorem infinite_wall_unique (h : B.Normal) {w w' : Set (Piece 2)} (hw : IsWall (bad B.b) w)
    (inf : w.Infinite) (hw' : IsWall (bad B.b) w') (inf' : w'.Infinite) : w = w' := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨c₁, c₂, K, R, F⟩ := exists_frame h
  have a := lface_mem_infinite F hw inf
  have b := lface_mem_infinite F hw' inf'
  by_contra ne
  have v : (![-K + 1, c₁] : Cell 2) ∈ (lface c₁ (-K)).verts := by
    refine ⟨by simp, fun j ↦ ?_⟩
    fin_cases j <;> simp
  exact Set.disjoint_left.1 (P.disjoint hw hw' ne) ⟨_, a, v⟩ ⟨_, b, v⟩

/-- The base of a normal block is one wall. -/
theorem isWall_rest (h : B.Normal) {p : Piece 2} (hp : p ∈ bad (rest B.b)) :
    IsWall (bad (rest B.b)) (bad (rest B.b)) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have fw := B.good.few
  obtain ⟨w, hw, pw⟩ := P.exists_wall hp
  have e : w = bad (rest B.b) := by
    refine Set.Subset.antisymm (P.subset hw) fun q hq ↦ ?_
    obtain ⟨v, hv, qv⟩ := P.exists_wall hq
    have a := (P.wall_rest ha fw).1 hw
    have b := (P.wall_rest ha fw).1 hv
    rw [infinite_wall_unique h a.1 a.2 b.1 b.2]
    exact qv
  exact e ▸ hw

end ColdIsing.Stepped
