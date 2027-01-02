/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Confine
public import ColdIsingBox.Stepped.Extract
public import ColdIsingBox.Stepped.Drift

/-!
# Normal blocks

A block is *normal* if its two tails are straight lines.  Every block has a normal block with the
same ends and the same field between them.  The bad pieces of a normal block between its ends are
in a box which depends only on the excess and the duration.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ}

/-- The two tails of the block are straight lines. -/
structure Block.Normal (B : Block r N₀ s) : Prop where
  left : ∀ x : Cell 2, tm s x ≤ 0 → B.b x = line s 0 B.u x
  right : ∀ x : Cell 2, (B.n : ℤ) ≤ tm s x → B.b x = line s B.n B.v x

/-- **Every block has a normal block with the same field between its ends.** -/
theorem exists_normal (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
    (B : Block r N₀ s) : ∃ B' : Block r N₀ s, B'.Normal ∧ B'.n = B.n ∧ B'.u = B.u ∧ B'.v = B.v ∧
      ∀ x, 0 ≤ tm s x → tm s x ≤ B.n → B'.b x = B.b x := by
  have f0 : Front r N₀ s 0 B.u B.σ B.b := ⟨B.good, B.clear_start, B.at_start⟩
  have fn : Front r N₀ s B.n B.v B.σ B.b := ⟨B.good, B.clear_end, B.at_end⟩
  have le : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  obtain ⟨τ, f⟩ := front_cutR_later f0 fn le room load big
  obtain ⟨τ', g⟩ := front_cutL f room load big
  have lineL := front_line (r := r) (s := s) f0.at_time.1 load
  have lineR := front_line (r := r) (s := s) fn.at_time.1 load
  have mid : ∀ x : Cell 2, 0 ≤ tm s x → tm s x ≤ B.n →
      cutL s B.n B.v (cutR s 0 B.u B.b) x = B.b x := by
    intro x l u
    unfold cutL glue
    split_ifs with c
    · exact cutR_eq_right l
    · have e : tm s x = B.n := by omega
      exact (lineR.at_time.2 x e).trans (fn.at_time.2 x e).symm
  have left : ∀ x : Cell 2, tm s x ≤ 0 →
      cutL s B.n B.v (cutR s 0 B.u B.b) x = line s 0 B.u x := by
    intro x c
    rcases lt_or_eq_of_le c with c | c
    · unfold cutL cutR glue
      rw [if_pos (show tm s x < B.n by omega), if_pos c]
    · rw [mid x (by omega) (by omega)]
      exact (f0.at_time.2 x c).trans (lineL.at_time.2 x c).symm
  have right : ∀ x : Cell 2, (B.n : ℤ) ≤ tm s x →
      cutL s B.n B.v (cutR s 0 B.u B.b) x = line s B.n B.v x := by
    intro x c
    unfold cutL glue
    rw [if_neg (not_lt.2 c)]
  have straight : ∀ t : ℤ, t < 0 ∨ (B.n : ℤ) ≤ t →
      texc s (cutL s B.n B.v (cutR s 0 B.u B.b)) t = 0 := by
    intro t ht
    rw [texc_cutL f room load]
    split_ifs with c
    · rw [texc_cutR f0 room load, if_pos (show t < 0 by omega)]
    · rfl
  have at0 : AtTime s (cutL s B.n B.v (cutR s 0 B.u B.b)) 0 B.u :=
    ⟨B.at_start.1, fun x hx ↦ (left x hx.le).trans (lineL.at_time.2 x hx)⟩
  have atn : AtTime s (cutL s B.n B.v (cutR s 0 B.u B.b)) B.n B.v := g.at_time
  have cl0 : Clear r N₀ s (cutL s B.n B.v (cutR s 0 B.u B.b)) ∅ 0 :=
    (clear_cutL f room load le).2 ((junction_cutR f0 room load).clear_junction)
  exact ⟨⟨B.n, B.u, B.v, τ', _, g.toGood, straight, cl0, g.clear, at0, atn⟩, ⟨left, right⟩, rfl,
    rfl, rfl, mid⟩

/-! ## The tails -/

/-- Outside its ends a normal block is flat of height `0` or `1`. -/
theorem flat_tail {B : Block r N₀ s} (h : B.Normal) (x : Cell 2)
    (out : tm s x ≤ 0 ∨ (B.n : ℤ) ≤ tm s x) :
    (tm s x ≤ 0 ∧ B.b x = flat (if B.u + tm s x < sm x then 0 else 1)) ∨
      ((B.n : ℤ) ≤ tm s x ∧ B.b x = flat (if B.v + (tm s x - B.n) < sm x then 0 else 1)) := by
  rcases out with c | c
  · refine Or.inl ⟨c, (h.left x c).trans ?_⟩
    change flat (if lineP 0 B.u (tm s x) < sm x then 0 else 1) = _
    unfold lineP
    rw [sub_zero]
  · exact Or.inr ⟨c, h.right x c⟩

/-- A bad piece outside the ends is near the line. -/
theorem sm_tail {B : Block r N₀ s} (h : B.Normal) {q : Piece 2} (hq : q ∈ bad B.b)
    (out : ptime s q < 0 ∨ (B.n : ℤ) ≤ ptime s q) :
    (ptime s q < 0 ∧ |sm (Walls.base q) - (B.u + ptime s q)| ≤ 3) ∨
      ((B.n : ℤ) ≤ ptime s q ∧ |sm (Walls.base q) - (B.v + (ptime s q - B.n))| ≤ 3) := by
  cases q with
  | cell x =>
    exfalso
    rw [ptime_cell] at out
    rcases flat_tail h x (by omega) with ⟨-, e⟩ | ⟨-, e⟩ <;> exact hq ⟨_, e⟩
  | face x i =>
    have ne : B.b x ≠ B.b (x + dir i) := hq
    have base : Walls.base (Piece.face x i) = x := rfl
    have tx := tm_cellsOf (s := s) (p := Piece.face x i) (x := x) (by simp [cellsOf])
    have ty := tm_cellsOf (s := s) (p := Piece.face x i) (x := x + dir i) (by simp [cellsOf])
    have sd : sm (x + dir i) = sm x + 1 := by
      unfold sm dir
      fin_cases i <;> simp <;> ring
    have td : tm s (x + dir i) = tm s x + 1 ∨ tm s (x + dir i) = tm s x - 1 := by
      fin_cases i
      · exact Or.inl (tm_add_dir_zero x)
      · exact Or.inr (tm_add_dir_one x)
    rw [base]
    have pt : (ptime s (.face x i) = tm s x ∧ tm s (x + dir i) = tm s x + 1) ∨
        (ptime s (.face x i) = tm s x - 1 ∧ tm s (x + dir i) = tm s x - 1) := by
      fin_cases i
      · refine Or.inl ⟨?_, tm_add_dir_zero x⟩
        change tm s x - 0 = tm s x
        omega
      · exact Or.inr ⟨rfl, tm_add_dir_one x⟩
    have fin : ∀ u v : ℤ, flat (if u + tm s x < sm x then 0 else 1) ≠
        flat (if v + tm s (x + dir i) < sm (x + dir i) then 0 else 1) →
          (u + tm s x < sm x ∧ ¬v + tm s (x + dir i) < sm (x + dir i)) ∨
            (¬u + tm s x < sm x ∧ v + tm s (x + dir i) < sm (x + dir i)) := by
      intro u v q
      by_cases h1 : u + tm s x < sm x <;> by_cases h2 : v + tm s (x + dir i) < sm (x + dir i)
      · exact absurd (by rw [if_pos h1, if_pos h2]) q
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (by rw [if_neg h1, if_neg h2]) q
    rcases out with c | c
    · refine Or.inl ⟨c, ?_⟩
      have left : ∀ z : Cell 2, tm s z ≤ 0 →
          B.b z = flat (if B.u + tm s z < sm z then 0 else 1) := by
        intro z hz
        rw [h.left z hz]
        change flat (if lineP 0 B.u (tm s z) < sm z then 0 else 1) = _
        unfold lineP
        rw [sub_zero]
      rw [left x (by omega), left (x + dir i) (by omega)] at ne
      have := fin _ _ ne
      rw [abs_le]
      omega
    · refine Or.inr ⟨c, ?_⟩
      have right : ∀ z : Cell 2, (B.n : ℤ) ≤ tm s z →
          B.b z = flat (if B.v - B.n + tm s z < sm z then 0 else 1) := by
        intro z hz
        rw [h.right z hz]
        change flat (if lineP B.n B.v (tm s z) < sm z then 0 else 1) = _
        unfold lineP
        refine congrArg flat (if_congr ?_ rfl rfl)
        omega
      rw [right x (by omega), right (x + dir i) (by omega)] at ne
      have := fin _ _ ne
      rw [abs_le]
      omega

/-- **The normal block between two clear times.** -/
theorem exists_block_normal {j k y z : ℤ} {σ σ' : ℤ → ℤ} {a : Cell 2 → Col}
    (hj : Front r N₀ s j y σ a) (hk : Front r N₀ s k z σ' a) (le : j ≤ k) (room : 7 ≤ r)
    (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r) :
    ∃ B : Block r N₀ s, B.Normal ∧ (B.n : ℤ) = k - j ∧
      attach j y (cutL s j y a) B = cutL s k z a ∧
      (∀ t : ℤ, 0 ≤ t → t < B.n → texc s B.b t = texc s a (t + j)) ∧ B.v - B.u = z - y := by
  obtain ⟨B, Bn, Bat, Bx, Bv⟩ := exists_block hj hk le room load big
  obtain ⟨B', normal, n, u, v, same⟩ := exists_normal room load big B
  obtain ⟨τ, f⟩ := front_cutL hj room load big
  obtain ⟨e1, e2⟩ := place_spec f.at_time.1 B.at_start.1
  have glued : attach j y (cutL s j y a) B' = attach j y (cutL s j y a) B := by
    funext x
    unfold attach glue
    rw [u]
    split_ifs with c
    · rfl
    rw [tr_apply, tr_apply]
    have tx : tm s (x - place j y B.u) = tm s x - j := by
      unfold tm
      simp only [Pi.sub_apply]
      omega
    have sx : sm (x - place j y B.u) = sm x - (y - B.u) := by
      unfold sm
      simp only [Pi.sub_apply]
      omega
    rcases le_or_gt (tm s (x - place j y B.u)) B.n with low | high
    · exact same _ (by omega) low
    · rw [normal.right _ (by omega)]
      have here := congrFun Bat x
      unfold attach glue at here
      rw [if_neg c, tr_apply] at here
      have far : cutL s k z a x = line s k z x := by
        unfold cutL glue
        rw [if_neg (by omega)]
      rw [here, far, v, n]
      unfold line diag
      refine congrArg flat ?_
      unfold diagH lineP
      refine if_congr ?_ rfl rfl
      rw [tx, sx]
      omega
  refine ⟨B', normal, by rw [n]; exact Bn, glued.trans Bat, fun t t0 tn ↦ ?_, by omega⟩
  have one := texc_attach room load f B' (t + j)
  have two := texc_attach room load f B (t + j)
  rw [if_neg (by omega), add_sub_cancel_right] at one two
  rw [← one, glued, two]
  exact Bx t t0 (by omega)

end ColdIsing.Stepped
