/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.LinearConfine
public import ColdIsingBox.Stepped.Translate
public import ColdIsingBox.Stepped.Blocks
public import ColdIsingBox.Stepped.Normal

/-!
# The bad pieces of an attached block are near its start
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s T Y : ℤ} {r N₀ : ℕ} {a : Cell 2 → Col}

/-- A field which is a normal block between the times `T` and `T + n` has its bad pieces of
these times near the start of the block. -/
theorem near_attached {B : Block r N₀ s} (h : B.Normal) (hY : (Y + T + s) % 2 = 0)
    (agree : ∀ x, T ≤ tm s x → tm s x ≤ T + B.n →
      a x = (tr (place T Y B.u)).map B.b x)
    {E : ℕ} (hE : B.exc + B.n ≤ E) {p : Piece 2} (hp : p ∈ bad a) (t0 : T ≤ ptime s p)
    (tn : ptime s p < T + B.n) : |sm (Walls.base p) - Y| ≤ 330 * E + 3700 := by
  obtain ⟨e1, e2⟩ := place_spec hY B.at_start.1
  obtain ⟨w, hw⟩ : ∃ w : Cell 2, w = place T Y B.u := ⟨_, rfl⟩
  rw [← hw] at e1 e2 agree
  have col : ∀ x : Cell 2, T ≤ tm s x → tm s x ≤ T + B.n → a x = B.b (x - w) := by
    intro x x0 x1
    rw [agree x x0 x1, tr_apply]
  have time : ∀ x : Cell 2, tm s (x - w) = tm s x - T := by
    intro x
    unfold tm
    simp only [Pi.sub_apply]
    omega
  have pos : ∀ x : Cell 2, sm (x - w) = sm x - (Y - B.u) := by
    intro x
    unfold sm
    simp only [Pi.sub_apply]
    omega
  have dir0 : ∀ x : Cell 2, tm s (x + dir 0) = tm s x + 1 := tm_add_dir_zero
  have dir1 : ∀ x : Cell 2, tm s (x + dir 1) = tm s x - 1 := by
    intro x
    conv_lhs => rw [cell_eta x, add_dir_one]
    simp only [tm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have key : ∀ q : Piece 2, q ∈ bad B.b → ptime s q = ptime s p - T →
      |sm (Walls.base q) - B.u| ≤ 330 * E + 3700 := fun q qb qt ↦
    near_bad_linear h hE qb (by omega) (by omega)
  cases p with
  | cell x =>
    rw [ptime_cell] at t0 tn
    have e : a x = B.b (x - w) := col x t0 (by omega)
    have qb : Piece.cell (x - w) ∈ bad B.b := by
      change ¬Regular (B.b (x - w))
      rw [← e]
      exact hp
    have := key _ qb (by rw [ptime_cell, ptime_cell, time])
    change |sm (x - w) - B.u| ≤ _ at this
    change |sm x - Y| ≤ _
    rw [pos] at this
    rw [show sm x - Y = sm x - (Y - B.u) - B.u by ring]
    exact this
  | face x i =>
    have shift : x + dir i - w = x - w + dir i := by abel
    have ends : a x = B.b (x - w) ∧ a (x + dir i) = B.b (x - w + dir i) ∧
        ptime s (Piece.face (x - w) i) = ptime s (Piece.face x i) - T := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [ptime_zero] at t0 tn
        refine ⟨col x t0 (by omega), ?_, by rw [ptime_zero, ptime_zero, time]⟩
        rw [col (x + dir 0) (by rw [dir0]; omega) (by rw [dir0]; omega), shift]
      · rw [ptime_one] at t0 tn
        refine ⟨col x (by omega) (by omega), ?_, by rw [ptime_one, ptime_one, time]; ring⟩
        rw [col (x + dir 1) (by rw [dir1]; omega) (by rw [dir1]; omega), shift]
    obtain ⟨e, e', et⟩ := ends
    have qb : Piece.face (x - w) i ∈ bad B.b := by
      change B.b (x - w) ≠ B.b (x - w + dir i)
      rw [← e, ← e']
      exact hp
    have := key _ qb et
    change |sm (x - w) - B.u| ≤ _ at this
    change |sm x - Y| ≤ _
    rw [pos] at this
    rw [show sm x - Y = sm x - (Y - B.u) - B.u by ring]
    exact this

end ColdIsing.Stepped
