/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.FlipJunction

/-!
# L14: sets away from the difference of two fields cancel

Two fields which agree up to a clear time have the same `Θ` on the sets before it.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a a' : Cell 2 → Col} {r N₀ : ℕ} {g g' : Cell 2 → ℤ}
  {Q : Finset (Site 2)} {H L M Rm : ℕ} {β : ℝ} {R : Finset (Cell 2)}

theorem glue_eq_right (h : ∀ x, tm s x < j → a x = a' x) : glue s j a a' = a' := by
  funext x
  unfold glue
  split_ifs with hx
  · exact h x hx
  · rfl

theorem glue_eq_left (h : ∀ x, j ≤ tm s x → a' x = a x) : glue s j a a' = a := by
  funext x
  unfold glue
  split_ifs with hx
  · rfl
  · exact h x (not_lt.1 hx)

/-- Fields which agree up to a clear time have the same `Θ` before it. -/
theorem thetas_eq_of_agree_left (room : 7 ≤ r) (load : 27 ≤ N₀) (ga : Good s σ a)
    (gb : Good s τ a') (agree : ∀ x, tm s x ≤ j → a x = a' x) (ca : Clear r N₀ s a ∅ j)
    (cb : Clear r N₀ s a' ∅ j) (h : Env g Q H L M Rm (rest a') (family a'))
    (h' : Env g' Q H L M Rm (rest a) (family a)) (rm : Room H (Rm + 1))
    (big : 4 * Real.sqrt N₀ + 10 < r) (left : ∀ w ∈ R, tm s w < j - r) (card : R.card ≤ N₀) :
    Thetas g Q H L M β (rest a') (family a') R =
      Thetas g' Q H L M β (rest a) (family a) R := by
  have J : Junction r N₀ s j σ τ a a' :=
    ⟨room, load, ga.near, gb.near, fun x hx ↦ agree x hx.le, ca, cb⟩
  have e := glue_eq_right (s := s) (j := j) fun x hx ↦ agree x hx.le
  have := thetas_left (β := β) J ga gb (g := g) (g' := g') (Q := Q) (H := H) (L := L) (M := M)
    (Rm := Rm) (R := R) (by rwa [e]) h' rm big (by omega) left card
  rwa [e] at this

/-- Fields which agree from a clear time on have the same `Θ` after it. -/
theorem thetas_eq_of_agree_right (room : 7 ≤ r) (load : 27 ≤ N₀) (ga : Good s σ a)
    (gb : Good s τ a') (agree : ∀ x, j ≤ tm s x → a x = a' x) (ca : Clear r N₀ s a ∅ j)
    (cb : Clear r N₀ s a' ∅ j) (h : Env g Q H L M Rm (rest a') (family a'))
    (h' : Env g' Q H L M Rm (rest a) (family a)) (rm : Room H (Rm + 1))
    (big : 4 * Real.sqrt N₀ + 10 < r) (right : ∀ w ∈ R, j + r < tm s w) (card : R.card ≤ N₀) :
    Thetas g Q H L M β (rest a') (family a') R =
      Thetas g' Q H L M β (rest a) (family a) R := by
  have J : Junction r N₀ s j τ σ a' a :=
    ⟨room, load, gb.near, ga.near, fun x hx ↦ (agree x hx.ge).symm, cb, ca⟩
  have e' : glue s j a' a = a' := glue_eq_left fun x hx ↦ agree x hx
  have := thetas_right (β := β) J gb ga (g := g) (g' := g') (Q := Q) (H := H) (L := L) (M := M)
    (Rm := Rm) (R := R) (by rwa [e']) h' rm big (by omega) right card
  rwa [e'] at this

end ColdIsing.Stepped
