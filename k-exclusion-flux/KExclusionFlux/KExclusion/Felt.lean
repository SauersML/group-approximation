/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Rule
public import Mathlib.Order.Interval.Set.Defs

/-!
# What it says that a ring is felt

A ring of the bond `y` is *felt* at the place `z` if the height at `z`, some rings later, is larger
than it would have been without this ring.  If so, then for every height `e` that has fewer
particles than `h` at every place, and also for every `e` that has more particles than `h` at every
place, the height at `z` has gained on the height at `y` at least as much for `h` as for `e`:

`after K l h z - h y ≥ after K l e z - e y` (`felt_of_fewer`, `felt_of_more`).

For densities close to each other the difference of the two sides has a mean that is known up to
fluctuations, and it is negative unless the place `y` is close to one line in space and time.  So
only rings near this line are felt.

The proof uses only that rings keep the order and commute with constants and minima (`felt_of_set`).
Say that `h` grows from `y` at least as fast as `e` on a set `S`.  Let `g` be the maximum of `h` and
of `e` raised by `h y - e y`; it is `h` on `S`.  So `h` is the minimum of `g` and of `h` raised by
one on `S`.  If raising `h` on `S` is felt, the height at `z` is therefore that of `g`, and `g` is
at least the raised `e`.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

open Classical in
/-- The general form: `q` is any function of the heights that keeps the order and commutes with
constants and minima. -/
theorem felt_of_set {q : (ℤ → ℝ) → ℝ} (hq : Monotone q) (hc : ∀ h c, q (fun x ↦ h x + c) = q h + c)
    (hm : ∀ h g, q (h ⊓ g) = q h ⊓ q g) {h h' e : ℤ → ℝ} {S : Set ℤ} {y : ℤ}
    (hS : ∀ x ∈ S, e x - e y ≤ h x - h y) (h1 : ∀ x ∈ S, h' x ≤ h x + 1) (h2 : ∀ x ∉ S, h' x ≤ h x)
    (hf : q h < q h') : q e - e y ≤ q h - h y := by
  set g : ℤ → ℝ := h ⊔ fun x ↦ e x + (h y - e y) with hg
  set u : ℤ → ℝ := fun x ↦ if x ∈ S then h x + 1 else h x with hu
  have h3 : g ⊓ u = h := by
    funext x
    have h4 : g x = max (h x) (e x + (h y - e y)) := rfl
    have h5 : (g ⊓ u) x = min (g x) (u x) := rfl
    rw [h5]
    by_cases hx : x ∈ S
    · have h6 : u x = h x + 1 := if_pos hx
      have h7 : g x = h x := by
        rw [h4]
        exact max_eq_left (by linarith [hS x hx])
      rw [h6, h7]
      exact min_eq_left (by linarith)
    · have h6 : u x = h x := if_neg hx
      rw [h6]
      exact min_eq_right (h4 ▸ le_max_left _ _)
  have h8 : h' ≤ u := by
    intro x
    by_cases hx : x ∈ S
    · exact (h1 x hx).trans_eq (if_pos hx : u x = h x + 1).symm
    · exact (h2 x hx).trans_eq (if_neg hx : u x = h x).symm
  have h9 : q h = min (q g) (q u) := by
    conv_lhs => rw [← h3]
    exact hm g u
  have h10 : q g ≤ q h := by
    rcases min_choice (q g) (q u) with h11 | h11
    · exact (h9.trans h11).ge
    · exact absurd (hf.trans_le (hq h8)) (h9.trans h11).not_lt
  have h12 : q e + (h y - e y) ≤ q g := by
    rw [← hc]
    exact hq le_sup_right
  linarith

variable {K : ℝ} {h e : ℤ → ℝ} {l : List ℤ} {y z : ℤ}

theorem felt_of_ring {S : Set ℤ} (hy : y ∈ S) (hS : ∀ x ∈ S, e x - e y ≤ h x - h y)
    (hf : after K l h z < after K l (ringAt K y h) z) :
    after K l e z - e y ≤ after K l h z - h y := by
  refine felt_of_set (q := fun h ↦ after K l h z) (fun _ _ hg ↦ after_mono l hg z)
    (fun h c ↦ congrFun (after_add_const K l h c) z) (fun h g ↦ congrFun (after_min K l h g) z)
    hS (h' := ringAt K y h) (fun x _ ↦ ?_) (fun x hx ↦ ?_) hf
  · refine (ringAt_le K y h x).trans ?_
    split_ifs <;> linarith
  · exact (ringAt_of_ne K (fun hxy : x = y ↦ hx (hxy ▸ hy)) h).le

/-- **A felt ring, compared with fewer particles.** -/
theorem felt_of_fewer (hd : Monotone fun x ↦ h x - e x)
    (hf : after K l h z < after K l (ringAt K y h) z) :
    after K l e z - e y ≤ after K l h z - h y := by
  refine felt_of_ring (S := Set.Ici y) (Set.mem_Ici.2 le_rfl) (fun x hx ↦ ?_) hf
  have h1 : h y - e y ≤ h x - e x := hd (Set.mem_Ici.1 hx)
  linarith

/-- **A felt ring, compared with more particles.** -/
theorem felt_of_more (hd : Monotone fun x ↦ e x - h x)
    (hf : after K l h z < after K l (ringAt K y h) z) :
    after K l e z - e y ≤ after K l h z - h y := by
  refine felt_of_ring (S := Set.Iic y) (Set.mem_Iic.2 le_rfl) (fun x hx ↦ ?_) hf
  have h1 : e x - h x ≤ e y - h y := hd (Set.mem_Iic.1 hx)
  linarith

end KExclusionFlux.KExclusion
