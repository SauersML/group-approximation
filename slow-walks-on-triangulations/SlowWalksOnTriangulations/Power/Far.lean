/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Power.Scale

/-!
# Leaves that are far away do not count

To a tree `s` other trees are joined one after the other, on the left or on the right. In the tree
`hang s l` that comes out, `far ψ s l` is the height of the place where `s` hangs. If this height is
at least `3 r`, then no leaf of `s` is counted at the scale `r`, and so the number of leaves counted
in `hang s l` is at most the sum of these numbers for the joined trees (`count_hang_le`). The same
goes over to the next function `next θ N r ψ` (`next_hang_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

open Finset Real
open scoped BinaryTree

/-- Join a tree to `s`, on the left for `true` and on the right for `false`. -/
def put (s : BinaryTree Unit) (p : Bool × BinaryTree Unit) : BinaryTree Unit :=
  bif p.1 then p.2 △ s else s △ p.2

/-- Join the trees of a list to `s`, one after the other. -/
def hang (s : BinaryTree Unit) (l : List (Bool × BinaryTree Unit)) : BinaryTree Unit :=
  l.foldl put s

/-- The sum of `f` over the trees of a list. -/
def total (f : BinaryTree Unit → ℝ) (l : List (Bool × BinaryTree Unit)) : ℝ :=
  (l.map fun p => f p.2).sum

/-- The height of the place where `s` hangs in `hang s l`. -/
noncomputable def far (ψ : BinaryTree Unit → ℝ) (s : BinaryTree Unit)
    (l : List (Bool × BinaryTree Unit)) : ℝ :=
  ψ s + total ψ l - ψ (hang s l)

/-- What `ψ` loses when one tree is joined to `s`. -/
noncomputable def putDrop (ψ : BinaryTree Unit → ℝ) (s : BinaryTree Unit)
    (p : Bool × BinaryTree Unit) : ℝ :=
  bif p.1 then drop ψ p.2 s else drop ψ s p.2

theorem hang_nil (s : BinaryTree Unit) : hang s [] = s := rfl

theorem hang_cons (s : BinaryTree Unit) (p : Bool × BinaryTree Unit)
    (l : List (Bool × BinaryTree Unit)) : hang s (p :: l) = hang (put s p) l := rfl

theorem hang_append (s : BinaryTree Unit) (l l' : List (Bool × BinaryTree Unit)) :
    hang s (l ++ l') = hang (hang s l) l' :=
  List.foldl_append

section Total

variable (f g : BinaryTree Unit → ℝ)

theorem total_nil : total f [] = 0 := rfl

theorem total_cons (p : Bool × BinaryTree Unit) (l : List (Bool × BinaryTree Unit)) :
    total f (p :: l) = f p.2 + total f l := List.sum_cons

theorem total_append (l l' : List (Bool × BinaryTree Unit)) :
    total f (l ++ l') = total f l + total f l' := by
  rw [total, List.map_append, List.sum_append]
  rfl

variable {f g}

theorem total_mono (h : ∀ t, f t ≤ g t) (l : List (Bool × BinaryTree Unit)) :
    total f l ≤ total g l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [total_cons, total_cons]
    exact add_le_add (h p.2) ih

theorem total_nonneg (h : ∀ t, 0 ≤ f t) (l : List (Bool × BinaryTree Unit)) : 0 ≤ total f l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [total_cons]
    exact add_nonneg (h p.2) ih

theorem total_add_mul (a b : ℝ) (l : List (Bool × BinaryTree Unit)) :
    total (fun t => a * f t + b * g t) l = a * total f l + b * total g l := by
  induction l with
  | nil => rw [total_nil, total_nil, total_nil, mul_zero, mul_zero, add_zero]
  | cons p l ih =>
    rw [total_cons, total_cons, total_cons, ih]
    ring

theorem total_one (l : List (Bool × BinaryTree Unit)) : total (fun _ => 1) l = l.length := by
  induction l with
  | nil => rw [total_nil, List.length_nil, Nat.cast_zero]
  | cons p l ih =>
    rw [total_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

end Total

section Far

variable (ψ : BinaryTree Unit → ℝ)

theorem far_nil (s : BinaryTree Unit) : far ψ s [] = 0 := by
  rw [far, hang_nil, total_nil, add_zero, sub_self]

theorem putDrop_eq (s : BinaryTree Unit) (p : Bool × BinaryTree Unit) :
    putDrop ψ s p = ψ s + ψ p.2 - ψ (put s p) := by
  obtain ⟨_ | _, u⟩ := p
  · rfl
  · change ψ u + ψ s - ψ (u △ s) = ψ s + ψ u - ψ (u △ s)
    rw [add_comm (ψ u)]

theorem far_cons (s : BinaryTree Unit) (p : Bool × BinaryTree Unit)
    (l : List (Bool × BinaryTree Unit)) :
    far ψ s (p :: l) = putDrop ψ s p + far ψ (put s p) l := by
  rw [far, far, hang_cons, total_cons, putDrop_eq]
  ring

theorem far_append (s : BinaryTree Unit) (l l' : List (Bool × BinaryTree Unit)) :
    far ψ s (l ++ l') = far ψ s l + far ψ (hang s l) l' := by
  rw [far, far, far, hang_append, total_append]
  ring

variable {ψ}

theorem putDrop_nonneg (hψ : ∀ a b, 0 ≤ drop ψ a b) (s : BinaryTree Unit)
    (p : Bool × BinaryTree Unit) : 0 ≤ putDrop ψ s p := by
  obtain ⟨_ | _, u⟩ := p
  · exact hψ s u
  · exact hψ u s

theorem far_nonneg (hψ : ∀ a b, 0 ≤ drop ψ a b) (l : List (Bool × BinaryTree Unit)) :
    ∀ s, 0 ≤ far ψ s l := by
  induction l with
  | nil => intro s; exact (far_nil ψ s).ge
  | cons p l ih =>
    intro s
    rw [far_cons]
    exact add_nonneg (putDrop_nonneg hψ s p) (ih _)

/-- The leaves of `t`, counted as if all of them were higher by `d`. -/
noncomputable def countUp (r : ℝ) (ψ : BinaryTree Unit → ℝ) (d : ℝ) (t : BinaryTree Unit) : ℝ :=
  ∑ h ∈ range (t.numNodes + 1), kern ((height ψ t h + d) / r)

theorem countUp_zero (r : ℝ) (t : BinaryTree Unit) : countUp r ψ 0 t = count r ψ t := by
  rw [countUp, count]
  simp only [add_zero]

theorem countUp_le {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (t : BinaryTree Unit) :
    countUp r ψ d t ≤ count r ψ t :=
  sum_le_sum fun _ _ => kern_anti (div_le_div_of_nonneg_right (by linarith) hr.le)

theorem countUp_eq_zero {r d : ℝ} (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b) (hd : 3 * r ≤ d)
    (t : BinaryTree Unit) : countUp r ψ d t = 0 := by
  refine sum_eq_zero fun h hh => kern_eq_zero ?_
  rw [mem_range] at hh
  rw [le_div_iff₀ hr]
  linarith [height_nonneg hψ t h (by omega)]

theorem countUp_node (r d : ℝ) (a b : BinaryTree Unit) :
    countUp r ψ d (a △ b) =
      countUp r ψ (drop ψ a b + d) a + countUp r ψ (drop ψ a b + d) b := by
  rw [countUp, countUp, countUp, sum_leaves]
  congr 1
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    rw [height_left ψ a b (h := h) (by omega), add_assoc]
  · refine sum_congr rfl fun h _ => ?_
    rw [height_right, add_assoc]

theorem countUp_put (r d : ℝ) (s : BinaryTree Unit) (p : Bool × BinaryTree Unit) :
    countUp r ψ d (put s p) =
      countUp r ψ (putDrop ψ s p + d) s + countUp r ψ (putDrop ψ s p + d) p.2 := by
  obtain ⟨_ | _, u⟩ := p
  · exact countUp_node r d s u
  · exact (countUp_node r d u s).trans (add_comm _ _)

theorem countUp_hang_le {r : ℝ} (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b)
    (l : List (Bool × BinaryTree Unit)) : ∀ s d, 0 ≤ d →
      countUp r ψ d (hang s l) ≤ countUp r ψ (far ψ s l + d) s + total (count r ψ) l := by
  induction l with
  | nil =>
    intro s d _
    rw [hang_nil, far_nil, zero_add, total_nil, add_zero]
  | cons p l ih =>
    intro s d hd
    have h1 := ih (put s p) d hd
    have h2 : 0 ≤ putDrop ψ s p + (far ψ (put s p) l + d) :=
      add_nonneg (putDrop_nonneg hψ s p) (add_nonneg (far_nonneg hψ l _) hd)
    have h3 := countUp_le (ψ := ψ) hr h2 p.2
    rw [countUp_put] at h1
    rw [hang_cons, far_cons, total_cons, add_assoc (putDrop ψ s p)]
    linarith

/-- **Leaves that are far away do not count.** -/
theorem count_hang_le {r : ℝ} (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b) {s : BinaryTree Unit}
    {l : List (Bool × BinaryTree Unit)} (hl : 3 * r ≤ far ψ s l) :
    count r ψ (hang s l) ≤ total (count r ψ) l := by
  have h1 := countUp_hang_le hr hψ l s 0 le_rfl
  rw [countUp_zero, add_zero, countUp_eq_zero hr hψ hl, zero_add] at h1
  exact h1

theorem next_hang_le {θ N r : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hN : 0 ≤ N) (hr : 0 < r)
    (hψ : ∀ a b, 0 ≤ drop ψ a b) {s : BinaryTree Unit} {l : List (Bool × BinaryTree Unit)}
    (hl : 3 * r ≤ far ψ s l) (h : ψ (hang s l) ≤ total ψ l) :
    next θ N r ψ (hang s l) ≤ total (next θ N r ψ) l := by
  have e : total (next θ N r ψ) l = (1 - θ) * total ψ l + θ / N * total (count r ψ) l :=
    total_add_mul _ _ l
  rw [e, next]
  exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.2 h1))
    (mul_le_mul_of_nonneg_left (count_hang_le hr hψ hl) (div_nonneg h0 hN))

end Far

end SlowWalksOnTriangulations.Power
