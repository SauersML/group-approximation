/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Brin2vKazhdan.Cells
public import Mathlib.Data.List.Infix
public import Mathlib.Tactic.Group

/-!
# The two halves of the square, and copies behind addresses

The first letter `e` of tape one cuts the square into two halves.

* `half e : brinTwoV →* brinTwoV` acts in the half `e` as the given element acts on the whole square;
* `behind i` does the same behind the address `i` on tape one;
* `magnifier` is the element with `0, 10, 11 ↦ 00, 01, 1` on tape one;
* `mag e m`, a power of it or of its inverse, magnifies the constant address of `m + 1` letters `e` to the half `e`;
* `toConst e i` exchanges the address `i` with the constant address of the same length.

So `mag e m * half e (toConst e i)`, for an address `i` of length `m`, carries the copy behind `i` inside the half `e` to
the original action on that half (`mag_toConst_conj`). These are the elements `T i` of `CheapCopies`.
-/

@[expose] public section

set_option autoImplicit false

namespace Brin2vKazhdan

noncomputable section

/-! ### Half groups and copies behind an address -/

/-- `2V` acting behind the address `i` on tape one. -/
def behind (i : List Bool) : brinTwoV →* brinTwoV := inside i []

/-- `2V` acting in the half where tape one begins with `e`. -/
def half (e : Bool) : brinTwoV →* brinTwoV := inside [e] []

theorem behind_append (i j : List Bool) (g : brinTwoV) :
    behind (i ++ j) g = behind i (behind j g) := inside_append i [] j [] g

theorem half_behind (e : Bool) (i : List Bool) (g : brinTwoV) :
    half e (behind i g) = behind (e :: i) g := (behind_append [e] i g).symm

/-- Copies behind different addresses of one length commute. -/
theorem behind_commute {i j : List Bool} (hlen : i.length = j.length) (hne : i ≠ j)
    (g h : brinTwoV) : Commute (behind i g) (behind j h) :=
  inside_commute (disjoint_rect_of_ne [] [] hlen hne) g h

/-- Conjugation by a replacement of the address moves the copy, with the same labelling. -/
theorem conj_behind {f : brinTwoV} {i j : List Bool} (hf : ReplacesPrefixes f.1 i [] j [])
    (g : brinTwoV) : f * behind i g * f⁻¹ = behind j g := conj_inside hf g

/-! ### Concrete exchanges, for use with `decide` -/

/-- Rectangles are disjoint as soon as their tape-one prefixes are incomparable; for concrete words this
is `disjoint_of_decide _ _ (by decide)`. -/
theorem disjoint_of_decide {p a : List Bool} (q b : List Bool) (h : ¬ p <+: a ∧ ¬ a <+: p) :
    Disjoint (rect p q) (rect a b) := disjoint_rect_fst q b h.1 h.2

/-! ### The magnifier -/

/-- On tape one `0, 10, 11 ↦ 00, 01, 1`, written as a product of three exchanges. -/
def magnifier : brinTwoV :=
  exch [false, false] [] [false, true] [] * (exch [false] [] [true] [] *
    exch [false] [] [true, true] [])

theorem magnifier_zero : ReplacesPrefixes magnifier.1 [false] [] [false, false] [] :=
  ((exch_left (disjoint_of_decide [] [] (by decide))).comp
    ((exch_right (disjoint_of_decide [] [] (by decide))).append [true] [])).comp
      (exch_right (disjoint_of_decide [] [] (by decide)))

theorem magnifier_one_one : ReplacesPrefixes magnifier.1 [true, true] [] [true] [] :=
  ((exch_right (disjoint_of_decide [] [] (by decide))).comp
    (exch_left (disjoint_of_decide [] [] (by decide)))).comp
      (mapsRect_exch_of_disjoint (disjoint_of_decide [] [] (by decide))
        (disjoint_of_decide [] [] (by decide)))

theorem magnifier_pow_zero (m : ℕ) :
    ReplacesPrefixes (magnifier ^ m).1 [false] [] (List.replicate (m + 1) false) [] := by
  induction m with
  | zero => exact mapsRect_one _ _
  | succ m ih =>
    have h1 : ReplacesPrefixes magnifier.1 (List.replicate (m + 1) false) []
        (List.replicate (m + 2) false) [] :=
      magnifier_zero.append (List.replicate m false) []
    rw [pow_succ']
    exact ih.comp h1

theorem magnifier_pow_one (m : ℕ) :
    ReplacesPrefixes (magnifier ^ m).1 (List.replicate (m + 1) true) [] [true] [] := by
  induction m with
  | zero => exact mapsRect_one _ _
  | succ m ih =>
    have h1 : ReplacesPrefixes magnifier.1 (List.replicate (m + 2) true) []
        (List.replicate (m + 1) true) [] :=
      magnifier_one_one.append (List.replicate m true) []
    rw [pow_succ]
    exact h1.comp ih

/-- The power of the magnifier that belongs to the half `e`: the inverse of the `m`-th power for `false`, the `m`-th
power for `true`. -/
def mag (e : Bool) (m : ℕ) : brinTwoV := if e then magnifier ^ m else (magnifier ^ m)⁻¹

/-- `mag e m` magnifies the constant address `e, …, e` of length `m + 1` to the whole half `e`. -/
theorem mag_spec (e : Bool) (m : ℕ) :
    ReplacesPrefixes (mag e m).1 (List.replicate (m + 1) e) [] [e] [] := by
  cases e
  · exact (magnifier_pow_zero m).inv
  · exact magnifier_pow_one m

/-- `mag e m` conjugates the copy behind the constant address onto the half group. -/
theorem mag_conj (e : Bool) (m : ℕ) (g : brinTwoV) :
    mag e m * half e (behind (List.replicate m e) g) * (mag e m)⁻¹ = half e g := by
  rw [half_behind]
  exact conj_inside (mag_spec e m) g

/-! ### Moving an address to the constant address -/

/-- Exchange the address `i` with the constant address of the same length. -/
def toConst (e : Bool) (i : List Bool) : brinTwoV :=
  exch i [] (List.replicate i.length e) []

theorem toConst_spec (e : Bool) (i : List Bool) :
    ReplacesPrefixes (toConst e i).1 i [] (List.replicate i.length e) [] := by
  by_cases h : i = List.replicate i.length e
  · have h1 : toConst e i = 1 := by
      rw [toConst, ← h]
      exact exch_of_not_disjoint fun hd ↦
        Set.disjoint_left.1 hd (prepend_mem_rect i [] (fun _ ↦ false) fun _ ↦ false)
          (prepend_mem_rect i [] (fun _ ↦ false) fun _ ↦ false)
    rw [h1, ← h]
    exact mapsRect_one i []
  · exact exch_left (disjoint_rect_of_ne [] [] List.length_replicate.symm h)

/-- **Magnification of an address.** One element carries the copies of all `g` behind the address `i` inside the half `e`
to the original actions on that half. -/
theorem mag_toConst_conj (e : Bool) (i : List Bool) (g : brinTwoV) :
    (mag e i.length * half e (toConst e i)) * half e (behind i g) *
      (mag e i.length * half e (toConst e i))⁻¹ = half e g := by
  have h : half e (toConst e i) * half e (behind i g) * (half e (toConst e i))⁻¹ =
      half e (behind (List.replicate i.length e) g) := by
    rw [← map_inv, ← map_mul, ← map_mul, conj_behind (toConst_spec e i)]
  rw [← mag_conj e i.length g, ← h]
  group

/-- The same as an intertwining relation. -/
theorem mag_toConst_intertwine (e : Bool) (i : List Bool) (g : brinTwoV) :
    half e g * (mag e i.length * half e (toConst e i)) =
      (mag e i.length * half e (toConst e i)) * half e (behind i g) := by
  rw [← mag_toConst_conj e i g, inv_mul_cancel_right]

end

end Brin2vKazhdan
