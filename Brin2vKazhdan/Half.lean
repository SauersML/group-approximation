/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/Half.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Cells
public import Mathlib.Data.List.Infix
public import Mathlib.Tactic.Group

/-!
# The two halves, copies behind addresses, the magnifier, and the charts

The first bit `e` of tape one cuts the square into two halves.  For `A` the half `e` and `D` the half `!e`:

* `half e : brinTwoV →* brinTwoV` acts in the half `e`; its range is the group supported there;
* `behind i` acts behind the address `i` on tape one, and `half e (behind i s)` is the paper's `a_i(s)`;
* `magnifier` is the paper's `t` with `0, 10, 11 ↦ 00, 01, 1`;
* `mag e m` is the paper's `U_A`: it magnifies the constant address of `m + 1` letters `e` to the half `e`;
* `toConst e i` is the paper's `W_i`, the internal exchange of the address `i` with the constant address;
* `chart e k` is the paper's `q_k`: it exchanges `D` with a rectangle `(e, 1^k 0)` in `A`.  One sequence
  serves for all `n`;
* `room e m k = chart e k * mag e m` is the paper's `p_k`.

All inclusions between conjugated half groups are given by explicit formulas.  "The paper" is
`research/artifacts/two-tapes-illustrated/ideal.tex`.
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

theorem behind_injective (i : List Bool) : Function.Injective (behind i) := inside_injective i []

theorem half_injective (e : Bool) : Function.Injective (half e) := inside_injective [e] []

theorem behind_append (i j : List Bool) (g : brinTwoV) :
    behind (i ++ j) g = behind i (behind j g) := inside_append i [] j [] g

theorem half_behind (e : Bool) (i : List Bool) (g : brinTwoV) :
    half e (behind i g) = behind (e :: i) g := (behind_append [e] i g).symm

/-- The half group is the group of all elements supported in the half. -/
theorem mem_range_half {e : Bool} {f : brinTwoV} :
    f ∈ (half e).range ↔ SupportedIn f.1 (rect [e] []) := mem_range_inside

theorem disjoint_half (e : Bool) (q b : List Bool) : Disjoint (rect [e] q) (rect [!e] b) :=
  disjoint_rect_of_ne q b rfl (by cases e <;> decide)

/-- The two half groups commute. -/
theorem half_commute (e : Bool) (g h : brinTwoV) : Commute (half e g) (half (!e) h) :=
  inside_commute (disjoint_half e [] []) g h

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

/-- The paper's `t`: on tape one `0, 10, 11 ↦ 00, 01, 1`, written as a product of three exchanges. -/
def magnifier : brinTwoV :=
  exch [false, false] [] [false, true] [] * (exch [false] [] [true] [] *
    exch [false] [] [true, true] [])

theorem magnifier_zero : ReplacesPrefixes magnifier.1 [false] [] [false, false] [] :=
  ((exch_left (disjoint_of_decide [] [] (by decide))).comp
    ((exch_right (disjoint_of_decide [] [] (by decide))).append [true] [])).comp
      (exch_right (disjoint_of_decide [] [] (by decide)))

theorem magnifier_one_zero : ReplacesPrefixes magnifier.1 [true, false] [] [false, true] [] :=
  ((mapsRect_exch_of_disjoint (disjoint_of_decide [] [] (by decide))
      (disjoint_of_decide [] [] (by decide))).comp
    ((exch_right (disjoint_of_decide [] [] (by decide))).append [false] [])).comp
      (exch_left (disjoint_of_decide [] [] (by decide)))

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

/-- The paper's `U_A` for `A` the half `e`: `t⁻ᵐ` for the zero half, `tᵐ` for the one half. -/
def mag (e : Bool) (m : ℕ) : brinTwoV := if e then magnifier ^ m else (magnifier ^ m)⁻¹

/-- `U_D = U_A⁻¹`. -/
theorem mag_not (e : Bool) (m : ℕ) : mag (!e) m = (mag e m)⁻¹ := by
  cases e
  · exact (inv_inv _).symm
  · rfl

/-- `U_A` magnifies the constant address `e, …, e` of length `m + 1` to the whole half `e`. -/
theorem mag_spec (e : Bool) (m : ℕ) :
    ReplacesPrefixes (mag e m).1 (List.replicate (m + 1) e) [] [e] [] := by
  cases e
  · exact (magnifier_pow_zero m).inv
  · exact magnifier_pow_one m

/-- `U_A` shrinks the opposite half `D` into itself. -/
theorem mag_spec_not (e : Bool) (m : ℕ) :
    ReplacesPrefixes (mag e m).1 [!e] [] (List.replicate (m + 1) (!e)) [] := by
  have h := (mag_spec (!e) m).inv
  rw [mag_not] at h
  exact h

/-- `U_A` conjugates the copy behind the constant address onto the half group. -/
theorem mag_conj (e : Bool) (m : ℕ) (g : brinTwoV) :
    mag e m * half e (behind (List.replicate m e) g) * (mag e m)⁻¹ = half e g := by
  rw [half_behind]
  exact conj_inside (mag_spec e m) g

/-- `U_A⁻¹ A U_A ⊆ A`, explicitly. -/
theorem mag_inv_conj (e : Bool) (m : ℕ) (g : brinTwoV) :
    (mag e m)⁻¹ * half e g * mag e m = half e (behind (List.replicate m e) g) := by
  rw [← mag_conj e m g]
  group

/-- `U_A D U_A⁻¹ ⊆ D`, explicitly. -/
theorem mag_conj_not (e : Bool) (m : ℕ) (g : brinTwoV) :
    mag e m * half (!e) g * (mag e m)⁻¹ = half (!e) (behind (List.replicate m (!e)) g) := by
  rw [half_behind]
  exact conj_inside (mag_spec_not e m) g

/-! ### Moving an address to the constant address -/

/-- The paper's `W_i` before restriction to a half: exchange the address `i` with the constant address. -/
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

/-- **Magnification of an address.**  `U_A W_i` conjugates the `i`th copy inside `A` to the original
action on `A`, with the same labelling. -/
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

/-! ### Charts: the opposite half inside disjoint rectangles -/

/-- The prefix-free words `1^k 0`. -/
def code (k : ℕ) : List Bool := List.replicate k true ++ [false]

theorem not_code_prefix {k l : ℕ} (h : k ≠ l) : ¬ code k <+: code l := by
  intro hp
  obtain ⟨hle, hget⟩ := List.prefix_iff_getElem.1 hp
  have hk : (code k).length = k + 1 := by simp [code]
  have hl : (code l).length = l + 1 := by simp [code]
  have h1 := hget k (by omega)
  have h2 : (code k)[k]'(by omega) = false := by simp [code]
  have h3 : (code l)[k]'(by omega) = true := by
    have h4 : k < (List.replicate l true).length := by rw [List.length_replicate]; omega
    simp only [code]
    rw [List.getElem_append_left h4, List.getElem_replicate]
  rw [h2, h3] at h1
  exact Bool.false_ne_true h1

theorem disjoint_code (p a : List Bool) {k l : ℕ} (h : k ≠ l) :
    Disjoint (rect p (code k)) (rect a (code l)) :=
  disjoint_rect_snd p a (not_code_prefix h) (not_code_prefix h.symm)

/-- The paper's `q_k` for `A` the half `e`: exchange `D`, the half `!e`, with the rectangle `(e, 1^k 0)`. -/
def chart (e : Bool) (k : ℕ) : brinTwoV := exch [!e] [] [e] (code k)

theorem chart_spec (e : Bool) (k : ℕ) : ReplacesPrefixes (chart e k).1 [!e] [] [e] (code k) :=
  exch_left (disjoint_half e _ _).symm

theorem chart_inv (e : Bool) (k : ℕ) : (chart e k)⁻¹ = chart e k := exch_inv _ _ _ _

/-- The chart `l` fixes the rectangle of the chart `k ≠ l`. -/
theorem chart_fixes (e : Bool) {k l : ℕ} (h : k ≠ l) :
    ReplacesPrefixes (chart e l).1 [e] (code k) [e] (code k) :=
  mapsRect_exch_of_disjoint (disjoint_half e _ _) (disjoint_code _ _ h)

/-- **`g⁻¹ D g ⊆ A` for `g = q_k⁻¹ q_l`, `k ≠ l`**, with the element of `A` given explicitly. -/
theorem chart_conj (e : Bool) {k l : ℕ} (h : k ≠ l) (g : brinTwoV) :
    ((chart e k)⁻¹ * chart e l)⁻¹ * half (!e) g * ((chart e k)⁻¹ * chart e l) =
      half e (inside [] (code k) g) := by
  have h1 : ReplacesPrefixes ((chart e l)⁻¹ * chart e k).1 [!e] [] [e] (code k) := by
    rw [chart_inv]
    exact (chart_spec e k).comp (chart_fixes e h)
  have h2 := conj_inside h1 g
  have h3 : inside [e] (code k) g = half e (inside [] (code k) g) :=
    inside_append [e] [] [] (code k) g
  rw [← h3, ← h2]
  show _ = (chart e l)⁻¹ * chart e k * half (!e) g * ((chart e l)⁻¹ * chart e k)⁻¹
  group

/-- The paper's `p_k = q_k U_A`. -/
def room (e : Bool) (m k : ℕ) : brinTwoV := chart e k * mag e m

/-- **`p_l⁻¹ p_k D p_k⁻¹ p_l ⊆ A` for `k ≠ l`**, with the element of `A` given explicitly. -/
theorem room_conj (e : Bool) (m : ℕ) {k l : ℕ} (h : k ≠ l) (g : brinTwoV) :
    (room e m l)⁻¹ * (room e m k * half (!e) g * (room e m k)⁻¹) * room e m l =
      half e (behind (List.replicate m e)
        (inside [] (code k) (behind (List.replicate m (!e)) g))) := by
  rw [← mag_inv_conj, ← chart_conj e h, ← mag_conj_not, room, room]
  group

/-! ### Two switches which do not commute -/

/-- The exchange of `00` and `01` on tape one. -/
def switchA : brinTwoV := exch [false, false] [] [false, true] []

/-- The exchange of `01` and `10` on tape one. -/
def switchB : brinTwoV := exch [false, true] [] [true, false] []

theorem switchA_mul_self : switchA * switchA = 1 := exch_mul_self _ _ _ _

theorem switchB_mul_self : switchB * switchB = 1 := exch_mul_self _ _ _ _

/-- The two overlapping exchanges do not commute: `01` goes to `10` in one order and to `00` in the
other. -/
theorem switchA_mul_switchB_ne : switchA * switchB ≠ switchB * switchA := by
  intro h
  have h1 : ReplacesPrefixes (switchA * switchB).1 [false, true] [] [true, false] [] :=
    (exch_left (disjoint_of_decide [] [] (by decide))).comp
      (mapsRect_exch_of_disjoint (disjoint_of_decide [] [] (by decide))
        (disjoint_of_decide [] [] (by decide)))
  have h2 : ReplacesPrefixes (switchB * switchA).1 [false, true] [] [false, false] [] :=
    (exch_right (disjoint_of_decide [] [] (by decide))).comp
      (mapsRect_exch_of_disjoint (disjoint_of_decide [] [] (by decide))
        (disjoint_of_decide [] [] (by decide)))
  rw [h] at h1
  exact absurd (h1.unique h2).1 (by decide)

/-- The same inside a half. -/
theorem half_switch_ne (e : Bool) :
    half e switchA * half e switchB ≠ half e switchB * half e switchA := by
  rw [← map_mul, ← map_mul]
  exact fun h ↦ switchA_mul_switchB_ne (half_injective e h)

end

end Brin2vKazhdan
