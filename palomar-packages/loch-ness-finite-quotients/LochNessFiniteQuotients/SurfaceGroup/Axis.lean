/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.Moebius

/-!
# The axis of the `n`-th circle

`v n` is the product of the letters with numbers `-n, ..., n`, where the letter `0` is the parabolic
map. Its axis is the half circle `arc n 0`. The piece `arc n i` is the axis, moved back by the first
`i` letters.

Near the point `j - 1 / 2` between two neighbouring regions we write an end of a half circle as
`j - 1 / 2 + 1 / w`. The letter `j` lowers `w` by `2`, and by `4` if `j = 0`. So all ends are
explicit (`lft`, `rgt`), and the condition that the ends come back after `2 n + 1` letters is the
quadratic equation in `shift_spec`.

* `arc_inj`: the pieces `arc n 0, ..., arc n (2 n)` are disjoint.
* `axis_stabilizer`: if a product of letters carries a point of the axis to a point of the axis,
  then it is a power of `v n`. So all other translates of the axis are disjoint from it.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

open Set

noncomputable section

/-! ### Products over the integers -/

section Products

variable {G : Type*} [Group G] (e : ℤ → G)

def posProd : ℕ → G
  | 0 => 1
  | n + 1 => posProd n * e (Int.ofNat n)

def negProd : ℕ → G
  | 0 => 1
  | n + 1 => negProd n * (e (Int.negSucc n))⁻¹

/-- `intProd e k` is the product of `e 0, ..., e (k - 1)`, also for negative `k`. -/
def intProd : ℤ → G
  | Int.ofNat n => posProd e n
  | Int.negSucc n => negProd e (n + 1)

theorem intProd_zero : intProd e 0 = 1 := rfl

theorem intProd_succ (k : ℤ) : intProd e (k + 1) = intProd e k * e k := by
  rcases k with n | n
  · rfl
  · cases n with
    | zero =>
      change (1 : G) = 1 * (e (Int.negSucc 0))⁻¹ * e (Int.negSucc 0)
      rw [inv_mul_cancel_right]
    | succ n =>
      change negProd e (n + 1) =
        negProd e (n + 1) * (e (Int.negSucc (n + 1)))⁻¹ * e (Int.negSucc (n + 1))
      rw [inv_mul_cancel_right]

theorem intProd_inv (k : ℤ) : (intProd e k)⁻¹ = e k * (intProd e (k + 1))⁻¹ := by
  rw [intProd_succ, mul_inv_rev, mul_inv_cancel_left]

end Products

/-! ### Remainders -/

theorem emod_eq_add (k m : ℤ) : k = k % m + m * (k / m) := by
  rw [Int.emod_def]
  ring

theorem emod_of_eq {k m i t : ℤ} (h : k = i + m * t) (h0 : 0 ≤ i) (h1 : i < m) : k % m = i := by
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

/-! ### The ends -/

/-- How much the first `i` letters lower `w`. -/
def lev (n : ℕ) (i : ℤ) : ℝ := 2 * i + if (n : ℤ) < i then 2 else 0

theorem lev_low {n : ℕ} {i : ℤ} (h : i ≤ n) : lev n i = 2 * i := by
  unfold lev
  rw [ite_eq_right (not_lt.2 h), add_zero]

theorem lev_high {n : ℕ} {i : ℤ} (h : (n : ℤ) < i) : lev n i = 2 * i + 2 := by
  unfold lev
  rw [ite_eq_left h]

theorem lev_ge (n : ℕ) (i : ℤ) : 2 * (i : ℝ) ≤ lev n i := by
  rcases le_or_gt i (n : ℤ) with h | h
  · rw [lev_low h]
  · rw [lev_high h]
    linarith

theorem lev_succ {n : ℕ} {i : ℤ} (h : i ≠ n) : lev n (i + 1) = lev n i + 2 := by
  rcases le_or_gt i (n : ℤ) with h1 | h1
  · rw [lev_low h1, lev_low (by omega)]
    push_cast
    ring
  · rw [lev_high h1, lev_high (by omega)]
    push_cast
    ring

theorem lev_succ_self (n : ℕ) : lev n ((n : ℤ) + 1) = lev n n + 4 := by
  rw [lev_low le_rfl, lev_high (by omega)]
  push_cast
  ring

theorem lev_zero (n : ℕ) : lev n 0 = 0 := by
  rw [lev_low (by omega)]
  simp

theorem lev_last (n : ℕ) : lev n (2 * n + 1) = 4 * n + 4 := by
  rw [lev_high (by omega)]
  push_cast
  ring

theorem lev_le {n : ℕ} {i : ℤ} (h : i ≤ 2 * n) : lev n i ≤ 4 * n + 2 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (i : ℝ) ≤ 2 * n := by exact_mod_cast h
  rcases le_or_gt i (n : ℤ) with h2 | h2
  · rw [lev_low h2]
    linarith
  · rw [lev_high h2]
    linarith

theorem lev_le' {n : ℕ} {i : ℤ} (h : i + 1 ≤ 2 * n) : lev n i ≤ 4 * n := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (i : ℝ) + 1 ≤ 2 * n := by exact_mod_cast h
  rcases le_or_gt i (n : ℤ) with h2 | h2
  · rw [lev_low h2]
    linarith
  · rw [lev_high h2]
    linarith

/-- The value of `w` at the left end of the axis. -/
def shift (n : ℕ) : ℝ := 2 * n + 2 - √((2 * n + 2) ^ 2 - (4 * n + 4) / (2 * n + 1))

theorem shift_spec {n : ℕ} (hn : 1 ≤ n) : 0 < shift n ∧ shift n < 1 / 2 ∧
    shift n * (4 * n + 4 - shift n) * (2 * n + 1) = 4 * n + 4 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < 2 * n + 1 := by linarith
  have h3 : (4 * n + 4 : ℝ) / (2 * n + 1) < 2 * n + 7 / 4 := by
    rw [div_lt_iff₀ h2]
    nlinarith
  have h4 : (0 : ℝ) < (4 * n + 4) / (2 * n + 1) := div_pos (by linarith) h2
  have h5 : (0 : ℝ) ≤ (2 * n + 2) ^ 2 - (4 * n + 4) / (2 * n + 1) := by nlinarith
  have h6 := Real.sq_sqrt h5
  have h8 : (4 * n + 4 : ℝ) / (2 * n + 1) * (2 * n + 1) = 4 * n + 4 := div_mul_cancel₀ _ h2.ne'
  unfold shift
  refine ⟨?_, ?_, ?_⟩
  · have h9 : √((2 * n + 2 : ℝ) ^ 2 - (4 * n + 4) / (2 * n + 1)) < 2 * n + 2 :=
      (Real.sqrt_lt' (by linarith)).2 (by linarith)
    linarith
  · have h9 : 2 * n + 3 / 2 < √((2 * n + 2 : ℝ) ^ 2 - (4 * n + 4) / (2 * n + 1)) :=
      (Real.lt_sqrt (by linarith)).2 (by nlinarith)
    linarith
  · linear_combination (-(2 * (n : ℝ) + 1)) * h6 + h8

/-- One end of the `i`-th piece. It is the left end for `0 < i`. -/
def lft (n : ℕ) (i : ℤ) : ℝ := i - n - 1 / 2 + (shift n - lev n i)⁻¹

/-- The other end of the `i`-th piece. It is the right end for `0 < i`. -/
def rgt (n : ℕ) (i : ℤ) : ℝ := i - n - 1 / 2 + (4 * n + 4 - shift n - lev n i)⁻¹

/-- The `i`-th piece of the axis. -/
def arc (n : ℕ) (i : ℤ) : Set Plane := {z | side (lft n i) (rgt n i) z = 0}

theorem inv_lt_of_one_lt {w B : ℝ} (hw : 0 < w) (h : 1 < B * w) : w⁻¹ < B := by
  have h1 := mul_lt_mul_of_pos_right h (inv_pos.2 hw)
  rwa [one_mul, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one] at h1

theorem lft_bounds {n : ℕ} {i : ℤ} {B : ℝ} (hw : 0 < lev n i - shift n)
    (hB : 1 < B * (lev n i - shift n)) :
    (i : ℝ) - n - 1 / 2 - B < lft n i ∧ lft n i < i - n - 1 / 2 := by
  have e : (shift n - lev n i)⁻¹ = -(lev n i - shift n)⁻¹ := by rw [← inv_neg, neg_sub]
  have p := inv_pos.2 hw
  have b := inv_lt_of_one_lt hw hB
  unfold lft
  rw [e]
  constructor <;> linarith

theorem rgt_bounds {n : ℕ} {i : ℤ} {B : ℝ} (hw : 0 < 4 * n + 4 - shift n - lev n i)
    (hB : 1 < B * (4 * n + 4 - shift n - lev n i)) :
    (i : ℝ) - n - 1 / 2 < rgt n i ∧ rgt n i < i - n - 1 / 2 + B := by
  have p := inv_pos.2 hw
  have b := inv_lt_of_one_lt hw hB
  unfold rgt
  constructor <;> linarith

theorem lft_ne {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (h0 : 0 ≤ i) : shift n - lev n i ≠ 0 := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  intro h
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, lev_zero] at h
    linarith
  · have h2 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : (1 : ℤ) ≤ i)
    have h3 := lev_ge n i
    linarith

theorem rgt_ne {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (h1 : i ≤ 2 * n + 1) :
    4 * n + 4 - shift n - lev n i ≠ 0 := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  intro h
  rcases h1.eq_or_lt with h2 | h2
  · rw [h2, lev_last] at h
    linarith
  · have h3 := lev_le (n := n) (i := i) (by omega)
    linarith

/-- After all letters the ends come back. -/
theorem inv_add_inv {n : ℕ} (hn : 1 ≤ n) :
    (shift n)⁻¹ + (4 * n + 4 - shift n)⁻¹ = 2 * n + 1 := by
  obtain ⟨q0, q1, q2⟩ := shift_spec hn
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : shift n * (shift n)⁻¹ = 1 := mul_inv_cancel₀ q0.ne'
  have hr : (4 * n + 4 - shift n) * (4 * n + 4 - shift n)⁻¹ = 1 :=
    mul_inv_cancel₀ (by linarith : (0 : ℝ) < 4 * n + 4 - shift n).ne'
  generalize (shift n)⁻¹ = p at hp ⊢
  generalize (4 * (n : ℝ) + 4 - shift n)⁻¹ = r at hr ⊢
  linear_combination (2 * (n : ℝ) + 1) * ((4 * n + 4 - shift n) * r) * hp +
    (2 * (n : ℝ) + 1) * hr - p * hr - r * hp - p * r * q2

theorem lft_last {n : ℕ} (hn : 1 ≤ n) : lft n (2 * n + 1) = lft n 0 := by
  have h := inv_add_inv hn
  have e : (shift n - (4 * n + 4))⁻¹ = -(4 * n + 4 - shift n)⁻¹ := by rw [← inv_neg, neg_sub]
  unfold lft
  rw [lev_last, lev_zero, e, sub_zero]
  push_cast
  linarith

theorem rgt_last {n : ℕ} (hn : 1 ≤ n) : rgt n (2 * n + 1) = rgt n 0 := by
  have h := inv_add_inv hn
  have e : (4 * n + 4 - shift n - (4 * n + 4))⁻¹ = -(shift n)⁻¹ := by
    rw [← inv_neg]
    congr 1
    ring
  unfold rgt
  rw [lev_last, lev_zero, e, sub_zero]
  push_cast
  linarith

theorem arc_last {n : ℕ} (hn : 1 ≤ n) : arc n (2 * n + 1) = arc n 0 := by
  unfold arc
  rw [lft_last hn, rgt_last hn]

/-! ### One letter -/

/-- The letter with number `j`. -/
def lett (j : ℤ) : Letter := if h : j = 0 then .par else .turn j h

theorem lett_of_eq {j : ℤ} (h : j = 0) : lett j = .par := dite_eq_left h

theorem lett_of_ne {j : ℤ} (h : j ≠ 0) : lett j = .turn j h := dite_eq_right h

theorem turn_end {J w x x' : ℝ} (hw : w ≠ 0) (hw2 : w - 2 ≠ 0) (hx : x = J + 1 / 2 + (w - 2)⁻¹)
    (hx' : x' = J - 1 / 2 + w⁻¹) :
    x' * (2 * x + -2 * J) = 2 * J * x + (-2 * J ^ 2 - 1 / 2) ∧ 2 * x + -2 * J ≠ 0 := by
  have hp : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have hr : (w - 2) * (w - 2)⁻¹ = 1 := mul_inv_cancel₀ hw2
  generalize w⁻¹ = p at hp hx'
  generalize (w - 2)⁻¹ = r at hr hx
  subst hx hx'
  constructor
  · linear_combination r * hp - p * hr
  · intro h
    apply hw
    linear_combination (w - 2) * h - 2 * hr

theorem par_end {w x x' : ℝ} (hw : w ≠ 0) (hw4 : w - 4 ≠ 0) (hx : x = 1 / 2 + (w - 4)⁻¹)
    (hx' : x' = -1 / 2 + w⁻¹) :
    x' * (-4 * x + 1) = 1 * x + 0 ∧ -4 * x + 1 ≠ 0 := by
  have hp : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have hr : (w - 4) * (w - 4)⁻¹ = 1 := mul_inv_cancel₀ hw4
  generalize w⁻¹ = p at hp hx'
  generalize (w - 4)⁻¹ = r at hr hx
  subst hx hx'
  constructor
  · linear_combination p * hr - r * hp
  · intro h
    apply hw
    linear_combination (-(w - 4)) * h - 4 * hr

/-- The `i`-th letter carries the next piece to the `i`-th piece. -/
theorem arc_step {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ 2 * n) (y : Plane) :
    letterMap (lett (i - n)) y ∈ arc n i ↔ y ∈ arc n (i + 1) := by
  have l0 := lft_ne hn h0
  have l1 := lft_ne hn (i := i + 1) (by omega)
  have r0 := rgt_ne hn (i := i) (by omega)
  have r1 := rgt_ne hn (i := i + 1) (by omega)
  by_cases h : i = n
  · subst h
    rw [lett_of_eq (sub_self _)]
    rw [lev_succ_self] at l1 r1
    have e1 : lft n ((n : ℤ) + 1) = 1 / 2 + (shift n - lev n n - 4)⁻¹ := by
      unfold lft
      rw [lev_succ_self, ← sub_sub]
      push_cast
      ring
    have e2 : rgt n ((n : ℤ) + 1) = 1 / 2 + (4 * n + 4 - shift n - lev n n - 4)⁻¹ := by
      unfold rgt
      rw [lev_succ_self, ← sub_sub]
      push_cast
      ring
    have e3 : lft n (n : ℤ) = -1 / 2 + (shift n - lev n n)⁻¹ := by
      unfold lft
      push_cast
      ring
    have e4 : rgt n (n : ℤ) = -1 / 2 + (4 * n + 4 - shift n - lev n n)⁻¹ := by
      unfold rgt
      push_cast
      ring
    obtain ⟨a1, a2⟩ := par_end l0 (by rwa [← sub_sub] at l1) e1 e3
    obtain ⟨b1, b2⟩ := par_end r0 (by rwa [← sub_sub] at r1) e2 e4
    exact side_mob_eq_zero_iff _ a1 b1 a2 b2 y
  · have hj : i - n ≠ 0 := sub_ne_zero.2 h
    rw [lett_of_ne hj]
    rw [lev_succ h] at l1 r1
    have e1 : lft n (i + 1) = ((i - n : ℤ) : ℝ) + 1 / 2 + (shift n - lev n i - 2)⁻¹ := by
      unfold lft
      rw [lev_succ h, ← sub_sub]
      push_cast
      ring
    have e2 : rgt n (i + 1) = ((i - n : ℤ) : ℝ) + 1 / 2 +
        (4 * n + 4 - shift n - lev n i - 2)⁻¹ := by
      unfold rgt
      rw [lev_succ h, ← sub_sub]
      push_cast
      ring
    have e3 : lft n i = ((i - n : ℤ) : ℝ) - 1 / 2 + (shift n - lev n i)⁻¹ := by
      unfold lft
      push_cast
      ring
    have e4 : rgt n i = ((i - n : ℤ) : ℝ) - 1 / 2 + (4 * n + 4 - shift n - lev n i)⁻¹ := by
      unfold rgt
      push_cast
      ring
    obtain ⟨a1, a2⟩ := turn_end l0 (by rwa [← sub_sub] at l1) e1 e3
    obtain ⟨b1, b2⟩ := turn_end r0 (by rwa [← sub_sub] at r1) e2 e4
    exact side_mob_eq_zero_iff _ a1 b1 a2 b2 y

/-! ### Where the pieces lie -/

/-- The ends of the axis itself. -/
theorem axis_bounds {n : ℕ} (hn : 1 ≤ n) :
    -(n : ℝ) - 1 / 2 < rgt n 0 ∧ rgt n 0 < -(n : ℝ) - 1 / 2 + 1 / 7 ∧
      (n : ℝ) + 1 / 2 - 1 / 7 < lft n 0 ∧ lft n 0 < n + 1 / 2 := by
  obtain ⟨-, q1, -⟩ := shift_spec hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have r := rgt_bounds (n := n) (i := 0) (B := 1 / 7) (by rw [lev_zero]; linarith)
    (by rw [lev_zero]; linarith)
  have l := lft_bounds (n := n) (i := 2 * n + 1) (B := 1 / 7) (by rw [lev_last]; linarith)
    (by rw [lev_last]; linarith)
  rw [lft_last hn] at l
  push_cast at l r
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [r.1]
  · linarith [r.2]
  · linarith [l.1]
  · linarith [l.2]

theorem mem_axis_iff {n : ℕ} {z : Plane} : z ∈ arc n 0 ↔ side (rgt n 0) (lft n 0) z = 0 := by
  rw [side_comm]
  exact Iff.rfl

/-- The ends of the other pieces. -/
theorem piece_bounds {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * n) :
    (i : ℝ) - n - 1 / 2 - 2 / 3 < lft n i ∧ lft n i < i - n - 1 / 2 ∧
      (i : ℝ) - n - 1 / 2 < rgt n i ∧ rgt n i < i - n - 1 / 2 + 2 / 3 := by
  obtain ⟨-, q1, -⟩ := shift_spec hn
  have h3 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have h4 := lev_ge n i
  have h5 := lev_le h2
  have l := lft_bounds (n := n) (i := i) (B := 2 / 3) (by linarith) (by linarith)
  have r := rgt_bounds (n := n) (i := i) (B := 2 / 3) (by linarith) (by linarith)
  exact ⟨l.1, l.2, r.1, r.2⟩

/-- A region with a point of a piece belongs to the letter by which the piece leaves, or to the one
by which it came. -/
theorem letter_of_mem {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ 2 * n) {z : Plane}
    (hz : z ∈ arc n i) {l : Letter} (hl : side l.lo l.hi z ≤ 0) :
    l = lett (i - n) ∨ l = (lett (if i = 0 then (n : ℤ) else i - 1 - n)).inv := by
  obtain ⟨-, q1, -⟩ := shift_spec hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨u1, u2⟩ := side_bounds l.lo_le_hi hl
  rcases h0.eq_or_lt with hi | hi
  · subst hi
    rw [ite_eq_left rfl]
    obtain ⟨b1, b2, b3, b4⟩ := axis_bounds hn
    have hz' : side (rgt n 0) (lft n 0) z = 0 := mem_axis_iff.1 hz
    obtain ⟨u3, u4⟩ := side_bounds (by linarith) hz'.le
    have no : rgt n 0 < l.lo → l.hi < lft n 0 → False := fun h3 h4 =>
      absurd hz' (side_neg_of_nested h3 l.lo_le_hi h4 hl).ne
    cases l with
    | turn m hm =>
      simp only [Letter.lo, Letter.hi] at u1 u2 no
      have m1 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < n + 1)
      have m2 : -(n : ℤ) - 1 < m := by exact_mod_cast (by linarith : -(n : ℝ) - 1 < m)
      by_cases m3 : m = n
      · right
        rw [lett_of_ne (m3 ▸ hm : (n : ℤ) ≠ 0)]
        subst m3
        rfl
      by_cases m4 : m = 0 - n
      · left
        subst m4
        exact (lett_of_ne hm).symm
      · exfalso
        have m5 : m + 1 ≤ n := by omega
        have m6 : -(n : ℤ) + 1 ≤ m := by omega
        have m7 : (m : ℝ) + 1 ≤ n := by exact_mod_cast m5
        have m8 : -(n : ℝ) + 1 ≤ m := by exact_mod_cast m6
        exact no (by linarith) (by linarith)
    | par =>
      simp only [Letter.lo, Letter.hi] at no
      exact (no (by linarith) (by linarith)).elim
    | parInv =>
      simp only [Letter.lo, Letter.hi] at no
      exact (no (by linarith) (by linarith)).elim
  · have hi' : (1 : ℤ) ≤ i := by omega
    rw [ite_eq_right hi.ne']
    obtain ⟨b1, b2, b3, b4⟩ := piece_bounds hn hi' h1
    have hz' : side (lft n i) (rgt n i) z = 0 := hz
    obtain ⟨u3, u4⟩ := side_bounds (by linarith) hz'.le
    cases l with
    | turn m hm =>
      simp only [Letter.lo, Letter.hi] at u1 u2
      have m1 : m < i - n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < i - n + 1)
      have m2 : i - n - 2 < m := by exact_mod_cast (by linarith : (i : ℝ) - n - 2 < m)
      by_cases m3 : m = i - n
      · left
        subst m3
        exact (lett_of_ne hm).symm
      · right
        have m4 : m = i - 1 - n := by omega
        subst m4
        rw [lett_of_ne hm]
        rfl
    | par =>
      simp only [Letter.lo, Letter.hi] at u1 u2
      have m1 : i < n + 2 := by exact_mod_cast (by linarith : (i : ℝ) < n + 2)
      have m2 : (n : ℤ) - 1 < i := by exact_mod_cast (by linarith : (n : ℝ) - 1 < i)
      by_cases m3 : i = n
      · left
        rw [lett_of_eq (by omega)]
      · exfalso
        have m4 : i = n + 1 := by omega
        have m5 : (i : ℝ) = n + 1 := by exact_mod_cast m4
        have m6 := lev_ge n i
        have m7 := lft_bounds (n := n) (i := i) (B := 1 / 2) (by linarith) (by linarith)
        linarith [m7.1]
    | parInv =>
      simp only [Letter.lo, Letter.hi] at u1 u2
      have m1 : i < n + 2 := by exact_mod_cast (by linarith : (i : ℝ) < n + 2)
      have m2 : (n : ℤ) - 1 < i := by exact_mod_cast (by linarith : (n : ℝ) - 1 < i)
      by_cases m3 : i = n
      · exfalso
        have m5 : (i : ℝ) = n := by exact_mod_cast m3
        have m6 := lev_low (n := n) (i := i) m3.le
        have m7 := rgt_bounds (n := n) (i := i) (B := 1 / 2) (by linarith) (by linarith)
        linarith [m7.2]
      · right
        rw [lett_of_eq (by omega)]
        rfl

theorem arc_disjoint {n : ℕ} (hn : 1 ≤ n) {i j : ℤ} (h0 : 0 ≤ i) (hij : i < j) (h1 : j ≤ 2 * n)
    {z : Plane} (hi : z ∈ arc n i) (hj : z ∈ arc n j) : False := by
  obtain ⟨-, q1, -⟩ := shift_spec hn
  obtain ⟨c1, c2, c3, c4⟩ := piece_bounds hn (by omega) h1
  have hj' : side (lft n j) (rgt n j) z = 0 := hj
  have h2 : (j : ℝ) ≤ 2 * n := by exact_mod_cast h1
  rcases h0.eq_or_lt with h | h
  · subst h
    obtain ⟨-, b2, b3, -⟩ := axis_bounds hn
    have h3 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : (1 : ℤ) ≤ j)
    have h4 := side_neg_of_nested (x := rgt n 0) (y := lft n 0) (by linarith) (by linarith)
      (by linarith) hj'.le
    exact h4.ne (mem_axis_iff.1 hi)
  · have hi' : side (lft n i) (rgt n i) z = 0 := hi
    obtain ⟨-, b2, b3, -⟩ := piece_bounds hn (i := i) (by omega) (by omega)
    have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : i + 1 ≤ j)
    have h4 : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : (2 : ℤ) ≤ j)
    have h5 := lev_ge n j
    have h6 := lev_le' (n := n) (i := i) (by omega)
    have l := lft_bounds (n := n) (i := j) (B := 1 / 3) (by linarith) (by linarith)
    have r := rgt_bounds (n := n) (i := i) (B := 1 / 3) (by linarith) (by linarith)
    have u := (side_bounds (by linarith) hi'.le).2
    have v := (side_bounds (by linarith) hj'.le).1
    linarith [l.1, r.2]

/-- Different pieces are disjoint. -/
theorem arc_inj {n : ℕ} (hn : 1 ≤ n) {i j : ℤ} (i0 : 0 ≤ i) (i1 : i ≤ 2 * n) (j0 : 0 ≤ j)
    (j1 : j ≤ 2 * n) {z : Plane} (hi : z ∈ arc n i) (hj : z ∈ arc n j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (arc_disjoint hn i0 h j1 hi hj).elim
  · exact h
  · exact (arc_disjoint hn j0 h i1 hj hi).elim

/-! ### The track of the axis -/

/-- The letters along the axis, with period `2 n + 1`. -/
def along (n : ℕ) (k : ℤ) : Letter := lett (k % (2 * n + 1) - n)

/-- The products of these letters. -/
def prods (n : ℕ) : ℤ → (Plane ≃ₜ Plane) := intProd fun k => letterMap (along n k)

theorem period_pos (n : ℕ) : (0 : ℤ) < 2 * n + 1 := by omega

theorem arc_next {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (y : Plane) :
    letterMap (along n k) y ∈ arc n (k % (2 * n + 1)) ↔ y ∈ arc n ((k + 1) % (2 * n + 1)) := by
  have h0 := Int.emod_nonneg k (period_pos n).ne'
  have h1 : k % (2 * n + 1) ≤ 2 * n := Int.lt_add_one_iff.1 (Int.emod_lt_of_pos k (period_pos n))
  have hk := emod_eq_add k (2 * n + 1)
  have h2 := arc_step hn h0 h1 y
  by_cases h : k % (2 * n + 1) = 2 * n
  · have h3 : (k + 1) % (2 * n + 1) = 0 :=
      emod_of_eq (t := k / (2 * n + 1) + 1) (by linear_combination hk + h) le_rfl (period_pos n)
    have h4 : arc n (k % (2 * n + 1) + 1) = arc n 0 := by rw [h, arc_last hn]
    rw [h3, ← h4]
    exact h2
  · have h3 : (k + 1) % (2 * n + 1) = k % (2 * n + 1) + 1 :=
      emod_of_eq (t := k / (2 * n + 1)) (by linear_combination hk) (by linarith)
        (by linarith [lt_of_le_of_ne h1 h])
    rw [h3]
    exact h2

/-- The products carry the axis back to its pieces. -/
theorem prods_smul_mem {n : ℕ} (hn : 1 ≤ n) {z : Plane} (hz : z ∈ arc n 0) (k : ℤ) :
    (prods n k)⁻¹ • z ∈ arc n (k % (2 * n + 1)) := by
  have key : ∀ k : ℤ, (prods n k)⁻¹ • z ∈ arc n (k % (2 * n + 1)) ↔
      (prods n (k + 1))⁻¹ • z ∈ arc n ((k + 1) % (2 * n + 1)) := by
    intro k
    have e : (prods n k)⁻¹ • z = letterMap (along n k) ((prods n (k + 1))⁻¹ • z) := by
      have h := intProd_inv (fun k => letterMap (along n k)) k
      change (prods n k)⁻¹ = letterMap (along n k) * (prods n (k + 1))⁻¹ at h
      rw [h, mul_smul]
      rfl
    rw [e]
    exact arc_next hn k _
  induction k using Int.induction_on with
  | zero =>
    have h : prods n 0 = 1 := intProd_zero _
    rw [h, inv_one, one_smul, Int.zero_emod]
    exact hz
  | succ k ih => exact (key k).1 ih
  | pred k ih =>
    refine (key (-(k : ℤ) - 1)).2 ?_
    rw [sub_add_cancel]
    exact ih

theorem along_pred (n : ℕ) (k : ℤ) : (k - 1) % (2 * n + 1) - n =
    if k % (2 * n + 1) = 0 then (n : ℤ) else k % (2 * n + 1) - 1 - n := by
  have h0 := Int.emod_nonneg k (period_pos n).ne'
  have h1 := Int.emod_lt_of_pos k (period_pos n)
  have hk := emod_eq_add k (2 * n + 1)
  by_cases h : k % (2 * n + 1) = 0
  · rw [ite_eq_left h]
    have h3 : (k - 1) % (2 * n + 1) = 2 * n :=
      emod_of_eq (t := k / (2 * n + 1) - 1) (by linear_combination hk + h) (by omega) (by omega)
    rw [h3]
    ring
  · rw [ite_eq_right h]
    have h2 : 0 < k % (2 * n + 1) := lt_of_le_of_ne h0 (Ne.symm h)
    have h3 : (k - 1) % (2 * n + 1) = k % (2 * n + 1) - 1 :=
      emod_of_eq (t := k / (2 * n + 1)) (by linear_combination hk) (Int.le_sub_one_of_lt h2)
        (by linarith)
    rw [h3]

/-- The axis as a track. -/
def axisTrack (n : ℕ) (hn : 1 ≤ n) : Track letters where
  A := arc n 0
  e := along n
  c := prods n
  zero := intProd_zero _
  succ k := intProd_succ _ k
  away k i h1 h2 x hx hmem := by
    have h0 := Int.emod_nonneg k (period_pos n).ne'
    have h3 : k % (2 * n + 1) ≤ 2 * n :=
      Int.lt_add_one_iff.1 (Int.emod_lt_of_pos k (period_pos n))
    rcases letter_of_mem hn h0 h3 (prods_smul_mem hn hx k) hmem with h | h
    · exact h1 h
    · rw [← along_pred n k] at h
      exact h2 h

/-- The element whose axis is `arc n 0`: the product of the letters with numbers `-n, ..., n`. -/
def axisElt (n : ℕ) : Plane ≃ₜ Plane := prods n (2 * n + 1)

/-- **Translates of the axis.** A product of letters that carries a point of the axis to a point of
the axis is a power of `axisElt n`. -/
theorem axis_stabilizer {n : ℕ} (hn : 1 ≤ n) {γ : Plane ≃ₜ Plane}
    (hγ : γ ∈ Subgroup.closure (range letterMap)) {x y : Plane} (hx : x ∈ arc n 0)
    (hy : y ∈ arc n 0) (hxy : γ x = y) : ∃ t : ℤ, γ = axisElt n ^ t := by
  refine (axisTrack n hn).eq_zpow_of_smul_eq (m := 2 * n + 1) (fun k => ?_)
    (fun k l x hx y hy h => ?_)
    hγ hx hy hxy
  · change lett ((k + (2 * n + 1)) % (2 * n + 1) - n) = lett (k % (2 * n + 1) - n)
    have h := Int.add_mul_emod_self_left k (2 * n + 1) 1
    rw [mul_one] at h
    rw [h]
  · have h1 := prods_smul_mem hn hx k
    have h2 := prods_smul_mem hn hy l
    have h' : (prods n k)⁻¹ • x = (prods n l)⁻¹ • y := h
    rw [h'] at h1
    have h3 := arc_inj hn (Int.emod_nonneg k (period_pos n).ne')
      (Int.lt_add_one_iff.1 (Int.emod_lt_of_pos k (period_pos n)))
      (Int.emod_nonneg l (period_pos n).ne')
      (Int.lt_add_one_iff.1 (Int.emod_lt_of_pos l (period_pos n))) h1 h2
    exact Int.ModEq.dvd h3

end

theorem lev_le_add (n : ℕ) (i : ℤ) : lev n i ≤ 2 * i + 2 := by
  rcases le_or_gt i (n : ℤ) with h | h
  · rw [lev_low h]
    linarith
  · rw [lev_high h]

end LochNessFiniteQuotients.PingPong
