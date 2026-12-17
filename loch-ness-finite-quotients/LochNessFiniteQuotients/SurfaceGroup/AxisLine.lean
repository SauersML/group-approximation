/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.Axis
public import LochNessFiniteQuotients.SurfaceGroup.AxisChart
public import LochNessFiniteQuotients.SurfaceGroup.EvenWords

/-!
# The axis as a line for the group of the surface

`surfaceGroup` is the group of all products of an even number of letters. The quotient of the
half-plane by it is the Loch Ness monster surface without a point (`Covering/Punctured.lean`). For
`1 ≤ n` the element `circleElt n = axisElt n * axisElt n` belongs to a simple closed curve on the
surface:

* `exists_axis_chart`: there is a homeomorphism from the half-plane to `ℝ × ℝ` that turns
  `circleElt n` into the translation by `(1, 0)` and its axis into `ℝ × 0`.
* `axis_disjoint`: an element of `surfaceGroup` that is not a power of `circleElt n` carries the
  axis to a half circle disjoint from it.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

noncomputable section

/-! ### The factors of one letter -/

/-- The distance of the end `lft n i` to the point `i - n - 1 / 2`, inverted. -/
def wl (n : ℕ) (i : ℤ) : ℝ := shift n - lev n i

/-- The distance of the end `rgt n i` to the point `i - n - 1 / 2`, inverted. -/
def wr (n : ℕ) (i : ℤ) : ℝ := 4 * n + 4 - shift n - lev n i

theorem turn_val {J w w' x x' : ℝ} (hw : w ≠ 0) (hw' : w' ≠ 0) (e : w' = w - 2)
    (hx : x = J + 1 / 2 + w'⁻¹) (hx' : x' = J - 1 / 2 + w⁻¹) :
    x' * (2 * x + -2 * J) = 2 * J * x + (-2 * J ^ 2 - 1 / 2) ∧ 2 * x + -2 * J = 1 * (w / w') := by
  have hr : w' * w'⁻¹ = 1 := mul_inv_cancel₀ hw'
  constructor
  · subst e
    exact (turn_end hw hw' hx hx').1
  · rw [one_mul, eq_div_iff hw', hx]
    linear_combination 2 * hr + e

theorem par_val {w w' x x' : ℝ} (hw : w ≠ 0) (hw' : w' ≠ 0) (e : w' = w - 4)
    (hx : x = 1 / 2 + w'⁻¹) (hx' : x' = -1 / 2 + w⁻¹) :
    x' * (-4 * x + 1) = 1 * x + 0 ∧ -4 * x + 1 = -1 * (w / w') := by
  have hr : w' * w'⁻¹ = 1 := mul_inv_cancel₀ hw'
  constructor
  · subst e
    exact (par_end hw hw' hx hx').1
  · rw [← mul_div_assoc, eq_div_iff hw', hx]
    linear_combination (-4) * hr - e

/-- The sign of the `i`-th letter: `-1` for the parabolic one. -/
def sgn (n : ℕ) (i : ℤ) : ℝ := if i = n then -1 else 1

theorem letter_moves {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ 2 * n) :
    Moves (letterMap (lett (i - n))) (lft n (i + 1)) (rgt n (i + 1)) (lft n i) (rgt n i)
      (sgn n i * (wl n i / wl n (i + 1))) (sgn n i * (wr n i / wr n (i + 1))) := by
  have l0 : wl n i ≠ 0 := lft_ne hn h0
  have l1 : wl n (i + 1) ≠ 0 := lft_ne hn (by omega)
  have r0 : wr n i ≠ 0 := rgt_ne hn (by omega)
  have r1 : wr n (i + 1) ≠ 0 := rgt_ne hn (by omega)
  have e1 : lft n (i + 1) = ((i - n : ℤ) : ℝ) + 1 / 2 + (wl n (i + 1))⁻¹ := by
    unfold lft wl
    push_cast
    ring
  have e2 : rgt n (i + 1) = ((i - n : ℤ) : ℝ) + 1 / 2 + (wr n (i + 1))⁻¹ := by
    unfold rgt wr
    push_cast
    ring
  have e3 : lft n i = ((i - n : ℤ) : ℝ) - 1 / 2 + (wl n i)⁻¹ := by
    unfold lft wl
    push_cast
    ring
  have e4 : rgt n i = ((i - n : ℤ) : ℝ) - 1 / 2 + (wr n i)⁻¹ := by
    unfold rgt wr
    push_cast
    ring
  by_cases h : i = n
  · have hj : i - n = 0 := sub_eq_zero.2 h
    have w1 : wl n (i + 1) = wl n i - 4 := by
      unfold wl
      rw [h, lev_succ_self]
      ring
    have w2 : wr n (i + 1) = wr n i - 4 := by
      unfold wr
      rw [h, lev_succ_self]
      ring
    rw [hj, Int.cast_zero, zero_add] at e1 e2
    rw [hj, Int.cast_zero] at e3 e4
    have e3' : lft n i = -1 / 2 + (wl n i)⁻¹ := e3.trans (by ring)
    have e4' : rgt n i = -1 / 2 + (wr n i)⁻¹ := e4.trans (by ring)
    obtain ⟨a1, a2⟩ := par_val l0 l1 w1 e1 e3'
    obtain ⟨b1, b2⟩ := par_val r0 r1 w2 e2 e4'
    have m := Moves.of_mob (a := 1) (b := 0) (c := -4) (d := 1) (by norm_num) a1 b1
    rw [a2, b2] at m
    have hs : sgn n i = -1 := ite_eq_left h
    rw [lett_of_eq hj, hs]
    exact m
  · have hj : i - n ≠ 0 := sub_ne_zero.2 h
    have w1 : wl n (i + 1) = wl n i - 2 := by
      unfold wl
      rw [lev_succ h]
      ring
    have w2 : wr n (i + 1) = wr n i - 2 := by
      unfold wr
      rw [lev_succ h]
      ring
    obtain ⟨a1, a2⟩ := turn_val l0 l1 w1 e1 e3
    obtain ⟨b1, b2⟩ := turn_val r0 r1 w2 e2 e4
    have m := Moves.of_mob (a := 2 * ((i - n : ℤ) : ℝ)) (b := -2 * ((i - n : ℤ) : ℝ) ^ 2 - 1 / 2)
      (c := 2) (d := -2 * ((i - n : ℤ) : ℝ)) (by ring) a1 b1
    rw [a2, b2] at m
    have hs : sgn n i = 1 := ite_eq_right h
    rw [lett_of_ne hj, hs]
    exact m

/-! ### The factors of the whole word -/

/-- The sign of the first `i` letters. -/
def sgs (n : ℕ) (i : ℤ) : ℝ := if (n : ℤ) < i then -1 else 1

theorem sgs_succ (n : ℕ) (i : ℤ) : sgs n (i + 1) = sgs n i * sgn n i := by
  unfold sgs sgn
  rcases lt_trichotomy i (n : ℤ) with h | h | h
  · rw [ite_eq_right (by omega : ¬ (n : ℤ) < i + 1), ite_eq_right (by omega : ¬ (n : ℤ) < i),
    ite_eq_right h.ne,
      mul_one]
  · rw [ite_eq_left (by omega : (n : ℤ) < i + 1), ite_eq_right (by omega : ¬ (n : ℤ) < i),
    ite_eq_left h, one_mul]
  · rw [ite_eq_left (by omega : (n : ℤ) < i + 1), ite_eq_left h, ite_eq_right h.ne', mul_one]

theorem factor_mul {s s' a b c : ℝ} (hb : b ≠ 0) :
    s * (a / b) * (s' * (b / c)) = s * s' * (a / c) := by
  have e : a / b * (b / c) = a / c := by
    rw [div_mul_div_comm, mul_comm b c, mul_div_mul_right _ _ hb]
  rw [← e]
  ring

theorem prods_succ {n : ℕ} {k : ℕ} (h : (k : ℤ) ≤ 2 * n) :
    prods n ((k : ℤ) + 1) = prods n k * letterMap (lett (k - n)) := by
  have e : (k : ℤ) % (2 * n + 1) = k := Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ k) (by omega)
  have e1 : along n k = lett (k - n) := by
    unfold along
    rw [e]
  have e2 : prods n ((k : ℤ) + 1) = prods n k * letterMap (along n k) := intProd_succ _ _
  rw [e2, e1]

theorem prods_moves {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : (k : ℤ) ≤ 2 * n + 1) :
    Moves (prods n k) (lft n k) (rgt n k) (lft n 0) (rgt n 0)
      (sgs n k * (wl n 0 / wl n k)) (sgs n k * (wr n 0 / wr n k)) := by
  induction k with
  | zero =>
    have l0 : wl n 0 ≠ 0 := lft_ne hn le_rfl
    have r0 : wr n 0 ≠ 0 := rgt_ne hn (by omega)
    have hs : sgs n 0 = 1 := ite_eq_right (by omega)
    have h1 : prods n 0 = 1 := intProd_zero _
    rw [Nat.cast_zero, hs, h1, div_self l0, div_self r0, mul_one]
    exact Moves.one _ _
  | succ k ih =>
    have hk' : (k : ℤ) ≤ 2 * n := by omega
    have l0 : wl n k ≠ 0 := lft_ne hn (by omega : (0 : ℤ) ≤ k)
    have r0 : wr n k ≠ 0 := rgt_ne hn (by omega)
    have h := (ih (by omega)).comp (letter_moves hn (by omega : (0 : ℤ) ≤ k) hk')
    rw [factor_mul l0, factor_mul r0, ← sgs_succ, ← prods_succ hk'] at h
    rw [Nat.cast_succ]
    exact h

/-- The element `axisElt n` fixes both ends of the axis, and its factors there are inverse. -/
theorem axisElt_moves {n : ℕ} (hn : 1 ≤ n) :
    Moves (axisElt n) (rgt n 0) (lft n 0) (rgt n 0) (lft n 0)
      ((4 * n + 4 - shift n) / shift n) (shift n / (4 * n + 4 - shift n)) := by
  have h := prods_moves hn (2 * n + 1) (by omega)
  have e : ((2 * n + 1 : ℕ) : ℤ) = 2 * n + 1 := by omega
  have hs : sgs n (2 * n + 1) = -1 := ite_eq_left (by omega)
  have w0 : wl n 0 = shift n := by
    unfold wl
    rw [lev_zero, sub_zero]
  have w1 : wl n (2 * n + 1) = -(4 * n + 4 - shift n) := by
    unfold wl
    rw [lev_last]
    ring
  have v0 : wr n 0 = 4 * n + 4 - shift n := by
    unfold wr
    rw [lev_zero, sub_zero]
  have v1 : wr n (2 * n + 1) = -shift n := by
    unfold wr
    rw [lev_last]
    ring
  rw [e, hs, w0, w1, v0, v1, lft_last hn, rgt_last hn, div_neg, div_neg, neg_one_mul, neg_one_mul,
    neg_neg, neg_neg] at h
  exact h.swap

/-- The element that belongs to the `n`-th circle. -/
def circleElt (n : ℕ) : Plane ≃ₜ Plane := axisElt n * axisElt n

/-- **The chart of the axis.** -/
theorem exists_axis_chart {n : ℕ} (hn : 1 ≤ n) : ∃ (χ : Plane ≃ₜ ℝ × ℝ) (k : ℝ), k < 0 ∧
    (∀ z, χ (circleElt n z) = ((χ z).1 + 1, (χ z).2)) ∧
      ∀ z, (χ z).2 = k * (side (rgt n 0) (lft n 0) z / z.1.2) := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have p0 : 0 < 4 * n + 4 - shift n := by linarith
  obtain ⟨-, b2, b3, -⟩ := axis_bounds hn
  have h1 : (4 * n + 4 - shift n) / shift n * (shift n / (4 * n + 4 - shift n)) = 1 := by
    rw [div_mul_div_comm, mul_comm (shift n), div_self (mul_pos p0 q0).ne']
  have h2 : 1 < (4 * n + 4 - shift n) / shift n := (one_lt_div q0).2 (by linarith)
  have h3 : shift n / (4 * n + 4 - shift n) < 1 := (div_lt_one p0).2 (by linarith)
  have h4 : 0 < shift n / (4 * n + 4 - shift n) := div_pos q0 p0
  obtain ⟨m1, m2, m3⟩ := (axisElt_moves hn).sq h1 (mul_self_lt_mul_self h4.le (h3.trans h2)).ne'
  exact m1.exists_chart m2 m3 (by linarith)

/-! ### The group of the surface -/

/-- All products of an even number of letters. -/
def surfaceGroup : Subgroup (Plane ≃ₜ Plane) := evenGroup letters

/-- The point `i` of the half-plane lies outside all regions. -/
def outerPoint : Plane := ⟨(0, 1), one_pos⟩

theorem outerPoint_not_mem (i : Letter) : outerPoint ∉ letters.H i := by
  have h : (0 : ℝ) < (0 - i.lo) * (0 - i.hi) + 1 ^ 2 := by
    cases i with
    | turn j _ =>
      simp only [Letter.lo, Letter.hi]
      nlinarith [sq_nonneg (j : ℝ)]
    | par =>
      simp only [Letter.lo, Letter.hi]
      norm_num
    | parInv =>
      simp only [Letter.lo, Letter.hi]
      norm_num
  intro h1
  have h2 : (0 - i.lo) * (0 - i.hi) + (1 : ℝ) ^ 2 ≤ 0 := h1
  exact absurd h (not_lt.2 h2)

theorem prods_word (n k : ℕ) : Word letters k (prods n k) := by
  induction k with
  | zero =>
    have h : prods n 0 = 1 := intProd_zero _
    rw [Nat.cast_zero, h]
    exact Word.nil
  | succ k ih =>
    have h : prods n ((k : ℤ) + 1) = prods n k * letterMap (along n k) := intProd_succ _ _
    rw [Nat.cast_succ, h]
    exact ih.mul (word_letter letters (along n k))

theorem axisElt_word (n : ℕ) : Word letters (2 * n + 1) (axisElt n) := by
  have h := prods_word n (2 * n + 1)
  have e : ((2 * n + 1 : ℕ) : ℤ) = 2 * n + 1 := by omega
  rw [e] at h
  exact h

theorem circleElt_mem (n : ℕ) : circleElt n ∈ surfaceGroup := (axisElt_word n).mul_self_mem

/-- **The other translates of the axis are disjoint from it.** -/
theorem axis_disjoint {n : ℕ} (hn : 1 ≤ n) {γ : Plane ≃ₜ Plane} (hγ : γ ∈ surfaceGroup)
    (h : γ ∉ Subgroup.zpowers (circleElt n)) {z : Plane} (hz : z ∈ arc n 0) : γ z ∉ arc n 0 := by
  intro hz'
  obtain ⟨t, rfl⟩ := axis_stabilizer hn (evenGroup_le (L := letters) hγ) hz hz' rfl
  have ho : ¬ Even (2 * n + 1) := by
    rintro ⟨r, hr⟩
    omega
  obtain ⟨s, hs⟩ := (axisElt_word n).exists_zpow_of_mem outerPoint_not_mem ho hγ
  exact h ⟨s, hs.symm⟩

end

end LochNessFiniteQuotients.PingPong
