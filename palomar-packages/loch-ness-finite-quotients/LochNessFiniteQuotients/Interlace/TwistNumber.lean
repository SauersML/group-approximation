/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Crossing axes and the twist number, by 2 × 2 matrices

For two real matrices `X`, `Z` of determinant one let `Cross X Z` mean `0 < det (X * Z - Z * X)`.
For hyperbolic matrices this says that the two axes in the upper half-plane cross. The twist number
`twistNo X Z W` is the number of integers `i` for which `X ^ i * Z * X ^ (-i)` crosses `W`.

Everything here follows from one picture. If `X` is diagonal with quotient `K = l ^ 2` of the
eigenvalues, a matrix `Z` that crosses `X` has one negative fixed point `-lf Z` and one positive
fixed point `rt Z`, conjugation by `X` multiplies both by `K`, and `Z` crosses `W` if and only if
`lf Z - lf W` and `rt Z - rt W` have different signs. So with `A = log lf / log K` and
`B = log rt / log K` the twist number is the number of integers strictly between `A W - A Z` and
`B W - B Z`.

* `twistNo_triangle`: the triangle inequality with error 1.
* `twistNo_comm`: the twist number is symmetric.
* `twistNo_le_one`: the inequality of Behrstock, for an `X` whose translates do not cross.
* `trace_le_of_five_le`: if the twist number is at least 5, and `det (X * Z - Z * X)` and
  `det (X * W - W * X)` are at least 1, then `tr X ^ 2` is at most `tr Z ^ 2` or `tr W ^ 2`. This is
  used for integral matrices, where a positive determinant is at least 1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients.Interlace

open Matrix

/-! ### Integers between two real numbers -/

/-- The integers strictly between `a` and `b`, in either order. -/
def between (a b : ℝ) : Set ℤ := {i | ((i : ℝ) - a) * ((i : ℝ) - b) < 0}

theorem mem_between {a b : ℝ} {i : ℤ} : i ∈ between a b ↔ ((i : ℝ) - a) * ((i : ℝ) - b) < 0 :=
  Iff.rfl

theorem between_comm (a b : ℝ) : between a b = between b a := by
  ext i
  rw [mem_between, mem_between, mul_comm]

theorem between_eq {a b : ℝ} (h : a ≤ b) : between a b = ↑(Finset.Ioo ⌊a⌋ ⌈b⌉) := by
  ext i
  rw [Finset.coe_Ioo, Set.mem_Ioo, Int.floor_lt, Int.lt_ceil, mem_between, mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, by linarith⟩
    · exact absurd h (not_le.2 (by linarith))
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨by linarith, by linarith⟩

theorem ncard_between_of_le {a b : ℝ} (h : a ≤ b) :
    (between a b).ncard = (⌈b⌉ - ⌊a⌋ - 1).toNat := by
  rw [between_eq h, Set.ncard_coe_finset, Int.card_Ioo]

theorem ncard_between_le {a b : ℝ} {m : ℤ} {n : ℕ} (h1 : (m : ℝ) ≤ a) (h2 : (m : ℝ) ≤ b)
    (h3 : a ≤ m + n + 1) (h4 : b ≤ m + n + 1) : (between a b).ncard ≤ n := by
  have key : ∀ {x y : ℝ}, x ≤ y → (m : ℝ) ≤ x → y ≤ m + n + 1 → (between x y).ncard ≤ n := by
    intro x y hxy hx hy
    have h5 : m ≤ ⌊x⌋ := Int.le_floor.2 hx
    have h6 : ⌈y⌉ ≤ m + n + 1 := Int.ceil_le.2 (by push_cast; exact hy)
    rw [ncard_between_of_le hxy]
    omega
  rcases le_total a b with h | h
  · exact key h h1 h4
  · rw [between_comm]
    exact key h h2 h3

theorem exists_floor (a b : ℝ) : ∃ m : ℤ, (m : ℝ) ≤ a ∧ (m : ℝ) ≤ b ∧
    a ≤ m + (between a b).ncard + 1 ∧ b ≤ m + (between a b).ncard + 1 := by
  have key : ∀ {x y : ℝ}, x ≤ y → ∃ m : ℤ, (m : ℝ) ≤ x ∧ y ≤ m + (between x y).ncard + 1 := by
    intro x y hxy
    refine ⟨⌊x⌋, Int.floor_le x, ?_⟩
    have h1 : ⌈y⌉ ≤ ⌊x⌋ + ((between x y).ncard : ℤ) + 1 := by
      rw [ncard_between_of_le hxy]
      omega
    have h2 : (⌈y⌉ : ℝ) ≤ ⌊x⌋ + ((between x y).ncard : ℝ) + 1 := by exact_mod_cast h1
    exact (Int.le_ceil y).trans h2
  rcases le_total a b with h | h
  · obtain ⟨m, h1, h2⟩ := key h
    exact ⟨m, h1, h1.trans h, h.trans h2, h2⟩
  · obtain ⟨m, h1, h2⟩ := key h
    rw [between_comm] at h2
    exact ⟨m, h1.trans h, h1, h2, h.trans h2⟩

theorem ncard_between_add (a a' b b' : ℝ) : (between (a + a') (b + b')).ncard ≤
    (between a b).ncard + (between a' b').ncard + 1 := by
  obtain ⟨m, h1, h2, h3, h4⟩ := exists_floor a b
  obtain ⟨m', h1', h2', h3', h4'⟩ := exists_floor a' b'
  refine ncard_between_le (m := m + m') ?_ ?_ ?_ ?_ <;> push_cast <;> linarith

theorem ncard_between_neg_le (a b : ℝ) : (between (-a) (-b)).ncard ≤ (between a b).ncard := by
  obtain ⟨m, h1, h2, h3, h4⟩ := exists_floor a b
  refine ncard_between_le (m := -(m + (between a b).ncard + 1)) ?_ ?_ ?_ ?_ <;> push_cast <;>
    linarith

theorem ncard_between_neg (a b : ℝ) : (between (-a) (-b)).ncard = (between a b).ncard := by
  refine le_antisymm (ncard_between_neg_le a b) ?_
  have h := ncard_between_neg_le (-a) (-b)
  rwa [neg_neg, neg_neg] at h

theorem lt_of_ncard_between {a b : ℝ} {n : ℕ} (h : n + 1 ≤ (between a b).ncard) :
    (n : ℝ) < |b - a| := by
  have key : ∀ {x y : ℝ}, x ≤ y → n + 1 ≤ (between x y).ncard → (n : ℝ) < y - x := by
    intro x y hxy h1
    rw [ncard_between_of_le hxy] at h1
    have h2 : (n : ℤ) + 2 ≤ ⌈y⌉ - ⌊x⌋ := by omega
    have h3 : (n : ℝ) + 2 ≤ ⌈y⌉ - ⌊x⌋ := by exact_mod_cast h2
    linarith [Int.ceil_lt_add_one y, Int.lt_floor_add_one x]
  rcases le_total a b with h1 | h1
  · exact (key h1 h).trans_le (le_abs_self _)
  · rw [between_comm] at h
    rw [abs_sub_comm]
    exact (key h1 h).trans_le (le_abs_self _)

/-! ### The determinant of a commutator -/

/-- The determinant of `A * B - B * A`. -/
def comDet (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (A * B - B * A).det

theorem comDet_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    comDet A B = ((A 0 0 - A 1 1) * B 0 1 - (B 0 0 - B 1 1) * A 0 1) *
      ((A 0 0 - A 1 1) * B 1 0 - (B 0 0 - B 1 1) * A 1 0) -
        (A 0 1 * B 1 0 - B 0 1 * A 1 0) ^ 2 := by
  unfold comDet
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem comDet_comm (A B : Matrix (Fin 2) (Fin 2) ℝ) : comDet A B = comDet B A := by
  rw [comDet_eq, comDet_eq]
  ring

/-- The determinant in terms of the fixed points `-a`, `b` of `A` and `-c`, `d` of `B`. -/
theorem comDet_roots {A B : Matrix (Fin 2) (Fin 2) ℝ} {a b c d : ℝ}
    (h1 : A 0 1 = A 1 0 * (a * b)) (h2 : A 0 0 - A 1 1 = A 1 0 * (b - a))
    (h3 : B 0 1 = B 1 0 * (c * d)) (h4 : B 0 0 - B 1 1 = B 1 0 * (d - c)) :
    comDet A B =
      -((A 1 0 * B 1 0) ^ 2 * ((a + d) * (b + c)) * ((a - c) * (b - d))) := by
  rw [comDet_eq, h1, h2, h3, h4]
  ring

theorem comDet_conj (g : SpecialLinearGroup (Fin 2) ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    comDet (g.1 * A * (g⁻¹).1) (g.1 * B * (g⁻¹).1) = comDet A B := by
  have h1 : (g⁻¹).1 * g.1 = 1 := by
    have e := congrArg Subtype.val (inv_mul_cancel g)
    exact e
  have h2 : ∀ C D : Matrix (Fin 2) (Fin 2) ℝ,
      g.1 * C * (g⁻¹).1 * (g.1 * D * (g⁻¹).1) = g.1 * (C * D) * (g⁻¹).1 := by
    intro C D
    calc _ = g.1 * C * ((g⁻¹).1 * g.1) * D * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold comDet
  rw [h2, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.det_mul, Matrix.det_mul, g.2, (g⁻¹).2,
    one_mul, mul_one]

/-- The axes of `X` and `Z` cross. -/
def Cross (X Z : SpecialLinearGroup (Fin 2) ℝ) : Prop :=
  0 < comDet X.1 Z.1

theorem cross_comm {X Z : SpecialLinearGroup (Fin 2) ℝ} : Cross X Z ↔ Cross Z X := by
  unfold Cross
  rw [comDet_comm]

theorem comDet_mulAut (h X Z : SpecialLinearGroup (Fin 2) ℝ) :
    comDet (MulAut.conj h X).1 (MulAut.conj h Z).1 = comDet X.1 Z.1 := by
  rw [MulAut.conj_apply, MulAut.conj_apply]
  exact comDet_conj h X.1 Z.1

theorem cross_conj (h : SpecialLinearGroup (Fin 2) ℝ) {X Z : SpecialLinearGroup (Fin 2) ℝ} :
    Cross (MulAut.conj h X) (MulAut.conj h Z) ↔ Cross X Z := by
  unfold Cross
  rw [comDet_mulAut]

/-- The trace. -/
def tr (X : SpecialLinearGroup (Fin 2) ℝ) : ℝ := X.1 0 0 + X.1 1 1

theorem det_eq (X : SpecialLinearGroup (Fin 2) ℝ) :
    X.1 0 0 * X.1 1 1 - X.1 0 1 * X.1 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact X.2

theorem tr_conj (h X : SpecialLinearGroup (Fin 2) ℝ) : tr (MulAut.conj h X) = tr X := by
  have h1 : ∀ Y : SpecialLinearGroup (Fin 2) ℝ, tr Y = Matrix.trace Y.1 := fun Y =>
    (Matrix.trace_fin_two Y.1).symm
  have h2 : (h⁻¹).1 * h.1 = 1 := by
    have e := congrArg Subtype.val (inv_mul_cancel h)
    exact e
  rw [h1, h1, MulAut.conj_apply]
  change Matrix.trace (h.1 * X.1 * (h⁻¹).1) = _
  rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul]

/-- Only hyperbolic elements cross anything. -/
theorem Cross.four_lt {X Z : SpecialLinearGroup (Fin 2) ℝ} (h : Cross X Z) : 4 < tr X ^ 2 := by
  have h0 : 0 < comDet X.1 Z.1 := h
  rw [comDet_eq] at h0
  have hd := det_eq X
  have e1 : tr X ^ 2 - 4 = (X.1 0 0 - X.1 1 1) ^ 2 + 4 * (X.1 0 1 * X.1 1 0) := by
    unfold tr
    linear_combination 4 * hd
  by_contra hc
  have h1 : (X.1 0 0 - X.1 1 1) ^ 2 + 4 * (X.1 0 1 * X.1 1 0) ≤ 0 := by linarith [not_lt.1 hc]
  generalize X.1 0 0 - X.1 1 1 = u at h0 h1
  generalize Z.1 0 0 - Z.1 1 1 = u' at h0
  generalize X.1 0 1 = q at h0 h1
  generalize X.1 1 0 = r at h0 h1
  generalize Z.1 0 1 = q' at h0
  generalize Z.1 1 0 = r' at h0
  by_cases hr : r = 0
  · subst hr
    have h2 : u ^ 2 ≤ 0 := by linarith
    have h3 : u = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 (sq_nonneg u))
    subst h3
    nlinarith [sq_nonneg (q * r')]
  · have h2 : 0 < r ^ 2 := lt_of_le_of_ne (sq_nonneg r) (Ne.symm (pow_ne_zero 2 hr))
    have h3 := mul_pos h2 h0
    have h4 : 4 * (r ^ 2 * ((u * q' - u' * q) * (u * r' - u' * r) - (q * r' - q' * r) ^ 2)) =
        (u ^ 2 + 4 * (q * r)) * (u * r' - u' * r) ^ 2 -
          (u * (u * r' - u' * r) + 2 * r * (q * r' - q' * r)) ^ 2 := by ring
    have h5 : (u ^ 2 + 4 * (q * r)) * (u * r' - u' * r) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
    linarith [sq_nonneg (u * (u * r' - u' * r) + 2 * r * (q * r' - q' * r))]

/-! ### The twist number -/

/-- The number of integers `i` for which the translate of `Z` by `X ^ i` crosses `W`. It is `0` if
there are infinitely many. -/
def twistNo (X Z W : SpecialLinearGroup (Fin 2) ℝ) : ℕ :=
  {i : ℤ | Cross (X ^ i * Z * (X ^ i)⁻¹) W}.ncard

/-- Two real coordinates that count the crossings of all translates under the powers of `X`. -/
structure Coords (X : SpecialLinearGroup (Fin 2) ℝ) where
  /-- the logarithm of the end on the left of `X` -/
  A : SpecialLinearGroup (Fin 2) ℝ → ℝ
  /-- the logarithm of the end on the right of `X` -/
  B : SpecialLinearGroup (Fin 2) ℝ → ℝ
  cross_iff : ∀ {Z W}, Cross X Z → Cross X W → ∀ i : ℤ,
    Cross (X ^ i * Z * (X ^ i)⁻¹) W ↔
      ((i : ℝ) - (A W - A Z)) * ((i : ℝ) - (B W - B Z)) < 0
  near : ∀ {Z W}, Cross X Z → Cross X W → Cross (W * X * W⁻¹) Z → Cross (W⁻¹ * X * W) Z →
    ¬ Cross (X * (W * X * W⁻¹) * X⁻¹) (W * X * W⁻¹) →
    ¬ Cross (X * (W⁻¹ * X * W) * X⁻¹) (W⁻¹ * X * W) → |A W - A Z| ≤ 1 ∧ |B W - B Z| ≤ 1
  long : ∀ {Z}, Cross X Z → 1 ≤ comDet X.1 Z.1 → 2 ≤ |B Z - A Z| → tr X ^ 2 ≤ tr Z ^ 2

namespace Coords

variable {X : SpecialLinearGroup (Fin 2) ℝ}

/-- Coordinates of a conjugate. -/
def ofConj (C : Coords X) (h : SpecialLinearGroup (Fin 2) ℝ) {Y : SpecialLinearGroup (Fin 2) ℝ}
    (hY : MulAut.conj h Y = X) : Coords Y where
  A Z := C.A (MulAut.conj h Z)
  B Z := C.B (MulAut.conj h Z)
  cross_iff {Z W} hZ hW i := by
    rw [← cross_conj h] at hZ hW
    rw [hY] at hZ hW
    rw [← cross_conj h, map_mul, map_mul, map_inv, map_zpow, hY]
    exact C.cross_iff hZ hW i
  near {Z W} h1 h2 h3 h4 h5 h6 := by
    rw [← cross_conj h] at h1 h2 h3 h4 h5 h6
    simp only [map_mul, map_inv, hY] at h1 h2 h3 h4 h5 h6
    exact C.near h1 h2 h3 h4 h5 h6
  long {Z} h1 h2 h3 := by
    rw [← cross_conj h, hY] at h1
    rw [← comDet_mulAut h, hY] at h2
    have h4 := C.long h1 h2 h3
    rwa [tr_conj, ← hY, tr_conj] at h4

variable (C : Coords X)
include C

theorem twistNo_eq {Z W : SpecialLinearGroup (Fin 2) ℝ} (hZ : Cross X Z) (hW : Cross X W) :
    twistNo X Z W = (between (C.A W - C.A Z) (C.B W - C.B Z)).ncard := by
  unfold twistNo
  congr 1
  ext i
  exact C.cross_iff hZ hW i

theorem twistNo_triangle {Z V W : SpecialLinearGroup (Fin 2) ℝ} (hZ : Cross X Z) (hV : Cross X V)
    (hW : Cross X W) : twistNo X Z W ≤ twistNo X Z V + twistNo X V W + 1 := by
  rw [C.twistNo_eq hZ hW, C.twistNo_eq hZ hV, C.twistNo_eq hV hW]
  have h := ncard_between_add (C.A V - C.A Z) (C.A W - C.A V) (C.B V - C.B Z) (C.B W - C.B V)
  have e1 : C.A V - C.A Z + (C.A W - C.A V) = C.A W - C.A Z := by ring
  have e2 : C.B V - C.B Z + (C.B W - C.B V) = C.B W - C.B Z := by ring
  rwa [e1, e2] at h

theorem twistNo_comm {Z W : SpecialLinearGroup (Fin 2) ℝ} (hZ : Cross X Z) (hW : Cross X W) :
    twistNo X Z W = twistNo X W Z := by
  rw [C.twistNo_eq hZ hW, C.twistNo_eq hW hZ, ← ncard_between_neg, neg_sub, neg_sub]

/-- The inequality of Behrstock. -/
theorem twistNo_le_one {Z W : SpecialLinearGroup (Fin 2) ℝ} (h1 : Cross X Z) (h2 : Cross X W)
    (h3 : Cross (W * X * W⁻¹) Z) (h4 : Cross (W⁻¹ * X * W) Z)
    (h5 : ¬ Cross (X * (W * X * W⁻¹) * X⁻¹) (W * X * W⁻¹))
    (h6 : ¬ Cross (X * (W⁻¹ * X * W) * X⁻¹) (W⁻¹ * X * W)) : twistNo X Z W ≤ 1 := by
  obtain ⟨h7, h8⟩ := C.near h1 h2 h3 h4 h5 h6
  rw [C.twistNo_eq h1 h2]
  have h9 := abs_le.1 h7
  have h10 := abs_le.1 h8
  refine ncard_between_le (m := -1) ?_ ?_ ?_ ?_ <;> push_cast <;>
    linarith [h9.1, h9.2, h10.1, h10.2]

/-- A large twist number bounds the square of the trace of `X`, if the two determinants of
commutators are at least 1. -/
theorem trace_le_of_five_le {Z W : SpecialLinearGroup (Fin 2) ℝ} (hZ : Cross X Z) (hW : Cross X W)
    (hZ' : 1 ≤ comDet X.1 Z.1) (hW' : 1 ≤ comDet X.1 W.1) (h : 5 ≤ twistNo X Z W) :
    tr X ^ 2 ≤ tr Z ^ 2 ∨ tr X ^ 2 ≤ tr W ^ 2 := by
  rw [C.twistNo_eq hZ hW] at h
  have h1 := lt_of_ncard_between (n := 4) h
  have h2 : (C.B W - C.B Z) - (C.A W - C.A Z) = (C.B W - C.A W) - (C.B Z - C.A Z) := by ring
  rw [h2] at h1
  have h5 : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => abs_le.2
    ⟨by linarith [neg_abs_le x, le_abs_self y], by linarith [le_abs_self x, neg_abs_le y]⟩
  have h3 := h1.trans_le (h5 (C.B W - C.A W) (C.B Z - C.A Z))
  by_cases h4 : 2 ≤ |C.B Z - C.A Z|
  · exact Or.inl (C.long hZ hZ' h4)
  · refine Or.inr (C.long hW hW' ?_)
    push_cast at h3
    linarith [not_le.1 h4]

end Coords

end LochNessFiniteQuotients.Interlace

end
