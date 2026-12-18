/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Paths
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.RingTheory.PowerSeries.Catalan

/-!
# Exact sums over all trees and leaves

Let `F` be the series of all plane binary trees with a marked leaf, in which the leaf number `h`
has the weight `p ^ h`. The Catalan recursion gives a closed form of `F ^ 3` up to `F` itself, and
this shows that the sum of `binom (dep + 2, 2)` over the trees with `m` inner nodes is a quadratic
polynomial in the number `h` of the leaf (`sum_bin_two`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset
open scoped BinaryTree

section CatalanSeries

variable {R : Type*} [CommRing R]

/-- `z` times the generating series of the Catalan numbers. -/
noncomputable def catX (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.X * PowerSeries.map (Nat.castRingHom R) PowerSeries.catalanSeries

theorem coeff_catX_succ (m : ℕ) :
    PowerSeries.coeff (m + 1) (catX R) = (catalan m : R) :=
  (PowerSeries.coeff_succ_X_mul _ _).trans (by simp)

theorem catX_eq : catX R = PowerSeries.X + catX R ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom R))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  rw [catX]
  linear_combination (-PowerSeries.X) * h

theorem sum_trees_one (m : ℕ) : ∑ _t ∈ trees m, (1 : R) = (catalan m : R) := by
  rw [sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul, mul_one]

theorem branch_one (p : R) :
    branch p (fun _ => 1) = catX R + PowerSeries.rescale p (catX R) := by
  ext m
  rw [map_add, PowerSeries.coeff_rescale]
  rcases m with _ | m
  · rw [coeff_branch_zero, catX, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
  · rw [coeff_branch_succ, sum_trees_one, coeff_catX_succ]
    ring

theorem rescale_catX_eq (p : R) : PowerSeries.rescale p (catX R) =
    PowerSeries.C p * PowerSeries.X + PowerSeries.rescale p (catX R) ^ 2 := by
  have h := congrArg (PowerSeries.rescale p) (catX_eq (R := R))
  rwa [map_add, map_pow, PowerSeries.rescale_X] at h

theorem marked_mul (p : R) : series p (bin 0) *
    (1 - PowerSeries.rescale p (catX R) - catX R) = 1 := by
  have h := series_bin_zero p
  rw [branch_one] at h
  linear_combination h

theorem coeff_marked (p : R) (m : ℕ) :
    PowerSeries.coeff m (series p (bin 0)) = (catalan m : R) * ∑ h ∈ range (m + 1), p ^ h := by
  have hb : ∀ (t : BinaryTree Unit) (h : ℕ), (bin 0 t h : R) = 1 := fun t h => by
    rw [bin, Nat.choose_zero_right, Nat.cast_one]
  rw [coeff_series, leafSum]
  simp only [hb, mul_one]
  rw [sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]

theorem cube_aux {S : Type*} [CommRing S] {F P Q c x : S} (hF : F * (1 - P - Q) = 1)
    (hP : P = c * x + P ^ 2) (hQ : Q = x + Q ^ 2) :
    (c - 1) ^ 2 * (x ^ 2 * F ^ 3) = 3 * P - Q - 1 + F - 4 * c * (x * F) := by
  have h1 : (c - 1) * x = (P - Q) * (1 - P - Q) := by
    linear_combination hQ - hP
  have h2 : ((c - 1) * x) ^ 2 * F ^ 3 = (P - Q) ^ 2 * F := by
    rw [h1]
    linear_combination (P - Q) ^ 2 * F * (F * (1 - P - Q) + 1) * hF
  linear_combination h2 - 4 * F * hP + (3 * P - Q - 1) * hF

/-- **The closed form of `F ^ 3`.** -/
theorem marked_cube (p : R) :
    PowerSeries.C ((p - 1) ^ 2) * (PowerSeries.X ^ 2 * series p (bin 0) ^ 3) =
      PowerSeries.C 3 * PowerSeries.rescale p (catX R) - catX R - 1 + series p (bin 0) -
        PowerSeries.C (4 * p) * (PowerSeries.X * series p (bin 0)) := by
  rw [map_pow, map_sub, map_one, map_mul, map_ofNat, map_ofNat]
  exact cube_aux (marked_mul p) (rescale_catX_eq p) catX_eq

end CatalanSeries

section Quadratic

variable {S : Type*} [CommRing S]

theorem sub_one_mul_geom (p : S) (M : ℕ) : (p - 1) * ∑ h ∈ range M, p ^ h = p ^ M - 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, mul_add, ih]; ring

theorem sub_one_pow_mul_quadratic (p a b m : S) (M : ℕ) :
    (p - 1) ^ 3 * ∑ h ∈ range M, p ^ h * (a + b * ((h : S) * (m - h))) =
      a * (p - 1) ^ 2 * (p ^ M - 1) +
        b * (m * (p - 1) * (M * p ^ M * (p - 1) - p * (p ^ M - 1)) -
          (M ^ 2 * p ^ M * (p - 1) ^ 2 - 2 * M * p ^ (M + 1) * (p - 1) +
            p * (p + 1) * (p ^ M - 1))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem coeff_sum_X_pow (f : ℕ → ℝ) (M h : ℕ) (hh : h < M) :
    (∑ k ∈ range M, (Polynomial.X : Polynomial ℝ) ^ k * Polynomial.C (f k)).coeff h = f h := by
  rw [Polynomial.finsetSum_coeff]
  have : ∀ k ∈ range M, ((Polynomial.X : Polynomial ℝ) ^ k * Polynomial.C (f k)).coeff h =
      if h = k then f k else 0 := by
    intro k _
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
  rw [sum_congr rfl this, sum_ite_eq, if_pos (mem_range.2 hh)]

theorem catalan_rec (n : ℕ) :
    ((n : ℝ) + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 : ((n : ℝ) + 1) * catalan n = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h2 : ((n : ℝ) + 1 + 1) * catalan (n + 1) = (n + 1).centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (n + 1)
  have h3 : ((n : ℝ) + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ h4
  linear_combination ((n : ℝ) + 1) * h2 + h3 - 2 * (2 * n + 1) * h1

/-- **The sum of `binom (dep + 2, 2)` over all trees with `m` inner nodes is quadratic in the number
of the leaf.** -/
theorem sum_bin_two (m h : ℕ) (hh : h ≤ m) :
    ∑ t ∈ trees m, (bin 2 t h : ℝ) =
      (catalan (m + 2) - catalan (m + 1) : ℝ) +
        3 * catalan (m + 1) / (m + 3) * ((h : ℝ) * (m - h)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = catalan (m + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = catalan (m + 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 3 * A / (m + 3) := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hb]
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hrec : ((m : ℝ) + 3) * B = 2 * (2 * m + 3) * A := by
    have := catalan_rec (m + 1)
    push_cast at this
    rw [hA, hB]
    linear_combination this
  have e2 : b * (m + 3) = 3 * A := by
    rw [hb]
    exact div_mul_cancel₀ _ hm3
  have e1 : B - A = b * (m + 1) := by
    apply mul_left_cancel₀ hm3
    linear_combination hrec - (m + 1) * e2
  have p1 : Polynomial.C B - Polynomial.C A = Polynomial.C b * ((m : Polynomial ℝ) + 1) := by
    rw [← Polynomial.C_sub, e1, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1,
      Polynomial.C_eq_natCast]
  have p2 : Polynomial.C b * ((m : Polynomial ℝ) + 3) = 3 * Polynomial.C A := by
    have := congrArg Polynomial.C e2
    rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_eq_natCast,
      map_ofNat] at this
    exact this
  -- the coefficient of `z ^ (m + 2)` in `marked_cube`
  have key := congrArg (PowerSeries.coeff (m + 2)) (marked_cube (Polynomial.X : Polynomial ℝ))
  have h3 : series (Polynomial.X : Polynomial ℝ) (bin 0) ^ 3 = series Polynomial.X (bin 2) :=
    (series_bin_eq_pow Polynomial.X 2).symm
  rw [h3, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, map_sub, map_add, map_sub, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    show m + 2 = (m + 1) + 1 from rfl, PowerSeries.coeff_succ_X_mul, coeff_catX_succ,
    PowerSeries.coeff_one, if_neg (by omega), coeff_marked, coeff_marked] at key
  have cA : ((catalan (m + 1) : ℕ) : Polynomial ℝ) = Polynomial.C A := by
    rw [hA]
    exact (Polynomial.C_eq_natCast _).symm
  have cB : ((catalan (m + 1 + 1) : ℕ) : Polynomial ℝ) = Polynomial.C B := by
    rw [hB]
    exact (Polynomial.C_eq_natCast _).symm
  rw [cA, cB] at key
  have g1 := sub_one_mul_geom (Polynomial.X : Polynomial ℝ) (m + 1 + 1 + 1)
  have g2 := sub_one_mul_geom (Polynomial.X : Polynomial ℝ) (m + 1 + 1)
  have q := sub_one_pow_mul_quadratic (Polynomial.X : Polynomial ℝ)
    (Polynomial.C B - Polynomial.C A) (Polynomial.C b) (m : Polynomial ℝ) (m + 1)
  push_cast at q
  have hne : ((Polynomial.X : Polynomial ℝ) - 1) ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 ?_
    have := Polynomial.X_sub_C_ne_zero (1 : ℝ)
    rwa [Polynomial.C_1] at this
  have heq : PowerSeries.coeff m (series (Polynomial.X : Polynomial ℝ) (bin 2)) =
      ∑ k ∈ range (m + 1), (Polynomial.X : Polynomial ℝ) ^ k *
        (Polynomial.C B - Polynomial.C A +
          Polynomial.C b * ((k : Polynomial ℝ) * ((m : Polynomial ℝ) - k))) := by
    apply mul_left_cancel₀ hne
    linear_combination (Polynomial.X - 1) * key - q + Polynomial.C B * g1 -
      4 * Polynomial.X * Polynomial.C A * g2 -
      ((-2 * Polynomial.X ^ (m + 1) * Polynomial.X + Polynomial.X ^ (m + 1) - Polynomial.X ^ 2 +
        2 * Polynomial.X) * p1 + (Polynomial.X - Polynomial.X ^ (m + 1) * Polynomial.X) * p2)
  have hl : PowerSeries.coeff m (series (Polynomial.X : Polynomial ℝ) (bin 2)) =
      ∑ k ∈ range (m + 1), (Polynomial.X : Polynomial ℝ) ^ k *
        Polynomial.C (∑ t ∈ trees m, (bin 2 t k : ℝ)) := by
    rw [coeff_series, leafSum, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, map_sum]
    congr 1
  have hr : ∑ k ∈ range (m + 1), (Polynomial.X : Polynomial ℝ) ^ k *
        (Polynomial.C B - Polynomial.C A +
          Polynomial.C b * ((k : Polynomial ℝ) * ((m : Polynomial ℝ) - k))) =
      ∑ k ∈ range (m + 1), (Polynomial.X : Polynomial ℝ) ^ k *
        Polynomial.C (B - A + b * ((k : ℝ) * (m - k))) := by
    refine sum_congr rfl fun k _ => ?_
    rw [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_sub,
      Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
  rw [hl, hr] at heq
  have hlt : h < m + 1 := by omega
  exact (coeff_sum_X_pow (fun k => ∑ t ∈ trees m, (bin 2 t k : ℝ)) (m + 1) h hlt).symm.trans
    ((congrArg (fun q : Polynomial ℝ => q.coeff h) heq).trans
      (coeff_sum_X_pow (fun k : ℕ => B - A + b * ((k : ℝ) * (m - k))) (m + 1) h hlt))

end Quadratic

section AtOne

/-- One step of a recursion for the coefficients of a series with a factor `1 - 4 z`. -/
theorem coeff_step {G H : PowerSeries ℝ}
    (h : G * (1 - PowerSeries.C 4 * PowerSeries.X) = H) (m : ℕ) :
    PowerSeries.coeff (m + 1) G = 4 * PowerSeries.coeff m G + PowerSeries.coeff (m + 1) H := by
  have h1 : G = PowerSeries.C 4 * (G * PowerSeries.X) + H := by linear_combination h
  conv_lhs => rw [h1]
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]

theorem coeff_step_zero {G H : PowerSeries ℝ}
    (h : G * (1 - PowerSeries.C 4 * PowerSeries.X) = H) :
    PowerSeries.coeff 0 G = PowerSeries.coeff 0 H := by
  have h1 : G = PowerSeries.C 4 * (G * PowerSeries.X) + H := by linear_combination h
  conv_lhs => rw [h1]
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_mul_X, mul_zero, zero_add]

/-- The series of all trees with a marked leaf, all leaves with weight 1. -/
noncomputable def marked : PowerSeries ℝ := series 1 (bin 0)

theorem marked_sq : marked ^ 2 * (1 - PowerSeries.C 4 * PowerSeries.X) = 1 := by
  have hF := marked_mul (1 : ℝ)
  rw [PowerSeries.rescale_one, RingHom.id_apply] at hF
  have hQ := catX_eq (R := ℝ)
  rw [map_ofNat, marked]
  linear_combination (series 1 (bin 0) * (1 - catX ℝ - catX ℝ) + 1) * hF +
    4 * series 1 (bin 0) ^ 2 * hQ

theorem coeff_marked_one (m : ℕ) : PowerSeries.coeff m marked = (m.centralBinom : ℝ) := by
  rw [marked, coeff_marked, ← succ_mul_catalan_eq_centralBinom]
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem coeff_marked_sq (m : ℕ) : PowerSeries.coeff m (marked ^ 2) = (4 : ℝ) ^ m := by
  induction m with
  | zero => rw [coeff_step_zero marked_sq, PowerSeries.coeff_one, if_pos rfl, pow_zero]
  | succ m ih =>
    rw [coeff_step marked_sq, ih, PowerSeries.coeff_one, if_neg (by omega)]
    ring

/-- The convolution of the central binomial coefficients. -/
theorem sum_centralBinom_mul (m : ℕ) : ∑ ab ∈ antidiagonal m,
    ((ab.1.centralBinom : ℝ) * ab.2.centralBinom) = 4 ^ m := by
  rw [← coeff_marked_sq, sq, PowerSeries.coeff_mul]
  exact sum_congr rfl fun ab _ => by rw [coeff_marked_one, coeff_marked_one]

theorem coeff_marked_four (m : ℕ) :
    PowerSeries.coeff m (marked ^ 4) = ((m : ℝ) + 1) * 4 ^ m := by
  have h : marked ^ 4 * (1 - PowerSeries.C 4 * PowerSeries.X) = marked ^ 2 := by
    linear_combination marked ^ 2 * marked_sq
  induction m with
  | zero => rw [coeff_step_zero h, coeff_marked_sq]; norm_num
  | succ m ih =>
    rw [coeff_step h, ih, coeff_marked_sq]
    push_cast
    ring

theorem centralBinom_rec (m : ℕ) :
    ((m : ℝ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ m

theorem coeff_marked_three (m : ℕ) :
    PowerSeries.coeff m (marked ^ 3) = (2 * (m : ℝ) + 1) * m.centralBinom := by
  have h : marked ^ 3 * (1 - PowerSeries.C 4 * PowerSeries.X) = marked := by
    linear_combination marked * marked_sq
  induction m with
  | zero => rw [coeff_step_zero h, coeff_marked_one]; norm_num
  | succ m ih =>
    rw [coeff_step h, ih, coeff_marked_one]
    push_cast
    linear_combination (-2) * centralBinom_rec m

theorem coeff_marked_five (m : ℕ) :
    PowerSeries.coeff m (marked ^ 5) ≤ ((m : ℝ) + 1) * (2 * m + 1) * m.centralBinom := by
  have h : marked ^ 5 * (1 - PowerSeries.C 4 * PowerSeries.X) = marked ^ 3 := by
    linear_combination marked ^ 3 * marked_sq
  induction m with
  | zero => rw [coeff_step_zero h, coeff_marked_three]; norm_num
  | succ m ih =>
    rw [coeff_step h, coeff_marked_three]
    have h1 := centralBinom_rec m
    have h2 : (0 : ℝ) ≤ (m + 1).centralBinom := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h4 : 4 * (((m : ℝ) + 1) * (2 * m + 1) * m.centralBinom) =
        2 * (m + 1) ^ 2 * (m + 1).centralBinom := by
      linear_combination (-2) * ((m : ℝ) + 1) * h1
    push_cast
    nlinarith [mul_nonneg h3 h2]

theorem leafSum_one (Φ : BinaryTree Unit → ℕ → ℝ) (m : ℕ) :
    leafSum 1 Φ m = ∑ t ∈ trees m, ∑ h ∈ range (m + 1), Φ t h := by
  rw [leafSum]
  simp only [one_pow, one_mul]

/-- The sum of `path ψ` times `binom (dep + j, j)` over trees with `m + 1` inner nodes. -/
theorem sum_path_bin (ψ : BinaryTree Unit → ℝ) (j m : ℕ) :
    ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), path ψ t h * bin j t h =
      ∑ ij ∈ antidiagonal m, 2 * ((j : ℝ) + 1) * (∑ t ∈ trees ij.1, ψ t) *
        PowerSeries.coeff ij.2 (marked ^ (j + 2)) := by
  rw [← leafSum_one, ← coeff_series, series_path_eq, mul_right_comm, mul_comm, ← marked,
    coeff_branch_mul_succ]
  refine sum_congr rfl fun ij _ => ?_
  have e : ((j : PowerSeries ℝ) + 1) = PowerSeries.C ((j : ℝ) + 1) := by
    rw [map_add, map_natCast, map_one]
  rw [e, PowerSeries.coeff_C_mul, one_pow]
  ring

theorem sum_path (ψ : BinaryTree Unit → ℝ) (m : ℕ) :
    ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), path ψ t h =
      ∑ ij ∈ antidiagonal m, 2 * (∑ t ∈ trees ij.1, ψ t) * 4 ^ ij.2 := by
  have h := sum_path_bin ψ 0 m
  have hb : ∀ (t : BinaryTree Unit) (h : ℕ), (bin 0 t h : ℝ) = 1 := fun t h => by
    rw [bin, Nat.choose_zero_right, Nat.cast_one]
  simp only [hb, mul_one, Nat.cast_zero, zero_add, coeff_marked_sq] at h
  exact h

theorem sum_path_bin_two (ψ : BinaryTree Unit → ℝ) (m : ℕ) :
    ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), path ψ t h * bin 2 t h =
      ∑ ij ∈ antidiagonal m, 6 * (∑ t ∈ trees ij.1, ψ t) * (((ij.2 : ℝ) + 1) * 4 ^ ij.2) := by
  rw [sum_path_bin]
  refine sum_congr rfl fun ij _ => ?_
  rw [show 2 + 2 = 4 from rfl, coeff_marked_four]
  push_cast
  ring

theorem sum_bin_two_sq_le (m : ℕ) : ∑ t ∈ trees m, ∑ h ∈ range (m + 1), (bin 2 t h : ℝ) ^ 2 ≤
    6 * (((m : ℝ) + 1) * (2 * m + 1) * m.centralBinom) := by
  have h1 : ∀ d : ℕ, (((d + 2).choose 2 : ℕ) : ℝ) ^ 2 ≤ 6 * ((d + 4).choose 4 : ℕ) := by
    intro d
    have e2 : (((d + 2).choose 2 : ℕ) : ℝ) = (d + 2) * (d + 1) / 2 := by
      rw [Nat.cast_choose_two ℝ (d + 2)]
      push_cast
      ring
    have e4 : (((d + 4).choose 4 : ℕ) : ℝ) = (d + 4) * (d + 3) * (d + 2) * (d + 1) / 24 := by
      have h := Nat.ascFactorial_eq_factorial_mul_choose d 4
      have h' : (d + 1).ascFactorial 4 =
          (d + 1 + 3) * ((d + 1 + 2) * ((d + 1 + 1) * ((d + 1 + 0) * 1))) := rfl
      rw [h', show Nat.factorial 4 = 24 from rfl] at h
      have h2 : ((d : ℝ) + 1 + 3) * ((d + 1 + 2) * ((d + 1 + 1) * ((d + 1 + 0) * 1))) =
          24 * ((d + 4).choose 4 : ℕ) := by
        exact_mod_cast h
      linear_combination (-1 / 24) * h2
    rw [e2, e4]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : (0 : ℝ) ≤ (d + 2) * (d + 1) := by positivity
    nlinarith [mul_nonneg this hd]
  have e5 : marked ^ 5 = series 1 (bin 4) := (series_bin_eq_pow (1 : ℝ) 4).symm
  calc ∑ t ∈ trees m, ∑ h ∈ range (m + 1), (bin 2 t h : ℝ) ^ 2
      ≤ ∑ t ∈ trees m, ∑ h ∈ range (m + 1), 6 * (bin 4 t h : ℝ) :=
        sum_le_sum fun t _ => sum_le_sum fun h _ => h1 (dep t h)
    _ = 6 * PowerSeries.coeff m (marked ^ 5) := by
        rw [e5, coeff_series, leafSum_one, mul_sum]
        exact sum_congr rfl fun t _ => (mul_sum _ _ _).symm
    _ ≤ _ := by
        have := coeff_marked_five m
        linarith

end AtOne

section Weighted

theorem sum_quadratic (a b c : ℝ) (n : ℕ) : ∑ h ∈ range (n + 1), (a + b * h + c * (h : ℝ) ^ 2) =
    (n + 1) * (a + b * n / 2 + c * (n * (2 * n + 1)) / 6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- The weight `e * (M - e)` of a leaf. -/
def lam (M : ℝ) (e : ℕ) : ℝ := e * (M - e)

theorem sum_lam (s a b : ℕ) :
    ∑ h₁ ∈ range (a + 1), ∑ h₂ ∈ range (b + 1),
      (lam (s + a + b) (h₁ + h₂) + lam (s + a + b) (s + h₁ + h₂)) =
      ((a : ℝ) + 1) * (b + 1) *
        (s * (a + b) + (a * ((a : ℝ) - 1) + b * ((b : ℝ) - 1)) / 3 + a * b) := by
  have h1 : ∀ h₁ : ℕ, ∑ h₂ ∈ range (b + 1),
      (lam (s + a + b) (h₁ + h₂) + lam (s + a + b) (s + h₁ + h₂)) =
      ((b : ℝ) + 1) * ((s * (a + b) + (a + b) * b - b * (2 * b + 1) / 3) +
        (2 * (a + b) - 2 * b) * h₁ + (-2) * (h₁ : ℝ) ^ 2) := by
    intro h₁
    have h2 : ∀ h₂ : ℕ, lam (s + a + b) (h₁ + h₂) + lam (s + a + b) (s + h₁ + h₂) =
        (s * (a + b) + 2 * (a + b) * h₁ - 2 * (h₁ : ℝ) ^ 2) +
          (2 * (a + b) - 4 * h₁) * h₂ + (-2) * (h₂ : ℝ) ^ 2 := by
      intro h₂
      simp only [lam]
      push_cast
      ring
    rw [sum_congr rfl fun h₂ _ => h2 h₂, sum_quadratic]
    ring
  rw [sum_congr rfl fun h₁ _ => h1 h₁, ← mul_sum, sum_quadratic]
  ring

theorem sum_lam_le (s a b : ℕ) :
    ∑ h₁ ∈ range (a + 1), ∑ h₂ ∈ range (b + 1),
      (lam (s + a + b) (h₁ + h₂) + lam (s + a + b) (s + h₁ + h₂)) ≤
      ((a : ℝ) + 1) * (b + 1) * (s * (a + b) + 5 / 12 * ((a : ℝ) + b) ^ 2) := by
  rw [sum_lam]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- The linear form on polynomials that sends `X ^ e` to `lam M e`, for `e ≤ M`. -/
noncomputable def lamForm (M : ℕ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  ∑ e ∈ range (M + 1), lam M e • Polynomial.lcoeff ℝ e

theorem lamForm_apply (M e : ℕ) (he : e ≤ M) (c : ℝ) :
    lamForm M ((Polynomial.X : Polynomial ℝ) ^ e * Polynomial.C c) = lam M e * c := by
  rw [lamForm, LinearMap.sum_apply]
  have : ∀ k ∈ range (M + 1), (lam M k • Polynomial.lcoeff ℝ k)
      ((Polynomial.X : Polynomial ℝ) ^ e * Polynomial.C c) =
      if k = e then lam M k * c else 0 := by
    intro k _
    rw [LinearMap.smul_apply, Polynomial.lcoeff_apply, mul_comm ((Polynomial.X : Polynomial ℝ) ^ e),
      Polynomial.coeff_C_mul_X_pow, smul_eq_mul, mul_ite, mul_zero]
  rw [sum_congr rfl this, sum_ite_eq', if_pos (mem_range.2 (by omega))]

/-- The sum of `path ψ t h` with the weight `h * (M - h)`, `M = m + 1`. -/
theorem sum_lam_path_le (ψ : BinaryTree Unit → ℝ) (hψ : ∀ t, 0 ≤ ψ t) (m : ℕ) :
    ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), lam ((m + 1 : ℕ) : ℝ) h * path ψ t h ≤
      ∑ ij ∈ antidiagonal m, (∑ t ∈ trees ij.1, ψ t) *
        (4 ^ ij.2 * (((ij.1 : ℝ) + 1) * ij.2 + 5 / 12 * (ij.2 : ℝ) ^ 2)) := by
  have hb : ∀ (t : BinaryTree Unit) (h : ℕ), (bin 0 t h : Polynomial ℝ) = 1 := fun t h => by
    rw [bin, Nat.choose_zero_right, Nat.cast_one]
  -- the polynomial identity
  have key := congrArg (PowerSeries.coeff (m + 1))
    (series_path_eq (Polynomial.X : Polynomial ℝ) (fun t => Polynomial.C (ψ t)) 0)
  rw [Nat.cast_zero, zero_add, one_mul, coeff_branch_mul_succ, coeff_series, leafSum] at key
  have key2 := congrArg (lamForm (m + 1)) key
  have hl : lamForm (m + 1) (∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1),
        (Polynomial.X : Polynomial ℝ) ^ h *
          (path (fun t => Polynomial.C (ψ t)) t h * bin 0 t h)) =
      ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), lam ((m + 1 : ℕ) : ℝ) h * path ψ t h := by
    rw [map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun h hh => ?_
    rw [hb, mul_one, map_path Polynomial.C ψ t h, lamForm_apply _ _ (by
      rw [mem_range] at hh
      omega)]
  rw [hl, map_sum] at key2
  rw [key2]
  refine sum_le_sum fun ij hij => ?_
  obtain ⟨i, j⟩ := ij
  rw [mem_antidiagonal] at hij
  dsimp only at hij ⊢
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ t ∈ trees i, ψ t := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact sum_nonneg fun t _ => hψ t
  have hsq : PowerSeries.coeff j (series (Polynomial.X : Polynomial ℝ) (bin 0) ^ (0 + 2)) =
      ∑ ab ∈ antidiagonal j, ((catalan ab.1 : Polynomial ℝ) *
        ∑ h ∈ range (ab.1 + 1), (Polynomial.X : Polynomial ℝ) ^ h) *
          ((catalan ab.2 : Polynomial ℝ) *
            ∑ h ∈ range (ab.2 + 1), (Polynomial.X : Polynomial ℝ) ^ h) := by
    rw [zero_add, sq, PowerSeries.coeff_mul]
    exact sum_congr rfl fun ab _ => by rw [coeff_marked, coeff_marked]
  have hR : W * (4 ^ j * (((i : ℝ) + 1) * j + 5 / 12 * (j : ℝ) ^ 2)) =
      ∑ ab ∈ antidiagonal j, W * ((ab.1.centralBinom : ℝ) * ab.2.centralBinom *
        (((i : ℝ) + 1) * j + 5 / 12 * (j : ℝ) ^ 2)) := by
    rw [← sum_centralBinom_mul, sum_mul, mul_sum]
  rw [hsq, mul_sum, map_sum, hR]
  refine sum_le_sum fun ab hab => ?_
  obtain ⟨a, b⟩ := ab
  rw [mem_antidiagonal] at hab
  dsimp only at hab ⊢
  have hexp : (1 + (Polynomial.X : Polynomial ℝ) ^ (i + 1)) *
        ∑ t ∈ trees i, Polynomial.C (ψ t) *
        (((catalan a : Polynomial ℝ) * ∑ h ∈ range (a + 1), (Polynomial.X : Polynomial ℝ) ^ h) *
          ((catalan b : Polynomial ℝ) * ∑ h ∈ range (b + 1), (Polynomial.X : Polynomial ℝ) ^ h)) =
      ∑ h₁ ∈ range (a + 1), ∑ h₂ ∈ range (b + 1),
        ((Polynomial.X : Polynomial ℝ) ^ (h₁ + h₂) * Polynomial.C (W * (catalan a * catalan b)) +
          (Polynomial.X : Polynomial ℝ) ^ (i + 1 + h₁ + h₂) *
            Polynomial.C (W * (catalan a * catalan b))) := by
    have e1 : ∑ t ∈ trees i, Polynomial.C (ψ t) *
        (((catalan a : Polynomial ℝ) * ∑ h ∈ range (a + 1), (Polynomial.X : Polynomial ℝ) ^ h) *
          ((catalan b : Polynomial ℝ) * ∑ h ∈ range (b + 1), (Polynomial.X : Polynomial ℝ) ^ h)) =
        Polynomial.C (W * (catalan a * catalan b)) *
          ((∑ h ∈ range (a + 1), (Polynomial.X : Polynomial ℝ) ^ h) *
            ∑ h ∈ range (b + 1), (Polynomial.X : Polynomial ℝ) ^ h) := by
      rw [← sum_mul, ← map_sum Polynomial.C, ← hW, Polynomial.C_mul, Polynomial.C_mul,
        Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
      ring
    rw [e1, sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun h₁ _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun h₂ _ => by ring
  rw [mul_assoc, sum_mul, hexp, map_sum]
  have hM : ((m + 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) + a + b := by
    have : m + 1 = (i + 1) + a + b := by omega
    exact_mod_cast this
  have heval : ∑ h₁ ∈ range (a + 1), lamForm (m + 1) (∑ h₂ ∈ range (b + 1),
        ((Polynomial.X : Polynomial ℝ) ^ (h₁ + h₂) * Polynomial.C (W * (catalan a * catalan b)) +
          (Polynomial.X : Polynomial ℝ) ^ (i + 1 + h₁ + h₂) *
            Polynomial.C (W * (catalan a * catalan b)))) =
      (∑ h₁ ∈ range (a + 1), ∑ h₂ ∈ range (b + 1),
        (lam (((i + 1 : ℕ) : ℝ) + a + b) (h₁ + h₂) +
          lam (((i + 1 : ℕ) : ℝ) + a + b) (i + 1 + h₁ + h₂))) *
        (W * (catalan a * catalan b)) := by
    rw [sum_mul]
    refine sum_congr rfl fun h₁ h1 => ?_
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun h₂ h2 => ?_
    rw [mem_range] at h1 h2
    rw [map_add, lamForm_apply _ _ (by omega), lamForm_apply _ _ (by omega), hM]
    ring
  rw [heval]
  have hle := sum_lam_le (i + 1) a b
  have hc : (0 : ℝ) ≤ W * (catalan a * catalan b) := by positivity
  refine (mul_le_mul_of_nonneg_right hle hc).trans (le_of_eq ?_)
  have ca : ((a : ℝ) + 1) * catalan a = a.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom a
  have cb : ((b : ℝ) + 1) * catalan b = b.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom b
  have hj : (j : ℝ) = a + b := by exact_mod_cast hab.symm
  rw [← ca, ← cb, hj]
  push_cast
  ring

end Weighted

end SlowWalksOnTriangulations
