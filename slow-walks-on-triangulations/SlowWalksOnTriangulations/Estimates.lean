/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Catalan
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Estimates

The variance of `path ψ` from below, for every `ψ ≥ 0`, and both sides of the comparison for the
square root of the number of leaves.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset
open scoped BinaryTree

section Variance

/-- The mean over all trees with `M` inner nodes, for the leaf number `h`. -/
noncomputable def treeMean (Φ : BinaryTree Unit → ℕ → ℝ) (M h : ℕ) : ℝ :=
  (∑ t ∈ trees M, Φ t h) / catalan M

theorem catalan_pos (M : ℕ) : (0 : ℝ) < catalan M := by
  have h1 : ((M : ℝ) + 1) * catalan M = M.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom M
  have h2 : (0 : ℝ) < M.centralBinom := by exact_mod_cast Nat.centralBinom_pos M
  rw [← h1] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

theorem mul_div_same_eq {b : ℝ} (a : ℝ) (h : b ≠ 0) : b * (a / b) = a :=
  mul_div_cancel₀ a h

theorem sum_sub_treeMean (Φ : BinaryTree Unit → ℕ → ℝ) (M h : ℕ) :
    ∑ t ∈ trees M, (Φ t h - treeMean Φ M h) = 0 := by
  rw [sum_sub_distrib, sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul,
    treeMean, mul_div_same_eq _ (catalan_pos M).ne', sub_self]

theorem catalan_succ_le (n : ℕ) : (catalan (n + 1) : ℝ) ≤ 4 * catalan n := by
  have h1 := catalan_rec n
  have h2 := catalan_pos n
  have h3 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  rw [h1]
  nlinarith

/-- The correlation of `path ψ` with `binom (dep + 2, 2)`, after subtraction of the mean for each
leaf. -/
theorem covariance_ge (ψ : BinaryTree Unit → ℝ) (hψ : ∀ t, 0 ≤ ψ t) (m : ℕ) :
    ∑ ij ∈ antidiagonal m, (∑ t ∈ trees ij.1, ψ t) * 4 ^ ij.2 * ((m : ℝ) - 13 * ij.1 - 38) ≤
      ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1),
        path ψ t h * (bin 2 t h - treeMean (bin 2) (m + 1) h) := by
  set c₀ : ℝ := (catalan (m + 1) : ℝ) with hc₀
  set c₁ : ℝ := (catalan (m + 1 + 1) : ℝ) with hc₁
  set c₂ : ℝ := (catalan (m + 1 + 2) : ℝ) with hc₂
  have p0 : 0 < c₀ := catalan_pos _
  have p1 : 0 < c₁ := catalan_pos _
  have b1 : c₁ ≤ 4 * c₀ := catalan_succ_le _
  have b2 : c₂ ≤ 4 * c₁ := catalan_succ_le _
  have rec1 : ((m : ℝ) + 1 + 2) * c₁ = 2 * (2 * (m + 1) + 1) * c₀ := by
    have := catalan_rec (m + 1)
    push_cast at this
    exact this
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set g : ℝ := (c₂ - c₁) / c₀ with hg
  set k : ℝ := 3 * c₁ / ((m : ℝ) + 1 + 3) / c₀ with hk
  have hg16 : g ≤ 16 := by
    rw [hg, div_le_iff₀ p0]
    linarith
  have hk0 : 0 ≤ k := by
    rw [hk]
    positivity
  have hkm : k * (m + 1) ≤ 12 := by
    have e : k * (m + 1) = 3 * c₁ * (m + 1) / (((m : ℝ) + 1 + 3) * c₀) := by
      rw [hk, div_div, div_mul_eq_mul_div]
    rw [e, div_le_iff₀ (by positivity)]
    have h3 : (0 : ℝ) < (m : ℝ) + 1 + 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    have e2 : ((m : ℝ) + 1 + 2) * (3 * c₁ * (m + 1)) = 6 * (2 * (m + 1) + 1) * (m + 1) * c₀ := by
      linear_combination 3 * ((m : ℝ) + 1) * rec1
    rw [e2]
    have : 6 * (2 * ((m : ℝ) + 1) + 1) * (m + 1) ≤
        ((m : ℝ) + 1 + 2) * (12 * ((m : ℝ) + 1 + 3)) := by nlinarith
    calc 6 * (2 * ((m : ℝ) + 1) + 1) * (m + 1) * c₀
        ≤ ((m : ℝ) + 1 + 2) * (12 * ((m : ℝ) + 1 + 3)) * c₀ :=
          mul_le_mul_of_nonneg_right this p0.le
      _ = ((m : ℝ) + 1 + 2) * (12 * (((m : ℝ) + 1 + 3) * c₀)) := by ring
  have hmean : ∀ h ∈ range (m + 1 + 1),
      treeMean (bin 2) (m + 1) h = g + k * lam ((m + 1 : ℕ) : ℝ) h := by
    intro h hh
    rw [mem_range] at hh
    rw [treeMean, sum_bin_two (m + 1) h (by omega), ← hc₀, ← hc₁, ← hc₂, lam, hg, hk]
    push_cast
    ring
  have hsum : ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1),
        path ψ t h * (bin 2 t h - treeMean (bin 2) (m + 1) h) =
      ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), path ψ t h * bin 2 t h -
        g * ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), path ψ t h -
        k * ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1),
          lam ((m + 1 : ℕ) : ℝ) h * path ψ t h := by
    simp only [mul_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun h hh => ?_
    rw [hmean h hh]
    ring
  have hlam := mul_le_mul_of_nonneg_left (sum_lam_path_le ψ hψ m) hk0
  rw [hsum, sum_path_bin_two, sum_path]
  refine le_trans ?_ (sub_le_sub_left hlam _)
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun ij hij => ?_
  obtain ⟨i, j⟩ := ij
  rw [mem_antidiagonal] at hij
  dsimp only at hij ⊢
  have hW : 0 ≤ (∑ t ∈ trees i, ψ t) * 4 ^ j :=
    mul_nonneg (sum_nonneg fun t _ => hψ t) (by positivity)
  have hmij : (m : ℝ) = i + j := by exact_mod_cast hij.symm
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hkj : k * j ≤ 12 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hk0) hkm
    linarith
  have hmain : (m : ℝ) - 13 * i - 38 ≤
      6 * ((j : ℝ) + 1) - g * 2 - k * (((i : ℝ) + 1) * j + 5 / 12 * (j : ℝ) ^ 2) := by
    have h1 : k * (((i : ℝ) + 1) * j + 5 / 12 * (j : ℝ) ^ 2) =
        k * j * ((i : ℝ) + 1 + 5 / 12 * j) := by ring
    have h2 : k * j * ((i : ℝ) + 1 + 5 / 12 * j) ≤ 12 * ((i : ℝ) + 1 + 5 / 12 * j) :=
      mul_le_mul_of_nonneg_right hkj (by positivity)
    rw [h1, hmij]
    linarith
  calc (∑ t ∈ trees i, ψ t) * 4 ^ j * ((m : ℝ) - 13 * i - 38)
      ≤ (∑ t ∈ trees i, ψ t) * 4 ^ j *
          (6 * ((j : ℝ) + 1) - g * 2 - k * (((i : ℝ) + 1) * j + 5 / 12 * (j : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmain hW
    _ = _ := by ring

/-- **The variance of `path ψ` from below,** summed over all leaves. -/
theorem sq_le_variance (ψ : BinaryTree Unit → ℝ) (hψ : ∀ t, 0 ≤ ψ t) (m : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (h : L ≤ ∑ ij ∈ antidiagonal m,
      (∑ t ∈ trees ij.1, ψ t) * 4 ^ ij.2 * ((m : ℝ) - 13 * ij.1 - 38)) :
    L ^ 2 ≤ (∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1),
        (path ψ t h - treeMean (path ψ) (m + 1) h) ^ 2) *
      (6 * (((m : ℝ) + 2) * (2 * m + 3) * (m + 1).centralBinom)) := by
  have h1 := h.trans (covariance_ge ψ hψ m)
  set p := treeMean (bin 2) (m + 1) with hp
  set c := treeMean (path ψ) (m + 1) with hc
  have h2 : ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), path ψ t h * (bin 2 t h - p h) =
      ∑ x ∈ range (m + 1 + 1) ×ˢ trees (m + 1),
        (path ψ x.2 x.1 - c x.1) * (bin 2 x.2 x.1 - p x.1) := by
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun h _ => ?_
    have : ∑ t ∈ trees (m + 1), c h * (bin 2 t h - p h) = 0 := by
      rw [← mul_sum, hp, sum_sub_treeMean, mul_zero]
    rw [← sub_zero (∑ t ∈ trees (m + 1), path ψ t h * (bin 2 t h - p h)), ← this,
      ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    dsimp only
    ring
  have h3 : ∑ x ∈ range (m + 1 + 1) ×ˢ trees (m + 1), (bin 2 x.2 x.1 - p x.1) ^ 2 ≤
      6 * (((m : ℝ) + 2) * (2 * m + 3) * (m + 1).centralBinom) := by
    have h4 := sum_bin_two_sq_le (m + 1)
    have h5 : 6 * ((((m + 1 : ℕ) : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1) *
        (m + 1).centralBinom) = 6 * (((m : ℝ) + 2) * (2 * m + 3) * (m + 1).centralBinom) := by
      push_cast
      ring
    rw [h5, sum_comm] at h4
    refine le_trans ?_ h4
    rw [sum_product]
    refine sum_le_sum fun h _ => ?_
    dsimp only
    have h6 := sum_sub_treeMean (bin 2) (m + 1) h
    rw [← hp] at h6
    have h7 : ∑ t ∈ trees (m + 1), (bin 2 t h : ℝ) ^ 2 =
        ∑ t ∈ trees (m + 1), (bin 2 t h - p h) ^ 2 +
          (2 * p h * ∑ t ∈ trees (m + 1), (bin 2 t h - p h) + ∑ _t ∈ trees (m + 1), p h ^ 2) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [h7, h6, mul_zero, zero_add]
    exact le_add_of_nonneg_right (sum_nonneg fun t _ => sq_nonneg _)
  have h8 := sum_mul_sq_le_sq_mul_sq (range (m + 1 + 1) ×ˢ trees (m + 1))
    (fun x => path ψ x.2 x.1 - c x.1) (fun x => bin 2 x.2 x.1 - p x.1)
  rw [h2] at h1
  calc L ^ 2 ≤ (∑ x ∈ range (m + 1 + 1) ×ˢ trees (m + 1),
        (path ψ x.2 x.1 - c x.1) * (bin 2 x.2 x.1 - p x.1)) ^ 2 := pow_le_pow_left₀ hL h1 2
    _ ≤ _ := h8
    _ ≤ (∑ x ∈ range (m + 1 + 1) ×ˢ trees (m + 1), (path ψ x.2 x.1 - c x.1) ^ 2) *
        (6 * (((m : ℝ) + 2) * (2 * m + 3) * (m + 1).centralBinom)) :=
      mul_le_mul_of_nonneg_left h3 (sum_nonneg fun x _ => sq_nonneg _)
    _ = _ := by simp only [sum_product]

end Variance

section Central

/-- The central binomial coefficient divided by `4 ^ n`. -/
noncomputable def zz (n : ℕ) : ℝ := n.centralBinom / 4 ^ n

theorem zz_pos (n : ℕ) : 0 < zz n := by
  have : (0 : ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  rw [zz]
  positivity

theorem zz_rec (n : ℕ) : (2 * (n : ℝ) + 2) * zz (n + 1) = (2 * n + 1) * zz n := by
  rw [zz, zz]
  linear_combination (1 / (2 * 4 ^ n)) * centralBinom_rec n

theorem zz_sq_le (n : ℕ) : zz n ^ 2 * (2 * n + 1) ≤ 1 := by
  induction n with
  | zero => simp [zz]
  | succ n ih =>
    have e : (2 * (n : ℝ) + 2) ^ 2 * (zz (n + 1) ^ 2 * (2 * (n + 1) + 1)) =
        (2 * n + 3) * (2 * n + 1) * (zz n ^ 2 * (2 * n + 1)) := by
      linear_combination (2 * (n : ℝ) + 3) *
        ((2 * (n : ℝ) + 2) * zz (n + 1) + (2 * n + 1) * zz n) * zz_rec n
    have h1 : (2 * (n : ℝ) + 3) * (2 * n + 1) * (zz n ^ 2 * (2 * n + 1)) ≤
        (2 * n + 3) * (2 * n + 1) * 1 := mul_le_mul_of_nonneg_left ih (by positivity)
    have h2 : (0 : ℝ) < (2 * (n : ℝ) + 2) ^ 2 := by positivity
    push_cast
    refine le_of_mul_le_mul_left ?_ h2
    rw [e]
    nlinarith

theorem le_zz_succ_sq (n : ℕ) : 1 ≤ 4 * ((n : ℝ) + 1) * zz (n + 1) ^ 2 := by
  induction n with
  | zero => norm_num [zz, Nat.centralBinom, Nat.choose]
  | succ n ih =>
    have hr := zz_rec (n + 1)
    push_cast at hr ⊢
    have e : ((n : ℝ) + 2) * (4 * (n + 1 + 1) * zz (n + 1 + 1) ^ 2) =
        (2 * n + 3) ^ 2 * zz (n + 1) ^ 2 := by
      linear_combination ((2 * ((n : ℝ) + 1) + 2) * zz (n + 1 + 1) +
        (2 * (n + 1) + 1) * zz (n + 1)) * hr
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h2
    rw [e]
    have h3 : 0 ≤ zz (n + 1) ^ 2 := sq_nonneg _
    have h4 := mul_le_mul_of_nonneg_left ih h2.le
    nlinarith

theorem le_zz_sq (n : ℕ) : 1 ≤ 4 * ((n : ℝ) + 1) * zz n ^ 2 := by
  rcases n with _ | n
  · norm_num [zz]
  · have h1 := le_zz_succ_sq n
    have h2 : 0 ≤ zz (n + 1) ^ 2 := sq_nonneg _
    push_cast
    nlinarith

/-- The Catalan number divided by `4 ^ (n + 1)`: half the probability that a critical random tree
has `n + 1` leaves. -/
noncomputable def be (n : ℕ) : ℝ := catalan n / 4 ^ (n + 1)

theorem be_nonneg (n : ℕ) : 0 ≤ be n := by
  rw [be]
  positivity

theorem be_eq (n : ℕ) : 4 * ((n : ℝ) + 1) * be n = zz n := by
  have h1 : ((n : ℝ) + 1) * catalan n = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  rw [be, zz]
  linear_combination (1 / 4 ^ n) * h1

theorem two_mul_be (n : ℕ) : 2 * be n = zz n - zz (n + 1) := by
  have h1 := be_eq n
  have h2 := zz_rec n
  have h3 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ h3
  linear_combination h1 + h2

theorem sum_be_tail (a : ℕ) {m : ℕ} (h : a ≤ m) :
    ∑ b ∈ Ico a m, be b = (zz a - zz m) / 2 := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm, ih]
    linear_combination (1 / 2) * two_mul_be m

end Central

section SquareRoot

/-- The square root of the number of leaves. -/
noncomputable def rt (t : BinaryTree Unit) : ℝ := √((t.numNodes : ℝ) + 1)

theorem rt_nonneg (t : BinaryTree Unit) : 0 ≤ rt t := Real.sqrt_nonneg _

theorem sum_rt (i : ℕ) : ∑ t ∈ trees i, rt t = catalan i * √((i : ℝ) + 1) := by
  have : ∀ t ∈ trees i, rt t = √((i : ℝ) + 1) := by
    intro t ht
    rw [BinaryTree.mem_treesOfNumNodesEq] at ht
    rw [rt, ht]
  rw [sum_congr rfl this, sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]

theorem be_sqrt_sq (i : ℕ) : 16 * ((i : ℝ) + 1) * (be i * √((i : ℝ) + 1)) ^ 2 = zz i ^ 2 := by
  have h1 := be_eq i
  have h2 : √((i : ℝ) + 1) ^ 2 = (i : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [mul_pow, h2, ← h1]
  ring

theorem sq_mul_sq_of_inv {p u y : ℝ} (hu : p * u = 1) : u ^ 2 * (p * p * y ^ 2) = y ^ 2 := by
  linear_combination y ^ 2 * (p * u + 1) * hu

theorem le_be_sqrt (i : ℕ) : ((i : ℝ) + 1)⁻¹ / 8 ≤ be i * √((i : ℝ) + 1) := by
  have h1 := be_sqrt_sq i
  have h2 := le_zz_sq i
  have hp : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h3 : 0 ≤ be i * √((i : ℝ) + 1) := mul_nonneg (be_nonneg i) (Real.sqrt_nonneg _)
  refine (pow_le_pow_iff_left₀ (by positivity) h3 two_ne_zero).1 ?_
  rw [← h1] at h2
  have hu : ((i : ℝ) + 1) * ((i : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ((i : ℝ) + 1)⁻¹)
  have h5 := sq_mul_sq_of_inv (y := be i * √((i : ℝ) + 1)) hu
  have h6 : (((i : ℝ) + 1)⁻¹ / 8) ^ 2 = ((i : ℝ) + 1)⁻¹ ^ 2 / 64 := by ring
  rw [h6]
  linarith

theorem be_sqrt_le (i : ℕ) : be i * √((i : ℝ) + 1) ≤ ((i : ℝ) + 1)⁻¹ / 4 := by
  have h1 := be_sqrt_sq i
  have h2 := zz_sq_le i
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hp : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h3 : 0 ≤ be i * √((i : ℝ) + 1) := mul_nonneg (be_nonneg i) (Real.sqrt_nonneg _)
  refine (pow_le_pow_iff_left₀ h3 (by positivity) two_ne_zero).1 ?_
  have h5 : zz i ^ 2 * (i + 1) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h2
    linarith
  rw [← h1] at h5
  have hu : ((i : ℝ) + 1) * ((i : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have h4 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ((i : ℝ) + 1)⁻¹)
  have h6 := sq_mul_sq_of_inv (y := be i * √((i : ℝ) + 1)) hu
  have h7 : (((i : ℝ) + 1)⁻¹ / 4) ^ 2 = ((i : ℝ) + 1)⁻¹ ^ 2 / 16 := by ring
  rw [h7]
  linarith

/-- The harmonic number, as a real number. -/
noncomputable def harm (m : ℕ) : ℝ := ∑ i ∈ range (m + 1), ((i : ℝ) + 1)⁻¹

theorem log_le_harm (m : ℕ) : Real.log ((m : ℝ) + 2) ≤ harm m := by
  have h := log_add_one_le_harmonic (m + 1)
  have e : ((harmonic (m + 1) : ℚ) : ℝ) = harm m := by
    rw [harmonic, harm, Rat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  rw [e] at h
  have e2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by
    push_cast
    ring
  rwa [e2] at h

theorem sum_rt_ge (m : ℕ) : 4 ^ (m + 1) * ((m : ℝ) / 8 * harm m - 10 * (m + 1)) ≤
    ∑ ij ∈ antidiagonal m, (∑ t ∈ trees ij.1, rt t) * 4 ^ ij.2 * ((m : ℝ) - 13 * ij.1 - 38) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e1 : (m : ℝ) / 8 * harm m - 10 * (m + 1) =
      ∑ i ∈ range (m + 1), ((m : ℝ) / 8 * ((i : ℝ) + 1)⁻¹ - 10) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, harm]
    push_cast
    ring
  rw [e1, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  dsimp only
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hp : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have e2 : (∑ t ∈ trees i, rt t) * 4 ^ (m - i) = 4 ^ (m + 1) * (be i * √((i : ℝ) + 1)) := by
    rw [sum_rt, be, show m + 1 = (i + 1) + (m - i) by omega, pow_add]
    have hq : (4 : ℝ) ^ (i + 1) * (4 ^ (i + 1))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination (-(catalan i * √((i : ℝ) + 1) * 4 ^ (m - i))) * hq
  rw [e2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right (le_be_sqrt i) hm
  have h2 := mul_le_mul_of_nonneg_right (be_sqrt_le i) (show (0 : ℝ) ≤ 13 * i + 38 by positivity)
  have h3 : ((i : ℝ) + 1)⁻¹ / 4 * (13 * i + 38) ≤ 10 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num), inv_mul_le_iff₀ hp]
    linarith
  calc (m : ℝ) / 8 * ((i : ℝ) + 1)⁻¹ - 10
      ≤ be i * √((i : ℝ) + 1) * m - be i * √((i : ℝ) + 1) * (13 * i + 38) := by linarith
    _ = _ := by ring

/-- Joining branches with `x` and `y` leaves changes the sum of the square roots by at most the
square root of the smaller number. -/
theorem sqrt_join_sq_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (√x + √y - √(x + y)) ^ 2 ≤ x := by
  have hy : 0 ≤ y := hx.trans hxy
  have h1 : √(x + y) ≤ √x + √y := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x)
      (Real.sqrt_nonneg y)]
  have h2 : √y ≤ √(x + y) := Real.sqrt_le_sqrt (by linarith)
  calc (√x + √y - √(x + y)) ^ 2 ≤ √x ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = x := Real.sq_sqrt hx

/-- The squared loss of `rt` at a node with branches of `a` and `b` inner nodes. -/
noncomputable def loss (a b : ℕ) : ℝ :=
  (√((a : ℝ) + 1) + √((b : ℝ) + 1) - √((a : ℝ) + 1 + ((b : ℝ) + 1))) ^ 2

theorem loss_le_left {a b : ℕ} (h : a ≤ b) : loss a b ≤ (a : ℝ) + 1 := by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  exact sqrt_join_sq_le (by positivity) (by linarith)

theorem loss_le_right {a b : ℕ} (h : b ≤ a) : loss a b ≤ (b : ℝ) + 1 := by
  have h1 : (b : ℝ) ≤ a := by exact_mod_cast h
  have h2 := sqrt_join_sq_le (x := (b : ℝ) + 1) (y := (a : ℝ) + 1) (by positivity) (by linarith)
  rw [loss, add_comm (√((a : ℝ) + 1)), add_comm ((a : ℝ) + 1)]
  exact h2

theorem inside_rt (t : BinaryTree Unit) : inside rt t = 0 := by
  rw [inside]
  refine sum_eq_zero fun x hx => ?_
  rw [rt, rt, numNodes_of_mem_nb t x hx, sub_self, sq, mul_zero]

theorem sum_join_rt_zero : ∑ t ∈ trees 0, join rt t = 0 := by
  rw [trees, BinaryTree.treesOfNumNodesEq_zero, sum_singleton, join]

theorem sum_join_rt_trees (i : ℕ) : ∑ t ∈ trees (i + 1), join rt t =
    ∑ ab ∈ antidiagonal i, (catalan ab.1 : ℝ) * catalan ab.2 * loss ab.1 ab.2 := by
  rw [sum_trees_succ]
  refine sum_congr rfl fun ab _ => ?_
  obtain ⟨a, b⟩ := ab
  dsimp only
  have h1 : ∀ l ∈ trees a, ∀ r ∈ trees b, join rt (l △ r) = loss a b := by
    intro l hl r hr
    rw [BinaryTree.mem_treesOfNumNodesEq] at hl hr
    rw [join_node, rt, rt, rt, numNodes_node, hl, hr, loss]
    push_cast
    rw [show (a : ℝ) + b + 1 + 1 = (a : ℝ) + 1 + ((b : ℝ) + 1) by ring]
  have h2 : ∀ l ∈ trees a, ∑ r ∈ trees b, join rt (l △ r) = catalan b * loss a b := by
    intro l hl
    rw [sum_congr rfl fun r hr => h1 l hl r hr, sum_const,
      BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]
  rw [sum_congr rfl h2, sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul,
    mul_assoc]

theorem sum_join_rt_succ (i : ℕ) : (∑ t ∈ trees (i + 1), join rt t) / 4 ^ (i + 1 + 1) =
    ∑ ab ∈ antidiagonal i, be ab.1 * be ab.2 * loss ab.1 ab.2 := by
  rw [sum_join_rt_trees, sum_div]
  refine sum_congr rfl fun ab hab => ?_
  obtain ⟨a, b⟩ := ab
  rw [mem_antidiagonal] at hab
  dsimp only at hab ⊢
  rw [be, be, show i + 1 + 1 = (a + 1) + (b + 1) by omega, pow_add]
  ring

theorem loss_comm (a b : ℕ) : loss a b = loss b a := by
  rw [loss, loss, add_comm (√((a : ℝ) + 1)), add_comm ((a : ℝ) + 1)]

theorem loss_nonneg (a b : ℕ) : 0 ≤ loss a b := sq_nonneg _

theorem half_double_sum_le (m : ℕ) : ∑ a ∈ range m, ∑ b ∈ range m,
    (if a ≤ b then be a * be b * ((a : ℝ) + 1) else 0) ≤ harm m / 8 := by
  have h1 : ∀ a ∈ range m, ∑ b ∈ range m, (if a ≤ b then be a * be b * ((a : ℝ) + 1) else 0) ≤
      ((a : ℝ) + 1)⁻¹ / 8 := by
    intro a ha
    rw [mem_range] at ha
    have hp : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have e : (range m).filter (fun b => a ≤ b) = Ico a m := by
      ext b
      rw [mem_filter, mem_range, mem_Ico, and_comm]
    rw [← sum_filter, e]
    have e2 : ∑ b ∈ Ico a m, be a * be b * ((a : ℝ) + 1) =
        zz a / 4 * ((zz a - zz m) / 2) := by
      rw [← sum_be_tail a ha.le, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [← be_eq a]
      ring
    rw [e2]
    have h2 := zz_pos a
    have h3 := zz_pos m
    have h4 := zz_sq_le a
    have h5 : zz a ^ 2 * (a + 1) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h4
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      linarith
    have h6 : zz a ^ 2 ≤ ((a : ℝ) + 1)⁻¹ := by
      rw [← one_div, le_div_iff₀ hp]
      exact h5
    nlinarith [mul_pos h2 h3]
  refine (sum_le_sum h1).trans ?_
  rw [← sum_div, harm, sum_range_succ]
  have : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- **The energy of the square root,** up to the factor `4 ^ (m + 1)`. -/
theorem sum_join_rt_le (m : ℕ) : ∑ ij ∈ antidiagonal m,
    2 * (∑ t ∈ trees ij.1, (inside rt t + 2 * join rt t)) * 4 ^ ij.2 ≤ 4 ^ (m + 1) * harm m := by
  have e1 : ∀ i, ∑ t ∈ trees i, (inside rt t + 2 * join rt t) = 2 * ∑ t ∈ trees i, join rt t := by
    intro i
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by rw [inside_rt, zero_add]
  simp only [e1]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e2 : ∑ k ∈ range m.succ, 2 * (2 * ∑ t ∈ trees k, join rt t) * (4 : ℝ) ^ (m - k) =
      4 ^ (m + 1) * (4 * ∑ k ∈ range (m + 1), (∑ t ∈ trees k, join rt t) / 4 ^ (k + 1)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show m + 1 = (k + 1) + (m - k) by omega, pow_add]
    have hq : (4 : ℝ) ^ (k + 1) * (4 ^ (k + 1))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination (-(4 * (∑ t ∈ trees k, join rt t) * 4 ^ (m - k))) * hq
  dsimp only
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_range_succ', sum_join_rt_zero, zero_div, add_zero]
  simp only [sum_join_rt_succ]
  have e3 : ∑ i ∈ range m, ∑ ab ∈ antidiagonal i, be ab.1 * be ab.2 * loss ab.1 ab.2 =
      ∑ a ∈ range m, ∑ b ∈ range (m - a), be a * be b * loss a b := by
    rw [← sum_range_diag_flip m fun a b => be a * be b * loss a b]
    exact sum_congr rfl fun i _ =>
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => be a * be b * loss a b) i
  have h0 : ∀ a b, 0 ≤ be a * be b * loss a b := fun a b =>
    mul_nonneg (mul_nonneg (be_nonneg a) (be_nonneg b)) (loss_nonneg a b)
  have h1 : ∑ a ∈ range m, ∑ b ∈ range (m - a), be a * be b * loss a b ≤
      ∑ a ∈ range m, ∑ b ∈ range m, be a * be b * loss a b :=
    sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le m a))
      fun b _ _ => h0 a b
  have h2 : ∑ a ∈ range m, ∑ b ∈ range m, be a * be b * loss a b ≤
      ∑ a ∈ range m, ∑ b ∈ range m, (if a ≤ b then be a * be b * ((a : ℝ) + 1) else 0) +
        ∑ a ∈ range m, ∑ b ∈ range m, (if b ≤ a then be b * be a * ((b : ℝ) + 1) else 0) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    have hab : 0 ≤ be a * be b := mul_nonneg (be_nonneg a) (be_nonneg b)
    have hba : 0 ≤ be b * be a := mul_nonneg (be_nonneg b) (be_nonneg a)
    rcases le_total a b with h | h
    · rw [if_pos h]
      refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (loss_le_left h) hab) ?_
      split_ifs
      · exact mul_nonneg hba (by positivity)
      · exact le_rfl
    · rw [if_pos h, mul_comm (be b) (be a)]
      refine le_add_of_nonneg_of_le ?_ (mul_le_mul_of_nonneg_left (loss_le_right h) hab)
      split_ifs
      · exact mul_nonneg hab (by positivity)
      · exact le_rfl
  have h3 : ∑ a ∈ range m, ∑ b ∈ range m, (if b ≤ a then be b * be a * ((b : ℝ) + 1) else 0) =
      ∑ a ∈ range m, ∑ b ∈ range m, (if a ≤ b then be a * be b * ((a : ℝ) + 1) else 0) :=
    sum_comm
  have h4 := half_double_sum_le m
  rw [e3]
  linarith

end SquareRoot

end SlowWalksOnTriangulations
