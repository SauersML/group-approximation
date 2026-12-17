/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.TwoDoors
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# The numbers of a walk on a free product: inequalities between partial sums

The notation is that of `TwoDoors.lean`. Only partial sums `f_M(z) = ∑_{n ≤ M} f n * z ^ n` are used. The
recursion of `H` gives `H_k = B_k * U + α * z * U * H_{k+1}`. Hence the partial sums of the return series
of the free product are bounded on both sides by truncated sums `U * ∑ B_k * (α * z * U) ^ k`
(`TwoDoors.H_le`, `TwoDoors.le_H`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace EverySpectralRadius

/-! ### Sums over ranges -/

/-- A sum of nonnegative numbers grows with the range. -/
theorem sum_range_le_of_le {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ range m, g k ≤ ∑ k ∈ range n, g k := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [sum_range_succ]
    linarith [hg n]

theorem sum_antidiagonal_range (F : ℕ → ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ range (M + 1), ∑ x ∈ antidiagonal n, F x.1 x.2 =
      ∑ a ∈ range (M + 1), ∑ b ∈ range (M + 1 - a), F a b := by
  rw [← Finset.sum_range_diag_flip (M + 1) F]
  exact sum_congr rfl fun n _ => Finset.Nat.sum_antidiagonal_eq_sum_range_succ F n

/-- A triangle lies in a square. -/
theorem sum_antidiagonal_le {F : ℕ → ℕ → ℝ} (hF : ∀ a b, 0 ≤ F a b) (M : ℕ) :
    ∑ n ∈ range (M + 1), ∑ x ∈ antidiagonal n, F x.1 x.2 ≤
      ∑ a ∈ range (M + 1), ∑ b ∈ range (M + 1), F a b := by
  rw [sum_antidiagonal_range F M]
  exact sum_le_sum fun a _ => sum_range_le_of_le (hF a) (Nat.sub_le _ _)

/-- A rectangle lies in a triangle. -/
theorem le_sum_antidiagonal {F : ℕ → ℕ → ℝ} (hF : ∀ a b, 0 ≤ F a b) (M L : ℕ) :
    ∑ a ∈ range (M + 1), ∑ b ∈ range (L + 1), F a b ≤
      ∑ n ∈ range (M + L + 1), ∑ x ∈ antidiagonal n, F x.1 x.2 := by
  rw [sum_antidiagonal_range F (M + L)]
  have h1 : ∑ a ∈ range (M + 1), ∑ b ∈ range (L + 1), F a b ≤
      ∑ a ∈ range (M + 1), ∑ b ∈ range (M + L + 1 - a), F a b := by
    refine sum_le_sum fun a ha => sum_range_le_of_le (hF a) ?_
    have := mem_range.1 ha
    omega
  have h2 : ∀ a, 0 ≤ ∑ b ∈ range (M + L + 1 - a), F a b := fun a => sum_nonneg fun b _ => hF a b
  exact h1.trans (sum_range_le_of_le h2 (by omega))

/-! ### Partial sums of power series -/

/-- The partial sum `∑_{n ≤ M} f n * z ^ n`. -/
noncomputable def partialEval (f : ℕ → ℝ) (M : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ range (M + 1), f n * z ^ n

/-- The partial sum of `z` times the product of two power series. -/
noncomputable def convEval (f g : ℕ → ℝ) (M : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ range (M + 1), ∑ x ∈ antidiagonal n, f x.1 * g x.2 * z ^ (x.1 + x.2 + 1)

/-- The sum `a * ∑_{j < K} b (k + j) * (c * a) ^ j`. -/
noncomputable def geomTail (b : ℕ → ℝ) (k K : ℕ) (c a : ℝ) : ℝ :=
  a * ∑ j ∈ range K, b (k + j) * (c * a) ^ j

section Series

variable {f g : ℕ → ℝ} {R x z : ℝ}

theorem partialEval_zero (f : ℕ → ℝ) (z : ℝ) : partialEval f 0 z = f 0 := by
  simp [partialEval]

theorem partialEval_succ (f : ℕ → ℝ) (M : ℕ) (z : ℝ) :
    partialEval f (M + 1) z = f 0 + ∑ n ∈ range (M + 1), f (n + 1) * z ^ (n + 1) := by
  rw [partialEval, sum_range_succ', pow_zero, mul_one, add_comm]

theorem partialEval_sub (f : ℕ → ℝ) (M : ℕ) (x R : ℝ) :
    partialEval f M x - partialEval f M R = ∑ n ∈ range (M + 1), f n * (x ^ n - R ^ n) := by
  simp only [partialEval, ← sum_sub_distrib, ← mul_sub]

theorem pow_sub_pow_nonneg (hR : 0 ≤ R) (hx : R ≤ x) (n : ℕ) : 0 ≤ x ^ n - R ^ n :=
  sub_nonneg.2 (pow_le_pow_left₀ hR hx n)

theorem partialEval_nonneg (hf : ∀ n, 0 ≤ f n) (M : ℕ) (hz : 0 ≤ z) : 0 ≤ partialEval f M z :=
  sum_nonneg fun n _ => mul_nonneg (hf n) (pow_nonneg hz n)

theorem partialEval_le (hf : ∀ n, 0 ≤ f n) {M L : ℕ} (h : M ≤ L) (hz : 0 ≤ z) :
    partialEval f M z ≤ partialEval f L z :=
  sum_range_le_of_le (g := fun n => f n * z ^ n) (fun n => mul_nonneg (hf n) (pow_nonneg hz n))
    (Nat.succ_le_succ h)

theorem first_le_partialEval (hf : ∀ n, 0 ≤ f n) (M : ℕ) (hz : 0 ≤ z) :
    f 0 ≤ partialEval f M z := by
  rw [← partialEval_zero f z]
  exact partialEval_le hf (Nat.zero_le M) hz

theorem partialEval_sub_nonneg (hf : ∀ n, 0 ≤ f n) (M : ℕ) (hR : 0 ≤ R) (hx : R ≤ x) :
    0 ≤ partialEval f M x - partialEval f M R := by
  rw [partialEval_sub]
  exact sum_nonneg fun n _ => mul_nonneg (hf n) (pow_sub_pow_nonneg hR hx n)

theorem partialEval_sub_le (hf : ∀ n, 0 ≤ f n) (hfg : ∀ n, f n ≤ g n) {M L : ℕ} (h : M ≤ L)
    (hR : 0 ≤ R) (hx : R ≤ x) :
    partialEval f M x - partialEval f M R ≤ partialEval g L x - partialEval g L R := by
  have hw := pow_sub_pow_nonneg hR hx
  rw [partialEval_sub f, partialEval_sub g]
  have h1 : ∑ n ∈ range (M + 1), f n * (x ^ n - R ^ n) ≤
      ∑ n ∈ range (M + 1), g n * (x ^ n - R ^ n) :=
    sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hfg n) (hw n)
  have h2 : ∀ n, 0 ≤ g n * (x ^ n - R ^ n) := fun n =>
    mul_nonneg ((hf n).trans (hfg n)) (hw n)
  exact h1.trans (sum_range_le_of_le h2 (Nat.succ_le_succ h))

theorem sum_sum_eq (f g : ℕ → ℝ) (M L : ℕ) (z : ℝ) :
    ∑ a ∈ range (M + 1), ∑ b ∈ range (L + 1), f a * g b * z ^ (a + b + 1) =
      z * (partialEval f M z * partialEval g L z) := by
  unfold partialEval
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem convEval_le (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (M : ℕ) (hz : 0 ≤ z) :
    convEval f g M z ≤ z * (partialEval f M z * partialEval g M z) := by
  rw [← sum_sum_eq]
  exact sum_antidiagonal_le (F := fun a b => f a * g b * z ^ (a + b + 1))
    (fun a b => mul_nonneg (mul_nonneg (hf a) (hg b)) (pow_nonneg hz _)) M

theorem le_convEval (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (M L : ℕ) (hz : 0 ≤ z) :
    z * (partialEval f M z * partialEval g L z) ≤ convEval f g (M + L) z := by
  rw [← sum_sum_eq]
  exact le_sum_antidiagonal (F := fun a b => f a * g b * z ^ (a + b + 1))
    (fun a b => mul_nonneg (mul_nonneg (hf a) (hg b)) (pow_nonneg hz _)) M L

theorem convEval_sub_le (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (M : ℕ) (hR : 0 ≤ R)
    (hx : R ≤ x) :
    convEval f g M x - convEval f g M R ≤
      x * (partialEval f M x * partialEval g M x) -
        R * (partialEval f M R * partialEval g M R) := by
  have h := sum_antidiagonal_le (F := fun a b => f a * g b * (x ^ (a + b + 1) - R ^ (a + b + 1)))
    (fun a b => mul_nonneg (mul_nonneg (hf a) (hg b)) (pow_sub_pow_nonneg hR hx _)) M
  simp only [mul_sub, sum_sub_distrib] at h
  rw [sum_sum_eq f g M M x, sum_sum_eq f g M M R] at h
  exact h

theorem geomTail_zero (b : ℕ → ℝ) (k : ℕ) (c a : ℝ) : geomTail b k 0 c a = 0 := by
  simp [geomTail]

theorem geomTail_succ (b : ℕ → ℝ) (k K : ℕ) (c a : ℝ) :
    geomTail b k (K + 1) c a = b k * a + c * (a * geomTail b (k + 1) K c a) := by
  have h : ∑ j ∈ range K, b (k + (j + 1)) * (c * a) ^ (j + 1) =
      c * a * ∑ j ∈ range K, b (k + 1 + j) * (c * a) ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show k + (j + 1) = k + 1 + j by omega]
    ring
  unfold geomTail
  rw [sum_range_succ' _ K, h, add_zero, pow_zero]
  ring

theorem mul_geomTail (b : ℕ → ℝ) (k K : ℕ) (c a : ℝ) :
    c * geomTail b k K c a = ∑ j ∈ range K, b (k + j) * (c * a) ^ (j + 1) := by
  unfold geomTail
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun j _ => by ring

end Series

/-- Products are monotone in the pair (value, increment). -/
theorem pair_mul {b b' h h' a a' g g' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b' - b) (hh : 0 ≤ h)
    (hh' : 0 ≤ h' - h) (h1 : b ≤ a) (h2 : b' - b ≤ a' - a) (h3 : h ≤ g) (h4 : h' - h ≤ g' - g) :
    b * h ≤ a * g ∧ b' * h' - b * h ≤ a' * g' - a * g := by
  have t1 := mul_le_mul h1 h4 hh' (hb.trans h1)
  have t2 := mul_le_mul h2 h3 hh (hb'.trans h2)
  have t3 := mul_le_mul h2 h4 hh' (hb'.trans h2)
  exact ⟨mul_le_mul h1 h3 hh (hb.trans h1), by linarith⟩

/-! ### The two doors -/

section Doors

variable {p : ℕ → ℝ} {α : Bool → ℝ} {B u : Bool → ℕ → ℝ} {H : Bool → ℕ → ℕ → ℝ}

theorem TwoDoors.p_nonneg (D : TwoDoors p α B u H) (n : ℕ) : 0 ≤ p n := by
  rw [← D.H_zero true n]
  exact D.H_nonneg true 0 n

theorem TwoDoors.u_le (D : TwoDoors p α B u H) (i : Bool) (n : ℕ) : u i n ≤ p n := by
  cases n with
  | zero => rw [D.u_zero, D.p_zero]
  | succ n =>
    have h : 0 ≤ ∑ x ∈ antidiagonal n, u i x.1 * H i (0 + 1) x.2 :=
      sum_nonneg fun x _ => mul_nonneg (D.u_nonneg i x.1) (D.H_nonneg i (0 + 1) x.2)
    rw [← D.H_zero i (n + 1), D.H_succ, D.B_zero, one_mul]
    linarith [mul_nonneg (D.α_pos i).le h]

/-- The recursion for the partial sums. -/
theorem TwoDoors.eval_H (D : TwoDoors p α B u H) (i : Bool) (k M : ℕ) (z : ℝ) :
    partialEval (H i k) (M + 1) z =
      B i k * partialEval (u i) (M + 1) z + α i * convEval (u i) (H i (k + 1)) M z := by
  have h : ∑ n ∈ range (M + 1), H i k (n + 1) * z ^ (n + 1) =
      B i k * ∑ n ∈ range (M + 1), u i (n + 1) * z ^ (n + 1) +
        α i * convEval (u i) (H i (k + 1)) M z := by
    unfold convEval
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    have h' : ∑ x ∈ antidiagonal n, u i x.1 * H i (k + 1) x.2 * z ^ (x.1 + x.2 + 1) =
        (∑ x ∈ antidiagonal n, u i x.1 * H i (k + 1) x.2) * z ^ (n + 1) := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [mem_antidiagonal.1 hx]
    rw [h', D.H_succ]
    ring
  rw [partialEval_succ (H i k), partialEval_succ (u i), D.H_start, D.u_zero, h]
  ring

/-- The upper bound, for the values at `R` and for the increments between `R` and `x`. -/
theorem TwoDoors.H_le (D : TwoDoors p α B u H) (i : Bool) {R x : ℝ} (hR : 0 ≤ R) (hx : R ≤ x)
    (L M : ℕ) : M ≤ L → ∀ k,
      partialEval (H i k) M R ≤
        geomTail (B i) k (M + 1) (α i * R) (partialEval (u i) L R) ∧
      partialEval (H i k) M x - partialEval (H i k) M R ≤
        geomTail (B i) k (M + 1) (α i * x) (partialEval (u i) L x) -
          geomTail (B i) k (M + 1) (α i * R) (partialEval (u i) L R) := by
  have hα := (D.α_pos i).le
  have hu := D.u_nonneg i
  induction M with
  | zero =>
    intro _ k
    have h1 : 1 ≤ partialEval (u i) L R :=
      (D.u_zero i).symm.le.trans (first_le_partialEval hu L hR)
    have h2 := mul_le_mul_of_nonneg_left h1 (D.B_nonneg i k)
    have h3 := mul_nonneg (D.B_nonneg i k) (partialEval_sub_nonneg hu L hR hx)
    rw [geomTail_succ _ _ _ (α i * R), geomTail_succ _ _ _ (α i * x), geomTail_zero,
      geomTail_zero, partialEval_zero _ R, partialEval_zero _ x, D.H_start]
    constructor <;> linarith
  | succ M ih =>
    intro hM k
    have hML : M ≤ L := by omega
    have hh := D.H_nonneg i (k + 1)
    have hB := D.B_nonneg i k
    obtain ⟨a1, a2⟩ := ih hML (k + 1)
    have n1 := partialEval_nonneg hu M hR
    have n2 := partialEval_sub_nonneg hu M hR hx
    have n3 := partialEval_nonneg hh M hR
    have n4 := partialEval_sub_nonneg hh M hR hx
    have n5 : 0 ≤ partialEval (u i) M x * partialEval (H i (k + 1)) M x -
        partialEval (u i) M R * partialEval (H i (k + 1)) M R :=
      sub_nonneg.2 (mul_le_mul (sub_nonneg.1 n2) (sub_nonneg.1 n4) n3
        (partialEval_nonneg hu M (hR.trans hx)))
    obtain ⟨b1, b2⟩ := pair_mul n1 n2 n3 n4 (partialEval_le hu hML hR)
      (partialEval_sub_le hu (fun n => le_refl (u i n)) hML hR hx) a1 a2
    obtain ⟨c1, c2⟩ := pair_mul hR (sub_nonneg.2 hx) (mul_nonneg n1 n3) n5 le_rfl le_rfl b1 b2
    have d1 := mul_le_mul_of_nonneg_left ((convEval_le hu hh M hR).trans c1) hα
    have d2 := mul_le_mul_of_nonneg_left ((convEval_sub_le hu hh M hR hx).trans c2) hα
    have e1 := mul_le_mul_of_nonneg_left (partialEval_le hu hM hR) hB
    have e2 := mul_le_mul_of_nonneg_left
      (partialEval_sub_le hu (fun n => le_refl (u i n)) hM hR hx) hB
    rw [D.eval_H i k M R, D.eval_H i k M x, geomTail_succ _ _ _ (α i * R),
      geomTail_succ _ _ _ (α i * x)]
    constructor
    · linarith
    · linarith

/-- The lower bound. -/
theorem TwoDoors.le_H (D : TwoDoors p α B u H) (i : Bool) {z : ℝ} (hz : 0 ≤ z) (M K : ℕ) :
    ∀ k, ∃ L, geomTail (B i) k K (α i * z) (partialEval (u i) M z) ≤
      partialEval (H i k) L z := by
  have hα := (D.α_pos i).le
  have hu := D.u_nonneg i
  induction K with
  | zero =>
    intro k
    refine ⟨0, ?_⟩
    rw [geomTail_zero]
    exact partialEval_nonneg (D.H_nonneg i k) 0 hz
  | succ K ih =>
    intro k
    obtain ⟨L, hL⟩ := ih (k + 1)
    refine ⟨M + L + 1, ?_⟩
    have h1 := le_convEval hu (D.H_nonneg i (k + 1)) M L hz
    have h2 := mul_le_mul_of_nonneg_left hL (mul_nonneg hz (partialEval_nonneg hu M hz))
    have h3 := mul_le_mul_of_nonneg_left (partialEval_le hu (by omega : M ≤ M + L + 1) hz)
      (D.B_nonneg i k)
    have h4 := mul_le_mul_of_nonneg_left h1 hα
    have h5 := mul_le_mul_of_nonneg_left h2 hα
    rw [geomTail_succ, D.eval_H]
    linarith

end Doors

end EverySpectralRadius
