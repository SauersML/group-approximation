/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimit.TwoDoors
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
# One of two doors is used seldom (numbers only)

`p n` is the chance that a walk on a free product `M false * M true` is at home at time `n`, `B i k`
is the chance that the walk on the factor `M i` is at home at time `k`, and `α i` is the chance to
choose the factor `i` in one step. `u i n` is the chance to be at home at time `n` without having used
door `i` at home, and `H i k n` is the chance to be at home after `n` steps of the walk on the free
product followed by `k` steps of the walk on the factor `i`. So `α i * H i 1 n` is the chance to be at
home at time `n + 1` with a last step through door `i`.

## The proof

Only partial sums `f_M(z) = ∑_{n ≤ M} f n * z ^ n` are used.

* The recursion of `H` gives `H_k = B_k * U + α * z * U * H_{k+1}`. Hence `P` is bounded on both sides
  by truncated sums `U * ∑ B_k * (α * z * U) ^ k` (`TwoDoors.H_le`, `TwoDoors.le_H`). The upper bound
  holds for the values at `R` and also for the differences between `x ≥ R` and `R`.
* If the partial sums of `P` are bounded at `z > 0`, then `α i * z * U_i(z) ≤ 1` for the factor whose
  series diverges beyond `1`. The balance of the weights then gives the same for the other factor
  (`TwoDoors.bounds`). So the set `Z` of these `z` is bounded and contains its supremum `R`.
* If the door of the other factor has a share of at least `θ` in all cases from some time on, then
  the partial sums of `P` are bounded at some `x > R` too, because the series of the other factor
  grows with slope at most `5 / 6 * θ` near `1` (`TwoDoors.extend`). This is a contradiction.
-/

@[expose] public section

set_option autoImplicit false


open Finset

namespace RatioLimit

/-! ### Sums over ranges -/

/-- A sum of nonnegative numbers grows with the range. -/
theorem sum_range_le_of_le {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ range m, g k ≤ ∑ k ∈ range n, g k := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [sum_range_succ]
    linarith [hg n]

/-- If `f ≤ g` from `N` on, then the sums of `f` exceed those of `g` at most by the first `N`
terms. -/
theorem sum_range_le_add {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) {N : ℕ}
    (h : ∀ n, N ≤ n → f n ≤ g n) (K : ℕ) :
    ∑ n ∈ range K, f n ≤ ∑ n ∈ range N, f n + ∑ n ∈ range K, g n := by
  have h0 : ∀ L, 0 ≤ ∑ n ∈ range L, g n := fun L => sum_nonneg fun n _ => hg n
  rcases le_total K N with hK | hK
  · linarith [sum_range_le_of_le hf hK, h0 K]
  · induction K, hK using Nat.le_induction with
    | base => linarith [h0 N]
    | succ K hK ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith [h K hK]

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

@[fun_prop]
theorem continuous_partialEval (f : ℕ → ℝ) (M : ℕ) : Continuous fun z => partialEval f M z := by
  unfold partialEval
  exact continuous_finsetSum _ fun n _ => by fun_prop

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

theorem mul_geomTail_first (b : ℕ → ℝ) (K : ℕ) (c a : ℝ) :
    c * geomTail b 0 K c a = c * a * ∑ j ∈ range K, b j * (c * a) ^ j := by
  simp only [geomTail, zero_add]
  ring

end Series

/-- Products are monotone in the pair (value, increment). -/
theorem pair_mul {b b' h h' a a' g g' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b' - b) (hh : 0 ≤ h)
    (hh' : 0 ≤ h' - h) (h1 : b ≤ a) (h2 : b' - b ≤ a' - a) (h3 : h ≤ g) (h4 : h' - h ≤ g' - g) :
    b * h ≤ a * g ∧ b' * h' - b * h ≤ a' * g' - a * g := by
  have t1 := mul_le_mul h1 h4 hh' (hb.trans h1)
  have t2 := mul_le_mul h2 h3 hh (hb'.trans h2)
  have t3 := mul_le_mul h2 h4 hh' (hb'.trans h2)
  exact ⟨mul_le_mul h1 h3 hh (hb.trans h1), by linarith⟩

/-- A power grows by at most `k * r * (1 + r) ^ k` between `y ≤ 1` and `y + r`. -/
theorem add_pow_sub_pow_le {y r : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1) (hr : 0 ≤ r) (k : ℕ) :
    (y + r) ^ k - y ^ k ≤ (k : ℝ) * r * (1 + r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : y ^ k ≤ 1 := pow_le_one₀ hy0 hy
    have h2 : 1 ≤ (1 + r) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h3 : (y + r) * ((y + r) ^ k - y ^ k) ≤ (1 + r) * ((k : ℝ) * r * (1 + r) ^ k) :=
      mul_le_mul (by linarith) ih (pow_sub_pow_nonneg hy0 (by linarith) k) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h1 hr
    have h5 := mul_le_mul_of_nonneg_left h2 hr
    have h6 : (y + r) ^ (k + 1) - y ^ (k + 1) = (y + r) * ((y + r) ^ k - y ^ k) + r * y ^ k := by
      ring
    have h7 : ((k + 1 : ℕ) : ℝ) * r * (1 + r) ^ (k + 1) =
        (1 + r) * ((k : ℝ) * r * (1 + r) ^ k) + r * (1 + r) ^ (k + 1) := by
      push_cast
      ring
    rw [h6, h7]
    linarith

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

/-- What is true at every `z > 0` at which the return series of the free product converges. -/
theorem TwoDoors.bounds (D : TwoDoors p α B u H) (i : Bool) (hsum : ∀ j, Summable (B j))
    (hbal : α i * ∑' k, B (!i) k = α (!i) * ∑' k, B i k)
    (hA : ∀ y : ℝ, 1 < y → ¬ Summable fun k => B i k * y ^ k)
    {z c : ℝ} (hz : 0 < z) (hc : ∀ M, partialEval p M z ≤ c) :
    (∀ M, α i * z * partialEval p M z ≤ ∑' k, B i k) ∧
      ∀ M, α (!i) * z * partialEval (u (!i)) M z ≤ 1 := by
  have hp : ∀ j, H j 0 = p := fun j => funext (D.H_zero j)
  have hU : ∀ j M, 1 ≤ partialEval (u j) M z := fun j M =>
    (D.u_zero j).symm.le.trans (first_le_partialEval (D.u_nonneg j) M hz.le)
  have hαz : ∀ j, 0 < α j * z := fun j => mul_pos (D.α_pos j) hz
  have hy0 : ∀ j M, 0 ≤ α j * z * partialEval (u j) M z := fun j M =>
    mul_nonneg (hαz j).le (partialEval_nonneg (D.u_nonneg j) M hz.le)
  have hS0 : ∀ j M K, 0 ≤ ∑ k ∈ range K, B j k * (α j * z * partialEval (u j) M z) ^ k :=
    fun j M K => sum_nonneg fun k _ => mul_nonneg (D.B_nonneg j k) (pow_nonneg (hy0 j M) k)
  have h1 : ∀ M, α i * z * partialEval (u i) M z ≤ 1 := by
    intro M
    by_contra! h
    refine hA _ h (summable_of_sum_range_le (c := c)
      (fun k => mul_nonneg (D.B_nonneg i k) (pow_nonneg (hy0 i M) k)) fun K => ?_)
    obtain ⟨L, hL⟩ := D.le_H i hz.le M K 0
    rw [hp] at hL
    simp only [geomTail, zero_add] at hL
    exact (le_mul_of_one_le_left (hS0 i M K) (hU i M)).trans (hL.trans (hc L))
  have h4 : ∀ M, α i * z * partialEval p M z ≤ ∑' k, B i k := by
    intro M
    have h := (D.H_le i hz.le le_rfl M M le_rfl 0).1
    rw [hp] at h
    have h5 := mul_le_mul_of_nonneg_left h (hαz i).le
    rw [mul_geomTail_first] at h5
    have h6 : ∑ k ∈ range (M + 1), B i k * (α i * z * partialEval (u i) M z) ^ k ≤
        ∑ k ∈ range (M + 1), B i k :=
      sum_le_sum fun k _ =>
        mul_le_of_le_one_right (D.B_nonneg i k) (pow_le_one₀ (hy0 i M) (h1 M))
    have h7 := (hsum i).sum_le_tsum (range (M + 1)) fun k _ => D.B_nonneg i k
    exact h5.trans ((mul_le_of_le_one_left (hS0 i M (M + 1)) (h1 M)).trans (h6.trans h7))
  refine ⟨h4, fun M => ?_⟩
  by_contra! h
  have hy : 0 < α (!i) * z * partialEval (u (!i)) M z := by linarith
  have h5 : ∑' k, B (!i) k ≤ (∑' k, B (!i) k) / (α (!i) * z * partialEval (u (!i)) M z) := by
    refine Real.tsum_le_of_sum_range_le (D.B_nonneg (!i)) fun K => ?_
    obtain ⟨L, hL⟩ := D.le_H (!i) hz.le M K 0
    rw [hp] at hL
    have e1 := mul_le_mul_of_nonneg_left hL (hαz (!i)).le
    rw [mul_geomTail_first] at e1
    have e2 : ∑ k ∈ range K, B (!i) k ≤
        ∑ k ∈ range K, B (!i) k * (α (!i) * z * partialEval (u (!i)) M z) ^ k :=
      sum_le_sum fun k _ => le_mul_of_one_le_right (D.B_nonneg (!i) k) (one_le_pow₀ h.le)
    have e3 := mul_le_mul_of_nonneg_left e2 hy.le
    have e4 : α (!i) * z * partialEval p L z ≤ ∑' k, B (!i) k := by
      have e5 := mul_le_mul_of_nonneg_left (h4 L) (D.α_pos (!i)).le
      rw [← hbal] at e5
      exact le_of_mul_le_mul_left (by linarith) (D.α_pos i)
    rw [le_div_iff₀ hy, mul_comm]
    exact e3.trans (e1.trans e4)
  have h6 : 1 ≤ ∑' k, B (!i) k := by
    have h7 := (hsum (!i)).sum_le_tsum (range 1) fun k _ => D.B_nonneg (!i) k
    rwa [sum_range_one, D.B_zero] at h7
  rw [le_div_iff₀ hy] at h5
  have h8 := mul_lt_mul_of_pos_left h (by linarith : (0 : ℝ) < ∑' k, B (!i) k)
  linarith

/-- If door `j` has a share of at least `θ` in all cases from time `N` on, and the series of the
factor `j` has a derivative of at most `5 / 6 * θ` near `1`, then the return series converges
beyond `R`. -/
theorem TwoDoors.extend (D : TwoDoors p α B u H) (j : Bool) {R c σ θ : ℝ} {N : ℕ} (hR : 0 < R)
    (hc : ∀ M, partialEval p M R ≤ c) (hy : ∀ M, α j * R * partialEval (u j) M R ≤ 1)
    (hθ : 0 < θ) (hσ : 0 < σ) (hs : Summable fun k : ℕ => (k : ℝ) * B j k * (1 + σ) ^ k)
    (hs' : ∑' k : ℕ, (k : ℝ) * B j k * (1 + σ) ^ k ≤ 5 / 6 * θ)
    (hN : ∀ n, N ≤ n → θ * p (n + 1) ≤ α j * H j 1 n) :
    ∃ x, R < x ∧ ∃ c, ∀ M, partialEval p M x ≤ c := by
  have hu := D.u_nonneg j
  have hα := D.α_pos j
  have hH := D.H_nonneg j 1
  -- the choice of `x = R * (1 + e)`
  obtain ⟨e, he, hE⟩ : ∃ e : ℝ, 0 < e ∧
      ∑ n ∈ range N, p (n + 1) * ((R * (1 + e)) ^ (n + 1) - R ^ (n + 1)) + e * (1 + σ / 2) <
        σ / 16 := by
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ e, G e =
        ∑ n ∈ range N, p (n + 1) * ((R * (1 + e)) ^ (n + 1) - R ^ (n + 1)) + e * (1 + σ / 2) :=
      ⟨_, fun _ => rfl⟩
    have hcont : Continuous G := by
      rw [funext hG]
      fun_prop
    have h0 : G 0 = 0 := by
      rw [hG]
      simp
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hcont 0 (σ / 16) (by linarith)
    have h1 := h (δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      linarith)
    rw [h0, Real.dist_eq, sub_zero] at h1
    refine ⟨δ / 2, by linarith, ?_⟩
    rw [← hG]
    exact (le_abs_self _).trans_lt h1
  obtain ⟨x, hxe⟩ : ∃ x, x = R * (1 + e) := ⟨_, rfl⟩
  rw [← hxe] at hE
  have hRe := mul_pos hR he
  have hx : R < x := by
    rw [hxe]
    linarith
  have hw := pow_sub_pow_nonneg hR.le hx.le
  have hF : 0 ≤ ∑ n ∈ range N, p (n + 1) * (x ^ (n + 1) - R ^ (n + 1)) :=
    sum_nonneg fun n _ => mul_nonneg (D.p_nonneg _) (hw _)
  have he2 : 0 < e * (1 + σ / 2) := mul_pos he (by linarith)
  have he1 : 0 ≤ 1 + e := by linarith
  have key : ∀ M, partialEval p M x - partialEval p M R ≤ σ / 2 := by
    intro M
    induction M with
    | zero =>
      rw [partialEval_zero, partialEval_zero]
      linarith
    | succ M ih =>
      have hτ := partialEval_sub_nonneg D.p_nonneg M hR.le hx.le
      have hv := partialEval_sub_le hu (D.u_le j) (le_refl M) hR.le hx.le
      obtain ⟨τ, hτe⟩ : ∃ τ, τ = partialEval p M x - partialEval p M R := ⟨_, rfl⟩
      rw [← hτe] at ih hτ hv
      obtain ⟨r, hr⟩ : ∃ r, r = e + (1 + e) * τ := ⟨_, rfl⟩
      have hr0 : 0 ≤ r := by linarith [mul_nonneg he1 hτ]
      have hr1 : r ≤ σ / 2 + e * (1 + σ / 2) := by linarith [mul_le_mul_of_nonneg_left ih he1]
      have hrσ : r ≤ σ := by linarith
      -- the argument of the series of the factor `j` at `x` exceeds the one at `R` by at most `r`
      have hU1 : 1 ≤ partialEval (u j) M R :=
        (D.u_zero j).symm.le.trans (first_le_partialEval hu M hR.le)
      have hαR := mul_pos hα hR
      have hβ : α j * R ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hU1 hαR.le, hy M]
      have hy0 : 0 ≤ α j * R * partialEval (u j) M R :=
        mul_nonneg hαR.le (partialEval_nonneg hu M hR.le)
      have hx0 : 0 ≤ α j * x * partialEval (u j) M x :=
        mul_nonneg (mul_pos hα (hR.trans hx)).le (partialEval_nonneg hu M (hR.trans hx).le)
      have hyr : α j * x * partialEval (u j) M x ≤ α j * R * partialEval (u j) M R + r := by
        have t0 : partialEval (u j) M x ≤ partialEval (u j) M R + τ := by linarith
        have t1 := mul_le_mul_of_nonneg_left t0 (mul_nonneg hαR.le he1)
        have t2 := mul_le_mul_of_nonneg_right (hy M) he.le
        have t3 := mul_le_mul_of_nonneg_right hβ (mul_nonneg he1 hτ)
        rw [hr, hxe]
        rw [hxe] at t1
        linarith
      -- the increment of the part of the return series that belongs to door `j`
      obtain ⟨a1, a2⟩ := D.H_le j hR.le hx.le M M le_rfl 1
      obtain ⟨_, c2⟩ := pair_mul hR.le (sub_nonneg.2 hx.le) (partialEval_nonneg hH M hR.le)
        (partialEval_sub_nonneg hH M hR.le hx.le) le_rfl le_rfl a1 a2
      have s1 : ∑ n ∈ range (M + 1), θ⁻¹ * (α j * H j 1 n * (x ^ (n + 1) - R ^ (n + 1))) =
          θ⁻¹ * (α j * (x * partialEval (H j 1) M x - R * partialEval (H j 1) M R)) := by
        unfold partialEval
        rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
        exact sum_congr rfl fun n _ => by ring
      have s2 : α j * (x * geomTail (B j) 1 (M + 1) (α j * x) (partialEval (u j) M x) -
          R * geomTail (B j) 1 (M + 1) (α j * R) (partialEval (u j) M R)) =
          ∑ k ∈ range (M + 1), B j (1 + k) * ((α j * x * partialEval (u j) M x) ^ (k + 1) -
            (α j * R * partialEval (u j) M R) ^ (k + 1)) := by
        rw [mul_sub, ← mul_assoc (α j) x, ← mul_assoc (α j) R, mul_geomTail, mul_geomTail,
          ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring
      have s3 : ∀ k ∈ range (M + 1), B j (1 + k) * ((α j * x * partialEval (u j) M x) ^ (k + 1) -
          (α j * R * partialEval (u j) M R) ^ (k + 1)) ≤
          r * (((k + 1 : ℕ) : ℝ) * B j (k + 1) * (1 + σ) ^ (k + 1)) := by
        intro k _
        have q1 := pow_le_pow_left₀ hx0 hyr (k + 1)
        have q2 := add_pow_sub_pow_le hy0 (hy M) hr0 (k + 1)
        have q3 : (1 + r) ^ (k + 1) ≤ (1 + σ) ^ (k + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) (k + 1)
        have q4 := mul_le_mul_of_nonneg_left q3 (mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) hr0)
        have q5 : (α j * x * partialEval (u j) M x) ^ (k + 1) -
            (α j * R * partialEval (u j) M R) ^ (k + 1) ≤
            ((k + 1 : ℕ) : ℝ) * r * (1 + σ) ^ (k + 1) := by linarith
        rw [add_comm 1 k]
        refine (mul_le_mul_of_nonneg_left q5 (D.B_nonneg j (k + 1))).trans (le_of_eq ?_)
        ring
      have s4 : ∑ k ∈ range (M + 1), r * (((k + 1 : ℕ) : ℝ) * B j (k + 1) * (1 + σ) ^ (k + 1)) ≤
          r * (5 / 6 * θ) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hr0
        have w := hs.sum_le_tsum (range (M + 1 + 1)) fun k _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (D.B_nonneg j k))
            (pow_nonneg (by linarith) k)
        rw [sum_range_succ' _ (M + 1), Nat.cast_zero, zero_mul, zero_mul, add_zero] at w
        exact w.trans hs'
      have s5 : α j * (x * partialEval (H j 1) M x - R * partialEval (H j 1) M R) ≤
          r * (5 / 6 * θ) := by
        refine (mul_le_mul_of_nonneg_left c2 hα.le).trans ?_
        rw [s2]
        exact (sum_le_sum s3).trans s4
      -- the comparison of the return series with this part
      have s6 : ∑ n ∈ range (M + 1), p (n + 1) * (x ^ (n + 1) - R ^ (n + 1)) ≤
          ∑ n ∈ range N, p (n + 1) * (x ^ (n + 1) - R ^ (n + 1)) +
            ∑ n ∈ range (M + 1), θ⁻¹ * (α j * H j 1 n * (x ^ (n + 1) - R ^ (n + 1))) := by
        refine sum_range_le_add (fun n => mul_nonneg (D.p_nonneg _) (hw _))
          (fun n => mul_nonneg (inv_nonneg.2 hθ.le) (mul_nonneg (mul_nonneg hα.le (hH n)) (hw _)))
          (fun n hn => ?_) (M + 1)
        have t := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hN n hn) (hw (n + 1))) (inv_nonneg.2 hθ.le)
        rw [mul_assoc θ, inv_mul_cancel_left₀ hθ.ne'] at t
        exact t
      have s7 : partialEval p (M + 1) x - partialEval p (M + 1) R =
          ∑ n ∈ range (M + 1), p (n + 1) * (x ^ (n + 1) - R ^ (n + 1)) := by
        rw [partialEval_succ, partialEval_succ, add_sub_add_left_eq_sub, ← sum_sub_distrib]
        exact sum_congr rfl fun n _ => by ring
      have s8 : θ⁻¹ * (α j * (x * partialEval (H j 1) M x - R * partialEval (H j 1) M R)) ≤
          5 / 6 * r := by
        refine (mul_le_mul_of_nonneg_left s5 (inv_nonneg.2 hθ.le)).trans (le_of_eq ?_)
        rw [show r * (5 / 6 * θ) = θ * (5 / 6 * r) by ring, inv_mul_cancel_left₀ hθ.ne']
      rw [s7]
      rw [s1] at s6
      linarith
  exact ⟨x, hx, c + σ / 2, fun M => by linarith [key M, hc M]⟩

/-- If the return series of the factor `i` diverges beyond `1`, the one of the other factor does not
and has a small derivative there, and the weights are proportional to the values of the two series at
`1`, then at infinitely many times the door of the other factor has a share of less than `θ` in all
cases. -/
theorem TwoDoors.exists_lt {p : ℕ → ℝ} {α : Bool → ℝ} {B u : Bool → ℕ → ℝ} {H : Bool → ℕ → ℕ → ℝ}
    (D : TwoDoors p α B u H) {θ : ℝ} (hθ : 0 < θ) (i : Bool) (hsum : ∀ j, Summable (B j))
    (hbal : α i * ∑' k, B (!i) k = α (!i) * ∑' k, B i k)
    (hA : ∀ y : ℝ, 1 < y → ¬ Summable fun k => B i k * y ^ k)
    (hB : ∃ σ : ℝ, 0 < σ ∧ Summable (fun k : ℕ => (k : ℝ) * B (!i) k * (1 + σ) ^ k) ∧
      ∑' k : ℕ, (k : ℝ) * B (!i) k * (1 + σ) ^ k ≤ 5 / 6 * θ)
    (N : ℕ) : ∃ n, N ≤ n ∧ α (!i) * H (!i) 1 n < θ * p (n + 1) := by
  obtain ⟨σ, hσ, hs, hs'⟩ := hB
  by_contra! hcon
  obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, ∀ z, z ∈ Z ↔ 0 ≤ z ∧ ∃ c, ∀ M, partialEval p M z ≤ c :=
    ⟨{z | 0 ≤ z ∧ ∃ c, ∀ M, partialEval p M z ≤ c}, fun _ => Iff.rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Z := by
    refine (hZ _).2 ⟨by norm_num, 2, fun M => ?_⟩
    unfold partialEval
    refine le_trans (sum_le_sum fun n _ => ?_) (sum_geometric_two_le (M + 1))
    exact mul_le_of_le_one_left (pow_nonneg (by norm_num) n) (D.p_le_one n)
  have hle : ∀ z ∈ Z, ∀ M, α i * z * partialEval p M z ≤ ∑' k, B i k := by
    intro z hz M
    obtain ⟨h0, c, hc⟩ := (hZ z).1 hz
    rcases h0.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_mul]
      exact tsum_nonneg (D.B_nonneg i)
    · exact (D.bounds i hsum hbal hA h hc).1 M
  have hbdd : BddAbove Z := by
    refine ⟨(∑' k, B i k) / α i, fun z hz => ?_⟩
    have h := hle z hz 0
    rw [partialEval_zero, D.p_zero, mul_one] at h
    rw [le_div_iff₀ (D.α_pos i)]
    linarith
  have hR : 0 < sSup Z := by linarith [le_csSup hbdd hhalf]
  have hRb : ∀ M, partialEval p M (sSup Z) ≤ (∑' k, B i k) / (α i * sSup Z) := by
    intro M
    have hcl : IsClosed {z | α i * z * partialEval p M z ≤ ∑' k, B i k} :=
      isClosed_le (by fun_prop) continuous_const
    have h : α i * sSup Z * partialEval p M (sSup Z) ≤ ∑' k, B i k :=
      closure_minimal (fun z hz => hle z hz M) hcl (csSup_mem_closure ⟨_, hhalf⟩ hbdd)
    rw [le_div_iff₀ (mul_pos (D.α_pos i) hR)]
    linarith
  obtain ⟨x, hx, c, hc⟩ :=
    D.extend (!i) hR hRb (D.bounds i hsum hbal hA hR hRb).2 hθ hσ hs hs' hcon
  exact absurd (le_csSup hbdd ((hZ x).2 ⟨(hR.trans hx).le, c, hc⟩)) (not_le.2 hx)

end Doors

end RatioLimit
