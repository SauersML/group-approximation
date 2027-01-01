/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.Flux
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Growth from a corner: the mass of a slice

The weight of a height function is a function of the height at one site `y` times a product over the
steps, with the slope `a` on the left of `y` and `b` on its right (`weight_eq`).  So the sum over all
height functions with a given height at `y` is a product (`slice_mass`), and the sum over those that
are at least `M` at `y` is a geometric series (`tail_mass`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Corner

variable {n : ℕ} {p : ℤ}

/-- The slope at the step `j` if the corner is at the site `y`. -/
noncomputable def slope (a b : ℝ) (y : Fin (n + 2)) (j : Fin (n + 1)) : ℝ :=
  if (j : ℕ) < (y : ℕ) then a else b

theorem weight_eq (a b : ℝ) (h : Height n p) (y : Fin (n + 2)) :
    weight a b h = Real.exp (-(a - b) * h.val y) *
      ∏ j : Fin (n + 1), Real.exp (slope a b y j * h.inc j) := by
  have e1 := h.val_eq y
  have e2 : h.val (Fin.last (n + 1)) = h.val 0 + ∑ j : Fin (n + 1), h.inc j := by
    rw [h.val_eq (Fin.last (n + 1))]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ if_pos ?_
    exact j.isLt
  have e3 : ∑ j : Fin (n + 1), slope a b y j * h.inc j =
      b * ((∑ j : Fin (n + 1), h.inc j : ℤ) : ℝ) +
        (a - b) * ((∑ j : Fin (n + 1), (if (j : ℕ) < (y : ℕ) then h.inc j else 0) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [slope]
    split_ifs <;> ring
  rw [← Real.exp_sum, ← Real.exp_add, e3, weight, e1, e2]
  congr 1
  push_cast
  ring

/-- `1` for a step upwards, `-1` for a step downwards. -/
def sgn (s : Bool) : ℤ :=
  if s then 1 else -1

/-- The path with the steps `σ`, started from `0`. -/
def walk (σ : Fin (n + 1) → Bool) (i : Fin (n + 2)) : ℤ :=
  ∑ j : Fin (n + 1), if (j : ℕ) < (i : ℕ) then sgn (σ j) else 0

theorem walk_zero (σ : Fin (n + 1) → Bool) : walk σ 0 = 0 := by
  simp [walk]

theorem walk_succ (σ : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    walk σ i.succ = walk σ i.castSucc + sgn (σ i) :=
  Height.sum_lt_succ (fun j ↦ sgn (σ j)) i

theorem walk_even (σ : Fin (n + 1) → Bool) (i : Fin (n + 2)) : Even (walk σ i - (i : ℕ)) := by
  induction i using Fin.induction with
  | zero => simp [walk_zero]
  | succ i ih =>
    have ih' : Even (walk σ i.castSucc - ((i : ℕ) : ℤ)) := ih
    change Even (walk σ i.succ - (((i : ℕ) + 1 : ℕ) : ℤ))
    obtain ⟨k, hk⟩ := ih'
    rw [walk_succ]
    push_cast
    cases σ i
    · have e : sgn false = -1 := rfl
      exact ⟨k - 1, by omega⟩
    · have e : sgn true = 1 := rfl
      exact ⟨k, by omega⟩

/-- The height function with the steps `σ` and the height `q` at the site `y`. -/
def ofSteps (p q : ℤ) (y : Fin (n + 2)) (hq : Even (q - p - (y : ℕ))) (σ : Fin (n + 1) → Bool) :
    Height n p where
  val i := q + walk σ i - walk σ y
  step i := by
    have e : q + walk σ i.succ - walk σ y - (q + walk σ i.castSucc - walk σ y) = sgn (σ i) := by
      rw [walk_succ]
      ring
    rw [e]
    cases σ i <;> decide
  parity := by
    have e : q + walk σ 0 - walk σ y - p = q - p - (y : ℕ) - (walk σ y - (y : ℕ)) := by
      rw [walk_zero]
      ring
    rw [e]
    exact hq.sub (walk_even σ y)

theorem ofSteps_val (q : ℤ) (y : Fin (n + 2)) (hq : Even (q - p - (y : ℕ)))
    (σ : Fin (n + 1) → Bool) (i : Fin (n + 2)) :
    (ofSteps p q y hq σ).val i = q + walk σ i - walk σ y :=
  rfl

theorem ofSteps_inc (q : ℤ) (y : Fin (n + 2)) (hq : Even (q - p - (y : ℕ)))
    (σ : Fin (n + 1) → Bool) (j : Fin (n + 1)) : (ofSteps p q y hq σ).inc j = sgn (σ j) := by
  rw [Height.inc, ofSteps_val, ofSteps_val, walk_succ]
  ring

theorem sgn_decide (h : Height n p) (j : Fin (n + 1)) : sgn (decide (h.inc j = 1)) = h.inc j := by
  rcases h.inc_eq j with e | e <;> rw [e] <;> decide

theorem walk_decide (h : Height n p) (i : Fin (n + 2)) :
    walk (fun j ↦ decide (h.inc j = 1)) i = h.val i - h.val 0 := by
  rw [h.val_eq i, add_sub_cancel_left, walk]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [sgn_decide]

/-- Height functions with a given height at `y` correspond to their steps. -/
def stepsEquiv (p q : ℤ) (y : Fin (n + 2)) (hq : Even (q - p - (y : ℕ))) :
    {h : Height n p // h.val y = q} ≃ (Fin (n + 1) → Bool) where
  toFun h j := decide (h.1.inc j = 1)
  invFun σ := ⟨ofSteps p q y hq σ, by rw [ofSteps_val]; ring⟩
  left_inv h := by
    refine Subtype.ext (Height.ext (funext fun i ↦ ?_))
    change q + walk (fun j ↦ decide (h.1.inc j = 1)) i - walk (fun j ↦ decide (h.1.inc j = 1)) y =
      h.1.val i
    rw [walk_decide, walk_decide, h.2]
    ring
  right_inv σ := by
    funext j
    change decide ((ofSteps p q y hq σ).inc j = 1) = σ j
    rw [ofSteps_inc]
    cases σ j <;> decide

/-- A product of two different constants, first `k` times the one, then the other. -/
theorem prod_lt {m k : ℕ} (hk : k ≤ m) (A B : ℝ) :
    (∏ j : Fin m, if (j : ℕ) < k then A else B) = A ^ k * B ^ (m - k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ if j < k then A else B) (k + r), Finset.prod_range_add,
    Nat.add_sub_cancel_left]
  congr 1
  · calc (∏ j ∈ Finset.range k, if j < k then A else B) = ∏ _j ∈ Finset.range k, A :=
          Finset.prod_congr rfl fun j hj ↦ if_pos (Finset.mem_range.1 hj)
      _ = A ^ k := by rw [Finset.prod_const, Finset.card_range]
  · calc (∏ j ∈ Finset.range r, if k + j < k then A else B) = ∏ _j ∈ Finset.range r, B :=
          Finset.prod_congr rfl fun j _ ↦ if_neg (not_lt.2 (Nat.le_add_right k j))
      _ = B ^ r := by rw [Finset.prod_const, Finset.card_range]

theorem slice_eq (a b : ℝ) (y : Fin (n + 2)) :
    slice n a b y = ∑ σ : Fin (n + 1) → Bool,
      ∏ j : Fin (n + 1), Real.exp (slope a b y j * sgn (σ j)) := by
  rw [← Fintype.prod_sum fun (j : Fin (n + 1)) (s : Bool) ↦ Real.exp (slope a b y j * sgn s), slice,
    ← prod_lt (m := n + 1) (Nat.le_of_lt_succ y.isLt)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have e : ∀ c : ℝ, 2 * Real.cosh c = ∑ s : Bool, Real.exp (c * sgn s) := by
    intro c
    have e1 : ((sgn true : ℤ) : ℝ) = 1 := by simp [sgn]
    have e2 : ((sgn false : ℤ) : ℝ) = -1 := by simp [sgn]
    rw [Fintype.sum_bool, Real.cosh_eq, e1, e2, mul_one, mul_neg_one]
    ring
  rw [← e, slope]
  split_ifs <;> rfl

theorem slice_pos (a b : ℝ) (y : Fin (n + 2)) : 0 < slice n a b y :=
  mul_pos (pow_pos (mul_pos two_pos (Real.cosh_pos a)) _)
    (pow_pos (mul_pos two_pos (Real.cosh_pos b)) _)

theorem slice_mass : SliceStatement := by
  intro n p q a b y hq
  have key : ∀ σ : Fin (n + 1) → Bool, weight a b (ofSteps p q y hq σ) =
      Real.exp (-(a - b) * q) * ∏ j : Fin (n + 1), Real.exp (slope a b y j * sgn (σ j)) := by
    intro σ
    have e : (ofSteps p q y hq σ).val y = q := by
      rw [ofSteps_val]
      ring
    rw [weight_eq a b _ y, e]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [ofSteps_inc]
  have nonneg : ∀ σ : Fin (n + 1) → Bool, 0 ≤ weight a b (ofSteps p q y hq σ) :=
    fun σ ↦ (Real.exp_pos _).le
  calc ∑' h : {h : Height n p // h.val y = q}, ENNReal.ofReal (weight a b h.1) =
        ∑' σ : Fin (n + 1) → Bool, ENNReal.ofReal (weight a b (ofSteps p q y hq σ)) :=
        ((stepsEquiv p q y hq).symm.tsum_eq
          fun h : {h : Height n p // h.val y = q} ↦ ENNReal.ofReal (weight a b h.1)).symm
    _ = ∑ σ : Fin (n + 1) → Bool, ENNReal.ofReal (weight a b (ofSteps p q y hq σ)) :=
        tsum_fintype _
    _ = ENNReal.ofReal (∑ σ : Fin (n + 1) → Bool, weight a b (ofSteps p q y hq σ)) :=
        (ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ nonneg σ).symm
    _ = ENNReal.ofReal (Real.exp (-(a - b) * q) * slice n a b y) := by
        rw [Finset.sum_congr rfl fun σ _ ↦ key σ, ← Finset.mul_sum, ← slice_eq]

/-- A sum over all height functions, first over those with a given height at `y`. -/
theorem tsum_slices (f : Height n p → ℝ≥0∞) (y : Fin (n + 2)) :
    ∑' h, f h = ∑' (q : ℤ) (h : {h : Height n p // h.val y = q}), f h.1 := by
  rw [← (Equiv.sigmaFiberEquiv fun h : Height n p ↦ h.val y).tsum_eq f, ENNReal.tsum_sigma']
  rfl

theorem one_div_one_sub_exp_le {x : ℝ} (hx : 0 < x) : (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x := by
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h2 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : (x + 1) * Real.exp (-x) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans h3.le
  rw [inv_le_iff_one_le_mul₀ (sub_pos.2 h1)]
  have h5 : (1 + 1 / x) * (1 - Real.exp (-x)) = (x + 1) * (1 - Real.exp (-x)) / x := by
    have h6 : 1 / x * x = 1 := one_div_mul_cancel hx.ne'
    rw [eq_div_iff hx.ne']
    linear_combination (1 - Real.exp (-x)) * h6
  rw [h5, le_div_iff₀ hx]
  linarith

/-- A geometric series over the integers of one parity that are at least `M`. -/
theorem tsum_parity_le {θ : ℝ} (hθ : 0 < θ) (M : ℝ) (c : ℤ) :
    (∑' q : ℤ, if M ≤ q ∧ Even (q - c) then ENNReal.ofReal (Real.exp (-θ * q)) else 0) ≤
      ENNReal.ofReal ((1 + 1 / (2 * θ)) * Real.exp (-θ * M)) := by
  obtain ⟨q₀, h0, h1, h2⟩ : ∃ q₀ : ℤ, M ≤ q₀ ∧ Even (q₀ - c) ∧
      ∀ q : ℤ, M ≤ q → Even (q - c) → q₀ ≤ q := by
    by_cases h : Even (⌈M⌉ - c)
    · exact ⟨⌈M⌉, Int.le_ceil M, h, fun q hq _ ↦ Int.ceil_le.2 hq⟩
    · refine ⟨⌈M⌉ + 1, ?_, ?_, fun q hq hq' ↦ ?_⟩
      · push_cast
        linarith [Int.le_ceil M]
      · have e : ⌈M⌉ + 1 - c = ⌈M⌉ - c + 1 := by ring
        rw [e]
        exact (Int.not_even_iff_odd.1 h).add_one
      · have h3 : ⌈M⌉ ≤ q := Int.ceil_le.2 hq
        rcases h3.lt_or_eq with h4 | h4
        · omega
        · rw [h4] at h
          exact absurd hq' h
  have inj : Function.Injective fun j : ℕ ↦ q₀ + 2 * (j : ℤ) := by
    intro i j hij
    have hij' : q₀ + 2 * (i : ℤ) = q₀ + 2 * (j : ℤ) := hij
    omega
  have supp : Function.support (fun q : ℤ ↦ if M ≤ q ∧ Even (q - c) then
      ENNReal.ofReal (Real.exp (-θ * q)) else 0) ⊆ Set.range fun j : ℕ ↦ q₀ + 2 * (j : ℤ) := by
    intro q hq
    have hq' : M ≤ q ∧ Even (q - c) := by
      by_contra h
      exact hq (if_neg h)
    have h3 := h2 q hq'.1 hq'.2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := hq'.2
    refine ⟨(l - k).toNat, ?_⟩
    change q₀ + 2 * (((l - k).toNat : ℕ) : ℤ) = q
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have lt1 : Real.exp (-(2 * θ)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos two_pos hθ))
  have term : ∀ j : ℕ, (if M ≤ ((q₀ + 2 * (j : ℤ) : ℤ) : ℝ) ∧ Even (q₀ + 2 * (j : ℤ) - c) then
      ENNReal.ofReal (Real.exp (-θ * ((q₀ + 2 * (j : ℤ) : ℤ) : ℝ))) else 0) =
      ENNReal.ofReal (Real.exp (-θ * q₀) * Real.exp (-(2 * θ)) ^ j) := by
    intro j
    have h3 : M ≤ ((q₀ + 2 * (j : ℤ) : ℤ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have h4 : Even (q₀ + 2 * (j : ℤ) - c) := by
      have e : q₀ + 2 * (j : ℤ) - c = q₀ - c + 2 * (j : ℤ) := by ring
      rw [e]
      exact h1.add (even_two_mul _)
    rw [if_pos ⟨h3, h4⟩, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have summ : Summable fun j : ℕ ↦ Real.exp (-θ * q₀) * Real.exp (-(2 * θ)) ^ j :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le lt1).mul_left _
  have nonneg : ∀ j : ℕ, 0 ≤ Real.exp (-θ * q₀) * Real.exp (-(2 * θ)) ^ j :=
    fun j ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le j)
  have value : ∑' j : ℕ, Real.exp (-θ * q₀) * Real.exp (-(2 * θ)) ^ j =
      (1 - Real.exp (-(2 * θ)))⁻¹ * Real.exp (-θ * q₀) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le lt1, mul_comm]
  have bound : (1 - Real.exp (-(2 * θ)))⁻¹ * Real.exp (-θ * q₀) ≤
      (1 + 1 / (2 * θ)) * Real.exp (-θ * M) := by
    refine mul_le_mul (one_div_one_sub_exp_le (mul_pos two_pos hθ)) ?_ (Real.exp_pos _).le ?_
    · refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h0 hθ.le
      linarith
    · have : 0 < 1 / (2 * θ) := one_div_pos.2 (mul_pos two_pos hθ)
      linarith
  calc (∑' q : ℤ, if M ≤ q ∧ Even (q - c) then ENNReal.ofReal (Real.exp (-θ * q)) else 0) =
        ∑' j : ℕ, (if M ≤ ((q₀ + 2 * (j : ℤ) : ℤ) : ℝ) ∧ Even (q₀ + 2 * (j : ℤ) - c) then
          ENNReal.ofReal (Real.exp (-θ * ((q₀ + 2 * (j : ℤ) : ℤ) : ℝ))) else 0) :=
        (inj.tsum_eq supp).symm
    _ = ∑' j : ℕ, ENNReal.ofReal (Real.exp (-θ * q₀) * Real.exp (-(2 * θ)) ^ j) :=
        tsum_congr term
    _ = ENNReal.ofReal (∑' j : ℕ, Real.exp (-θ * q₀) * Real.exp (-(2 * θ)) ^ j) :=
        (ENNReal.ofReal_tsum_of_nonneg nonneg summ).symm
    _ ≤ ENNReal.ofReal ((1 + 1 / (2 * θ)) * Real.exp (-θ * M)) :=
        ENNReal.ofReal_le_ofReal (value.trans_le bound)

theorem tail_mass : TailStatement := by
  intro n p a b M y hab
  have hθ : 0 < a - b := sub_pos.2 hab
  have e1 : ∑' h : {h : Height n p // M ≤ h.val y}, ENNReal.ofReal (weight a b h.1) =
      ∑' h : Height n p, Set.indicator {h : Height n p | M ≤ h.val y}
        (fun h ↦ ENNReal.ofReal (weight a b h)) h :=
    tsum_subtype {h : Height n p | M ≤ h.val y} fun h ↦ ENNReal.ofReal (weight a b h)
  have e2 : ∀ q : ℤ, ∑' h : {h : Height n p // h.val y = q},
      Set.indicator {h : Height n p | M ≤ h.val y} (fun h ↦ ENNReal.ofReal (weight a b h)) h.1 =
      (if M ≤ q ∧ Even (q - (p + (y : ℕ))) then ENNReal.ofReal (Real.exp (-(a - b) * q)) else 0) *
        ENNReal.ofReal (slice n a b y) := by
    intro q
    have par : q - p - ((y : ℕ) : ℤ) = q - (p + ((y : ℕ) : ℤ)) := by ring
    by_cases hM : M ≤ q
    · by_cases hq : Even (q - (p + ((y : ℕ) : ℤ)))
      · rw [if_pos ⟨hM, hq⟩, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← slice_mass n p q a b y (by rw [par]; exact hq)]
        refine tsum_congr fun h ↦ Set.indicator_of_mem ?_ _
        change M ≤ (h.1.val y : ℝ)
        rw [h.2]
        exact hM
      · rw [if_neg fun h ↦ hq h.2, zero_mul]
        refine ENNReal.tsum_eq_zero.2 fun h ↦ absurd ?_ hq
        have := h.1.parity_at y
        rwa [h.2, par] at this
    · rw [if_neg fun h ↦ hM h.1, zero_mul]
      refine ENNReal.tsum_eq_zero.2 fun h ↦ Set.indicator_of_notMem ?_ _
      change ¬ M ≤ (h.1.val y : ℝ)
      rw [h.2]
      exact hM
  rw [e1, tsum_slices _ y, tsum_congr e2, ENNReal.tsum_mul_right,
    ENNReal.ofReal_mul (mul_nonneg (add_nonneg zero_le_one (one_div_nonneg.2
      (mul_nonneg zero_le_two hθ.le))) (Real.exp_pos _).le)]
  exact mul_le_mul_left (tsum_parity_le hθ M _) _

end FiniteRangeExclusion.Growth.Corner
