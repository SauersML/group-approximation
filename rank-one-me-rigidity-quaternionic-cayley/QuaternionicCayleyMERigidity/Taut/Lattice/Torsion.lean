/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
# An element congruent to 1 modulo 3 has no finite order

Let `A` be a ring, not necessarily commutative, without additive torsion, in which only `0` is
divisible by all powers of 3. If `1 + 3 a` has finite order, then `3 a = 0`. For matrices over the
integers this goes back to H. Minkowski. Proof: it suffices to treat elements of prime order `q`. If
`x = 3 ^ k a` with `k ≥ 1` and `(1 + x) ^ q = 1`, expand the power: `q x` is a multiple of `x ^ 2` if
`q ≠ 3`, and `3 x + 3 x ^ 2 + x ^ 3 = 0` if `q = 3`. In both cases `a` is divisible by 3.
-/

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {A : Type*} [Ring A]

theorem exists_one_add_pow (x : A) (q : ℕ) :
    ∃ w : A, (1 + x) ^ q = 1 + (q : ℤ) • x + x * x * w := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + (q : ℤ) • (1 : A) + w * x, ?_⟩
    rw [pow_succ, hw]
    push_cast
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, add_smul,
      one_smul, mul_assoc]
    abel

theorem one_add_pow_three (x : A) :
    (1 + x) ^ 3 = 1 + ((3 : ℤ) • x + (3 : ℤ) • (x * x) + x * x * x) := by
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one]
  abel

/-- One more factor 3. -/
theorem exists_eq_three_smul (htf : ∀ (m : ℤ) (x : A), m ≠ 0 → m • x = 0 → x = 0) {q : ℕ}
    (hq : q.Prime) {x a : A} {j : ℕ} (hx : x = (3 : ℤ) ^ (j + 1) • a) (h : (1 + x) ^ q = 1) :
    ∃ b : A, a = (3 : ℤ) • b := by
  have h3 : ∀ k : ℕ, (3 : ℤ) ^ k ≠ 0 := fun k => pow_ne_zero k (by norm_num)
  have hx2 : x * x = ((3 : ℤ) ^ (j + 1) * (3 : ℤ) ^ (j + 1)) • (a * a) := by
    rw [hx, smul_mul_smul_comm]
  by_cases hq3 : q = 3
  · rw [hq3, one_add_pow_three, add_eq_left] at h
    have hx3 : x * x * x =
        ((3 : ℤ) ^ (j + 1) * (3 : ℤ) ^ (j + 1) * (3 : ℤ) ^ (j + 1)) • (a * a * a) := by
      rw [hx2, hx, smul_mul_smul_comm]
    have h1 : (3 : ℤ) ^ (j + 2) •
        (a + ((3 : ℤ) ^ (j + 1) • (a * a) + (3 : ℤ) ^ (2 * j + 1) • (a * a * a))) = 0 := by
      rw [← h, hx3, hx2, hx]
      module
    have h2 := htf _ _ (h3 _) h1
    refine ⟨-((3 : ℤ) ^ j • (a * a) + (3 : ℤ) ^ (2 * j) • (a * a * a)), ?_⟩
    exact (eq_neg_of_add_eq_zero_left h2).trans (by module)
  · obtain ⟨w, hw⟩ := exists_one_add_pow x q
    rw [h, add_assoc, left_eq_add] at hw
    have h1 : (3 : ℤ) ^ (j + 1) • ((q : ℤ) • a + (3 : ℤ) ^ (j + 1) • (a * a * w)) = 0 := by
      rw [← hw, hx2, hx, smul_mul_assoc]
      module
    have h2 := eq_neg_of_add_eq_zero_left (htf _ _ (h3 _) h1)
    have hcop : IsCoprime (q : ℤ) (3 : ℤ) := by
      have h4 : Nat.Coprime q 3 := (Nat.coprime_primes hq Nat.prime_three).2 hq3
      exact_mod_cast Nat.isCoprime_iff_coprime.2 h4
    obtain ⟨α, β, hαβ⟩ := hcop
    refine ⟨-((α * (3 : ℤ) ^ j) • (a * a * w)) + β • a, ?_⟩
    calc a = (α * q + β * 3) • a := by rw [hαβ, one_smul]
      _ = α • ((q : ℤ) • a) + (β * 3) • a := by module
      _ = α • (-((3 : ℤ) ^ (j + 1) • (a * a * w))) + (β * 3) • a := by rw [h2]
      _ = (3 : ℤ) • (-((α * (3 : ℤ) ^ j) • (a * a * w)) + β • a) := by module

/-- If `1 + 3 a` has finite order, then it is `1`. -/
theorem three_smul_eq_zero_of_pow_eq_one (htf : ∀ (m : ℤ) (x : A), m ≠ 0 → m • x = 0 → x = 0)
    (hsep : ∀ x : A, (∀ k : ℕ, ∃ y : A, x = (3 : ℤ) ^ k • y) → x = 0) (n : ℕ) :
    0 < n → ∀ a : A, (1 + (3 : ℤ) • a) ^ n = 1 → (3 : ℤ) • a = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a ha
    by_cases h1 : n = 1
    · rwa [h1, pow_one, add_eq_left] at ha
    · have hq : n.minFac.Prime := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := n.minFac_dvd
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hm
          omega
        · exact h0
      have hmn : m < n := by
        rw [hm]
        exact lt_mul_of_one_lt_left hm0 hq.one_lt
      -- the power `m` is again congruent to 1
      obtain ⟨w, hw⟩ := exists_one_add_pow ((3 : ℤ) • a) m
      have h2 : (1 + (3 : ℤ) • a) ^ m = 1 + (3 : ℤ) • ((m : ℤ) • a + (3 : ℤ) • (a * a * w)) := by
        rw [hw, smul_mul_smul_comm, smul_mul_assoc]
        module
      have h3 : (1 + (3 : ℤ) • ((m : ℤ) • a + (3 : ℤ) • (a * a * w))) ^ n.minFac = 1 := by
        rw [← h2, ← pow_mul, mul_comm, ← hm, ha]
      have h4 : (3 : ℤ) • ((m : ℤ) • a + (3 : ℤ) • (a * a * w)) = 0 := by
        have h5 : ∀ k : ℕ, ∃ y : A,
            (3 : ℤ) • ((m : ℤ) • a + (3 : ℤ) • (a * a * w)) = (3 : ℤ) ^ (k + 1) • y := by
          intro k
          induction k with
          | zero =>
            exact ⟨(m : ℤ) • a + (3 : ℤ) • (a * a * w), by rw [zero_add, pow_one]⟩
          | succ k ihk =>
            obtain ⟨y, hy⟩ := ihk
            obtain ⟨b, hb⟩ := exists_eq_three_smul htf hq hy h3
            exact ⟨b, by rw [hy, hb, smul_smul, ← pow_succ]⟩
        refine hsep _ fun k => ?_
        obtain ⟨y, hy⟩ := h5 k
        exact ⟨(3 : ℤ) • y, by rw [hy, smul_smul, ← pow_succ]⟩
      rw [h4, add_zero] at h2
      exact ih m hmn hm0 a h2

end QuaternionicCayleyMERigidity.Lib.Taut
