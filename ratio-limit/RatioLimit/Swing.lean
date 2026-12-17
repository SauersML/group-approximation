/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimit.Bridge
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quotients which swing by a factor `K`

A sequence *swings* by the factor `K` if for some `a > 0` it is below `a` infinitely often and above
`K * a` infinitely often. A sequence which neither tends to `0` nor to infinity and does not swing
stays, from some time on, between two numbers `l` and `7 / 6 * K * l` (`exists_bounds`). For a
symmetric walk and a step `s` this applies to the quotients `p n s⁻¹ / p n 1`: if they tended to `0`
or to infinity, then the return probabilities would at least double at each time, but they are at
most `1`.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace RatioLimit

/-- The sequence is below some `a > 0` infinitely often and above `K * a` infinitely often. -/
def Swings (K : ℝ) (ρ : ℕ → ℝ) : Prop :=
  ∃ a, 0 < a ∧ (∃ᶠ n in atTop, ρ n < a) ∧ ∃ᶠ n in atTop, K * a < ρ n

/-- Positive numbers which are at most `1` do not double at each time. -/
theorem not_eventually_double {q : ℕ → ℝ} (h0 : ∀ n, 0 < q n) (h1 : ∀ n, q n ≤ 1) :
    ¬ ∀ᶠ n in atTop, 2 * q n ≤ q (n + 1) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have h2 : ∀ k, 2 ^ k * q N ≤ q (N + k) := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul, add_zero]
    | succ k ih =>
      have h3 : 2 * q (N + k) ≤ q (N + (k + 1)) := hN (N + k) (Nat.le_add_right N k)
      have h4 : (2 : ℝ) ^ (k + 1) * q N = 2 * (2 ^ k * q N) := by ring
      rw [h4]
      linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / q N) (one_lt_two : (1 : ℝ) < 2)
  rw [div_lt_iff₀ (h0 N)] at hk
  linarith [h2 k, h1 (N + k)]

/-- A sequence which does not swing, and tends neither to `0` nor to infinity, stays between two
positive numbers with quotient `7 / 6 * K`. -/
theorem exists_bounds {K : ℝ} (hK : 0 < K) {ρ : ℕ → ℝ} (h : ¬ Swings K ρ) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀)
    (h0 : ¬ ∀ᶠ n in atTop, ρ n ≤ a₀) (h1 : ¬ ∀ᶠ n in atTop, b₀ ≤ ρ n) :
    ∃ l, 0 < l ∧ ∀ᶠ n in atTop, l ≤ ρ n ∧ ρ n ≤ 7 / 6 * K * l := by
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, ∀ a, a ∈ A ↔ 0 < a ∧ ∀ᶠ n in atTop, a ≤ ρ n :=
    ⟨{a | 0 < a ∧ ∀ᶠ n in atTop, a ≤ ρ n}, fun _ => Iff.rfl⟩
  have h2 : ∀ a, 0 < a → a ∉ A → ∀ᶠ n in atTop, ρ n ≤ K * a := by
    intro a ha hn
    have h3 : ∃ᶠ n in atTop, ρ n < a := by
      by_contra h4
      rw [not_frequently] at h4
      exact hn ((hA a).2 ⟨ha, h4.mono fun n h5 => not_lt.1 h5⟩)
    by_contra h4
    rw [not_eventually] at h4
    exact h ⟨a, ha, h3, h4.mono fun n h5 => not_le.1 h5⟩
  have hne : a₀ / K ∈ A := by
    by_contra hn
    refine h0 ((h2 (a₀ / K) (div_pos ha₀ hK) hn).mono fun n h4 => ?_)
    rwa [mul_div_cancel₀ _ hK.ne'] at h4
  have hb : BddAbove A := by
    refine ⟨b₀, fun a ha => ?_⟩
    by_contra hn
    exact h1 (((hA a).1 ha).2.mono fun n h4 => (not_le.1 hn).le.trans h4)
  have hs : 0 < sSup A := (div_pos ha₀ hK).trans_le (le_csSup hb hne)
  obtain ⟨l, hl, hl'⟩ := exists_lt_of_lt_csSup ⟨_, hne⟩ (by linarith : 6 / 7 * sSup A < sSup A)
  have hl0 : 0 < l := ((hA l).1 hl).1
  have h3 : 7 / 6 * l ∉ A := by
    intro h4
    linarith [le_csSup hb h4]
  refine ⟨l, hl0, ?_⟩
  filter_upwards [((hA l).1 hl).2, h2 (7 / 6 * l) (by linarith) h3] with n h4 h5
  exact ⟨h4, by linarith⟩

namespace Law

variable {G : Type*} [Group G] {L : Law G}

/-- One way to be at `x` at time `n + 1` is to make the step `s` first. -/
theorem weight_mul_prob_le (L : Law G) (s : L.ι) (n : ℕ) (x : G) :
    L.w s * L.prob n ((L.g s)⁻¹ * x) ≤ L.prob (n + 1) x := by
  rw [prob_succ]
  exact Finset.single_le_sum (f := fun s => L.w s * L.prob n ((L.g s)⁻¹ * x))
    (fun s _ => mul_nonneg (L.w_pos s).le (L.prob_nonneg n _)) (Finset.mem_univ s)

/-- For a symmetric walk, the quotients that belong to a step stay between two positive numbers with
quotient `7 / 6 * K`, unless they swing by the factor `K`. -/
theorem Symm.exists_bounds (h : L.Symm) {K : ℝ} (hK : 0 < K) (h1 : ∀ n, 0 < L.prob n 1) (s : L.ι)
    (hs : ¬ Swings K fun n => L.prob n (L.g s)⁻¹ / L.prob n 1) :
    ∃ l, 0 < l ∧ ∀ᶠ n in atTop, l ≤ L.prob n (L.g s)⁻¹ / L.prob n 1 ∧
      L.prob n (L.g s)⁻¹ / L.prob n 1 ≤ 7 / 6 * K * l := by
  obtain ⟨e, he⟩ := h
  have hw := L.w_pos s
  have hd := not_eventually_double h1 fun n => L.prob_le_one n 1
  refine RatioLimit.exists_bounds hK hs (a₀ := L.w s / 2) (b₀ := 2 / L.w s) (half_pos hw)
    (fun h2 => hd ?_) (fun h2 => hd ?_)
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually h2] with n h3
    have h4 : L.prob (n + 1) (L.g s)⁻¹ / L.prob (n + 1) 1 ≤ L.w s / 2 := h3
    have h5 := L.weight_mul_prob_le (e s) n (L.g s)⁻¹
    rw [(he s).1, (he s).2, inv_inv, mul_inv_cancel] at h5
    rw [div_le_iff₀ (h1 _)] at h4
    refine le_of_mul_le_mul_left ?_ (half_pos hw)
    linarith
  · filter_upwards [h2] with n h3
    have h5 := L.weight_mul_prob_le s n 1
    rw [mul_one] at h5
    rw [div_le_div_iff₀ hw (h1 n)] at h3
    linarith

end Law

end RatioLimit
