/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.MarkovChain.TotalVariation

/-!
# Weak Poincaré inequalities and warm starts

`WeakPoincare μ Q α δ` says that every function `f` with values in an interval `[a, b]` has
`variance f ≤ α * energy f + δ * (b - a) ^ 2`.  For `δ = 0` this is the Poincaré inequality with the
constant `α`.  An error `δ > 0` is allowed for rare states from which the chain is slow.

* `WeakPoincare.variance_evolve_le`: the variance decays exponentially, down to the error.
* `WeakPoincare.tv_push_le`: from a start with density at most `B` (a *warm* start) the chain is
  within `B * (exp (-t / α) + √δ)` of its equilibrium at time `t`.
* `tv_chain_le`: a chain of equilibria, each a warm start for the next.  The errors add up.
* `variance_le_of_cut`: a Poincaré inequality for jumps between any two states becomes one for the
  jumps within a set `p` of typical states, with an error for the other states.

Warm starts and weak Poincaré inequalities are used in this way by S. Ganguly and R. Gheissari
(arXiv:2611.31180) for the Ising model in the plane.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteMarkov

variable {Ω : Type*} [Fintype Ω]

/-- The weak Poincaré inequality with constant `α` and error `δ`. -/
def WeakPoincare (μ : Ω → ℝ) (Q : Matrix Ω Ω ℝ) (α δ : ℝ) : Prop :=
  ∀ (f : Ω → ℝ) (a b : ℝ), (∀ x, a ≤ f x ∧ f x ≤ b) →
    variance μ f ≤ α * energy μ Q f + δ * (b - a) ^ 2

/-! ## Decay of the variance -/

variable [DecidableEq Ω]

/-- **The variance decays exponentially, down to the error.** -/
theorem WeakPoincare.variance_evolve_le {μ : Ω → ℝ} {Q : Matrix Ω Ω ℝ} {α δ : ℝ}
    (hw : WeakPoincare μ Q α δ) (hQ : IsGenerator Q) (h : Reversible μ Q) (hα : 0 < α)
    (hδ : 0 ≤ δ) {f : Ω → ℝ} {a b : ℝ} (hf : ∀ x, a ≤ f x ∧ f x ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    variance μ (evolve Q t f) ≤
      Real.exp (-(2 / α * t)) * variance μ f + δ * (b - a) ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = δ * (b - a) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg hδ (sq_nonneg _)
  have hd : ∀ s, HasDerivAt
      (fun s ↦ Real.exp (2 / α * s) * (variance μ (evolve Q s f) - D))
      (Real.exp (2 / α * s) * (2 / α) * (variance μ (evolve Q s f) - D) +
        Real.exp (2 / α * s) * (-(2 * energy μ Q (evolve Q s f)))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 / α * s) (2 / α) s := by
      simpa using (hasDerivAt_id s).const_mul (2 / α)
    exact h1.exp.mul ((hasDerivAt_variance hQ h f s).sub_const D)
  have hanti : AntitoneOn (fun s ↦ Real.exp (2 / α * s) * (variance μ (evolve Q s f) - D))
      (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := Set.mem_Ici.1 (interior_subset hs)
    have h1 := hw (evolve Q s f) a b (hQ.evolve_mem hs0 hf)
    rw [← hD] at h1
    have h2 : 2 / α * (variance μ (evolve Q s f) - D) ≤ 2 * energy μ Q (evolve Q s f) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hα]
      linarith
    rw [(hd s).deriv]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 / α * s)).le
    linarith
  have h4 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [mul_zero, Real.exp_zero, one_mul, evolve_zero] at h4
  have h5 : Real.exp (-(2 / α * t)) * Real.exp (2 / α * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h6 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(2 / α * t))).le
  rw [← mul_assoc, h5, one_mul] at h6
  have h7 : 0 ≤ Real.exp (-(2 / α * t)) * D := mul_nonneg (Real.exp_pos _).le hD0
  rw [← hD]
  linarith

/-- **Warm starts.**  If the start has density at most `B` with respect to the equilibrium, then at
time `t` the law is within `B * (exp (-t / α) + √δ)` of the equilibrium. -/
theorem WeakPoincare.tv_push_le {μ : Ω → ℝ} {Q : Matrix Ω Ω ℝ} {α δ : ℝ}
    (hw : WeakPoincare μ Q α δ) (hQ : IsGenerator Q) (h : Reversible μ Q) (hα : 0 < α)
    (hδ : 0 ≤ δ) (hμ : IsProbability μ) (hpos : ∀ x, 0 < μ x) {ν : Ω → ℝ}
    (hν : IsProbability ν) {B : ℝ} (hB : ∀ x, ν x ≤ B * μ x) {t : ℝ} (ht : 0 ≤ t) :
    tv (push ν (semigroup Q t)) μ ≤ B * (Real.exp (-(t / α)) + √δ) := by
  obtain ⟨f, hf⟩ : ∃ f : Ω → ℝ, ∀ x, ν x = μ x * f x :=
    ⟨fun x ↦ ν x / μ x, fun x ↦ by
      have h1 : ν x = μ x * (ν x / μ x) := by
        rw [mul_div_assoc', mul_div_cancel_left₀ _ (hpos x).ne']
      exact h1⟩
  have hB0 : 0 ≤ B := by
    have h1 : (1 : ℝ) ≤ B := by
      calc (1 : ℝ) = ∑ x, ν x := hν.sum_eq_one.symm
        _ ≤ ∑ x, B * μ x := sum_le_sum fun x _ ↦ hB x
        _ = B := by rw [← mul_sum, hμ.sum_eq_one, mul_one]
    linarith
  have hfB : ∀ x, 0 ≤ f x ∧ f x ≤ B := by
    intro x
    constructor
    · have h1 := hν.nonneg x
      rw [hf x] at h1
      exact (mul_nonneg_iff_of_pos_left (hpos x)).1 h1
    · have h1 := hB x
      rw [hf x, mul_comm B] at h1
      exact le_of_mul_le_mul_left h1 (hpos x)
  have hmean : mean μ (evolve Q t f) = 1 := by
    rw [mean_evolve hQ h, mean, ← hν.sum_eq_one]
    exact sum_congr rfl fun x _ ↦ (hf x).symm
  have hpush : ∀ y, push ν (semigroup Q t) y = μ y * evolve Q t f y := by
    intro y
    rw [push, evolve, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hf x]
    linear_combination f x * h.semigroup_apply t x y
  have hvar : variance μ (evolve Q t f) ≤ (B * (Real.exp (-(t / α)) + √δ)) ^ 2 := by
    have h1 := hw.variance_evolve_le hQ h hα hδ hfB ht
    rw [sub_zero] at h1
    have h2 : Real.exp (-(2 / α * t)) = Real.exp (-(t / α)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (-(2 / α * t)) * variance μ f ≤ Real.exp (-(t / α)) ^ 2 * B ^ 2 := by
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simpa only [sub_zero] using variance_le_sq hμ hfB
    have h4 : 0 ≤ Real.exp (-(t / α)) * √δ * B ^ 2 :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (sq_nonneg _)
    have h5 : √δ ^ 2 = δ := Real.sq_sqrt hδ
    calc variance μ (evolve Q t f) ≤ Real.exp (-(t / α)) ^ 2 * B ^ 2 + √δ ^ 2 * B ^ 2 := by
          rw [h5]
          linarith
      _ ≤ (B * (Real.exp (-(t / α)) + √δ)) ^ 2 := by
          have h6 : (B * (Real.exp (-(t / α)) + √δ)) ^ 2 = Real.exp (-(t / α)) ^ 2 * B ^ 2 +
              √δ ^ 2 * B ^ 2 + 2 * (Real.exp (-(t / α)) * √δ * B ^ 2) := by ring
          rw [h6]
          linarith
  have hsum : ∑ y, |push ν (semigroup Q t) y - μ y| = mean μ fun y ↦ |evolve Q t f y - 1| := by
    rw [mean]
    refine sum_congr rfl fun y _ ↦ ?_
    have e : push ν (semigroup Q t) y - μ y = μ y * (evolve Q t f y - 1) := by
      rw [hpush y]
      ring
    rw [e, abs_mul, abs_of_nonneg (hμ.nonneg y)]
  have hR : 0 ≤ B * (Real.exp (-(t / α)) + √δ) :=
    mul_nonneg hB0 (add_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  have hsq : (mean μ fun y ↦ |evolve Q t f y - 1|) ^ 2 ≤
      (B * (Real.exp (-(t / α)) + √δ)) ^ 2 := by
    refine (sq_mean_le hμ _).trans (le_trans (le_of_eq ?_) hvar)
    rw [variance, hmean]
    exact sum_congr rfl fun y _ ↦ by simp only [sq_abs]
  have hle : (mean μ fun y ↦ |evolve Q t f y - 1|) ≤ B * (Real.exp (-(t / α)) + √δ) :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hR)
  rw [tv, hsum]
  linarith

/-! ## A chain of equilibria -/

/-- **A chain of equilibria.**  Stage `i` begins with a step `K i` and continues with the chain
`Q i` for a time `t`.  Its equilibrium is `π (i + 1)`, and after the step `K i` the equilibrium
`π i` of the stage before has density at most `B` with respect to it.  Then the errors of the stages
add up. -/
theorem tv_chain_le {n : ℕ} {ν π : ℕ → Ω → ℝ} {K Q : ℕ → Matrix Ω Ω ℝ} {α δ B t : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hπ : ∀ i ≤ n, IsProbability (π i))
    (hpos : ∀ i ≤ n, ∀ x, 0 < π i x) (hK : ∀ i < n, IsKernel (K i))
    (hQ : ∀ i < n, IsGenerator (Q i)) (hrev : ∀ i < n, Reversible (π (i + 1)) (Q i))
    (hw : ∀ i < n, WeakPoincare (π (i + 1)) (Q i) α δ)
    (hB : ∀ i < n, ∀ x, push (π i) (K i) x ≤ B * π (i + 1) x)
    (hν : ∀ i < n, ν (i + 1) = push (push (ν i) (K i)) (semigroup (Q i) t)) :
    tv (ν n) (π n) ≤ tv (ν 0) (π 0) + n * (B * (Real.exp (-(t / α)) + √δ)) := by
  have key : ∀ i ≤ n, tv (ν i) (π i) ≤
      tv (ν 0) (π 0) + i * (B * (Real.exp (-(t / α)) + √δ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp
    | succ i ih =>
      intro hi
      have hi' : i < n := hi
      have h1 := ih hi'.le
      have h2 : tv (ν (i + 1)) (push (push (π i) (K i)) (semigroup (Q i) t)) ≤ tv (ν i) (π i) := by
        rw [hν i hi']
        exact (((hQ i hi').isKernel_semigroup ht).tv_push_le _ _).trans
          ((hK i hi').tv_push_le _ _)
      have h3 := (hw i hi').tv_push_le (hQ i hi') (hrev i hi') hα hδ (hπ (i + 1) hi)
        (hpos (i + 1) hi) ((hK i hi').isProbability_push (hπ i hi'.le)) (hB i hi') ht
      have h4 := tv_triangle (ν (i + 1)) (push (push (π i) (K i)) (semigroup (Q i) t))
        (π (i + 1))
      push_cast
      linarith
  exact key n le_rfl

/-! ## Cutting off untypical states -/

omit [DecidableEq Ω] in
/-- **Cutting.**  Suppose that a Poincaré inequality with an error holds for the jumps `R` between
any two states.  Then it holds, up to a factor `2`, for the jumps between states with the property
`p` alone.  The error grows by the mass of the jumps that lead out of `p` or into `p`, and by the
probability of the states without `p`. -/
theorem variance_le_of_cut {μ : Ω → ℝ} (hμ : IsProbability μ) {R : Ω → Ω → ℝ}
    (hR : ∀ x y, 0 ≤ R x y) {C δ : ℝ} (hC : 0 ≤ C)
    (h : ∀ (g : Ω → ℝ) (a b : ℝ), (∀ x, a ≤ g x ∧ g x ≤ b) →
      variance μ g ≤ C * ∑ x, ∑ y, μ x * R x y * (g x - g y) ^ 2 + δ * (b - a) ^ 2)
    (p : Ω → Prop) [DecidablePred p] {g : Ω → ℝ} {a b : ℝ} (hg : ∀ x, a ≤ g x ∧ g x ≤ b) :
    variance μ g ≤
      2 * C * ∑ x, ∑ y, (if p x ∧ p y then μ x * R x y * (g x - g y) ^ 2 else 0) +
        (2 * δ + 2 * C * ∑ x, ∑ y, (if (p x ↔ p y) then 0 else μ x * R x y) +
          2 * ∑ x, if p x then 0 else μ x) * (b - a) ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k : Ω → ℝ, ∀ x, k x = if p x then g x else a := ⟨_, fun _ ↦ rfl⟩
  have hkb : ∀ x, a ≤ k x ∧ k x ≤ b := by
    intro x
    rw [hk x]
    split_ifs
    · exact hg x
    · exact ⟨le_rfl, (hg x).1.trans (hg x).2⟩
  have h1 : ∑ x, ∑ y, μ x * R x y * (k x - k y) ^ 2 ≤
      ∑ x, ∑ y, (if p x ∧ p y then μ x * R x y * (g x - g y) ^ 2 else 0) +
        (∑ x, ∑ y, if (p x ↔ p y) then 0 else μ x * R x y) * (b - a) ^ 2 := by
    simp only [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
    have hm : 0 ≤ μ x * R x y := mul_nonneg (hμ.nonneg x) (hR x y)
    have hd : (k x - k y) ^ 2 ≤ (b - a) ^ 2 :=
      sq_le_sq' (by linarith [(hkb x).1, (hkb y).2]) (by linarith [(hkb x).2, (hkb y).1])
    by_cases hx : p x <;> by_cases hy : p y
    · simp [hk, hx, hy]
    · simpa [hx, hy] using mul_le_mul_of_nonneg_left hd hm
    · simpa [hx, hy] using mul_le_mul_of_nonneg_left hd hm
    · simp [hk, hx, hy]
  have h2 : variance μ g ≤
      2 * variance μ k + 2 * ((∑ x, if p x then 0 else μ x) * (b - a) ^ 2) := by
    refine (variance_le_sum hμ g (mean μ k)).trans ?_
    rw [variance]
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : p x
    · have e : k x = g x := by rw [hk x, ite_eq_left hx]
      rw [ite_eq_left hx, e]
      linarith [mul_nonneg (hμ.nonneg x) (sq_nonneg (g x - mean μ k))]
    · have hd : (g x - k x) ^ 2 ≤ (b - a) ^ 2 :=
        sq_le_sq' (by linarith [(hg x).1, (hkb x).2]) (by linarith [(hg x).2, (hkb x).1])
      have h3 : (g x - mean μ k) ^ 2 ≤ 2 * (k x - mean μ k) ^ 2 + 2 * (b - a) ^ 2 := by
        nlinarith [sq_nonneg (g x - k x - (k x - mean μ k))]
      rw [ite_eq_right hx]
      linarith [mul_le_mul_of_nonneg_left h3 (hμ.nonneg x)]
  have h4 := h k a b hkb
  have h5 := mul_le_mul_of_nonneg_left h1 hC
  linarith

end FiniteMarkov
