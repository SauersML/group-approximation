/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.GrowthBound.Mean
public import FiniteRangeExclusion.Growth.Rings.BoxAdjoint

/-!
# Exact exponential moments for a start with independent steps

A step of the start goes up with probability `stepUp a = (1 + tanh a) / 2` on the left of the origin
and with probability `stepUp b` on its right.  The left end of the window rises at the rate
`stepUp (-a)`, the right end at the rate `stepUp b`.  Then, with `X` the rise of the height at the
origin up to time `T`,

`E exp ((a - b) * X) = exp ((tanh a - tanh b) / 2 * T)`   (`riseMean_exp`).

By `Exact.lean` the generator multiplies a weighted sum over all starts by a number; here the
weights of `Exact.lean` are compared with the probabilities of the steps (`exists_weight`).

For last passage percolation the corresponding identity is due to E. Rains, arXiv:math/0004082, and
E. Emrah, C. Janjigian and T. Seppäläinen, arXiv:2004.04285, Proposition 2.1, gave it a short proof.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

open Rings

/-! ### The probabilities of the steps -/

theorem stepUp_eq_div (a : ℝ) : stepUp a = Real.exp (2 * a) / (1 + Real.exp (2 * a)) := by
  have h1 : Real.exp (2 * a) = Real.exp a * Real.exp a := by
    rw [two_mul, Real.exp_add]
  have h2 : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [stepUp, Real.cosh_eq, h1, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-Real.exp a) * h2

theorem stepUp_neg_eq_div (a : ℝ) : stepUp (-a) = 1 / (1 + Real.exp (2 * a)) := by
  have h : 1 + Real.exp (2 * a) ≠ 0 := by positivity
  have h1 := div_self h
  rw [add_div] at h1
  rw [stepUp_neg, stepUp_eq_div]
  linarith

theorem stepUp_mem (a : ℝ) : 0 ≤ stepUp a ∧ stepUp a ≤ 1 := by
  have h1 := stepUp_nonneg a
  have h2 := stepUp_nonneg (-a)
  rw [stepUp_neg] at h2
  exact ⟨h1, by linarith⟩

theorem stepUp_at_zero : stepUp 0 = 1 / 2 := by
  rw [stepUp_eq, Real.tanh_zero, add_zero]

/-- The quotient of the probabilities of a step up and of a step down is `exp (2 a)`. -/
theorem stepUp_ratio (a : ℝ) : stepUp a = (1 - stepUp a) * Real.exp (2 * a) := by
  rw [← stepUp_neg, stepUp_neg_eq_div, stepUp_eq_div]
  ring

/-! ### The weights -/

/-- The probabilities of the steps, times `exp (-s * height at the origin)`, are proportional to
`u ^ (number of steps up)`, if the quotient of the probabilities of a step up and of a step down is
`exp (2 * s) * u` on the left of the origin and `u` on its right. -/
theorem exists_weight {M : ℕ} {p : ℕ → ℝ} {s u : ℝ}
    (h1 : ∀ k < M, p k * Real.exp (-(2 * s)) = (1 - p k) * u)
    (h2 : ∀ k, M ≤ k → p k = (1 - p k) * u) (n : ℕ) :
    ∃ K : ℝ, ∀ g : Finset ℕ → ℝ, coin p n (fun A ↦ Real.exp (-(s * path A M)) * g A) =
      K * ∑ A ∈ (range n).powerset, u ^ #A * g A := by
  induction n with
  | zero =>
    refine ⟨Real.exp (-(s * path ∅ M)), fun g ↦ ?_⟩
    rw [coin_zero, range_zero, powerset_empty, sum_singleton, card_empty, pow_zero, one_mul]
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K * (1 - p n), fun g ↦ ?_⟩
    obtain ⟨c, hc, hpc⟩ : ∃ c : ℝ, (∀ A ⊆ range n,
        Real.exp (-(s * path (insert n A) M)) * g (insert n A) =
          c * (Real.exp (-(s * path A M)) * g (insert n A))) ∧ p n * c = (1 - p n) * u := by
      have hmem : ∀ A ⊆ range n, n ∉ A := fun A hA h ↦ notMem_range_self (hA h)
      rcases lt_or_ge n M with hn | hn
      · refine ⟨Real.exp (-(2 * s)), fun A hA ↦ ?_, h1 n hn⟩
        rw [path_insert (hmem A hA), if_pos hn, ← mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring
      · refine ⟨1, fun A hA ↦ ?_, by rw [mul_one]; exact h2 n hn⟩
        rw [path_insert (hmem A hA), if_neg (not_lt.2 hn), add_zero, one_mul]
    have h3 : ∑ A ∈ (range n).powerset, u ^ #(insert n A) * g (insert n A) =
        u * ∑ A ∈ (range n).powerset, u ^ #A * g (insert n A) := by
      rw [mul_sum]
      refine sum_congr rfl fun A hA ↦ ?_
      have h4 : n ∉ A := fun h ↦ notMem_range_self (mem_powerset.1 hA h)
      rw [card_insert_of_notMem h4, pow_succ]
      ring
    rw [coin_succ, hK, coin_congr hc, coin_mul_left, hK fun A ↦ g (insert n A), range_add_one,
      sum_powerset_insert notMem_range_self, h3]
    linear_combination (K * ∑ A ∈ (range n).powerset, u ^ #A * g (insert n A)) * hpc

/-! ### The moments -/

/-- The functions to which the balance of `Exact.lean` applies. -/
def Balanced (n : ℕ) (t : ℝ) (f : (ℕ → ℤ) → ℝ) : Prop :=
  (∀ h, f (fun x ↦ h x + 2) = t * f h) ∧ ∀ h g : ℕ → ℤ, (∀ x ≤ n, h x = g x) → f h = f g

/-- **Exact exponential moments.** -/
theorem riseMean_exp {M : ℕ} (hM : 0 < M) (a b T : ℝ) :
    riseMean M (stepUp a) (stepUp b) (opened (2 * M) (stepUp (-a)) (stepUp b)) T
      (fun x ↦ Real.exp ((a - b) * x)) = Real.exp ((Real.tanh a - Real.tanh b) / 2 * T) := by
  have hn : 0 < 2 * M := by omega
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (2 * b) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (2 * (a - b)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = opened (2 * M) (stepUp (-a)) (stepUp b) := ⟨_, rfl⟩
  have hut : u * t = Real.exp (2 * a) := by
    rw [hu, ht, ← Real.exp_add]
    congr 1
    ring
  have hu0 : 0 < u := by
    rw [hu]
    exact Real.exp_pos _
  have ht0 : 0 < t := by
    rw [ht]
    exact Real.exp_pos _
  have hR' : R = opened (2 * M) (1 / (1 + u * t)) (u / (1 + u)) := by
    rw [hR, hut, hu, stepUp_neg_eq_div, stepUp_eq_div b]
  have hsteady : Steady M R := by
    rw [hR]
    exact steady_opened hM (stepUp_mem _).1 (stepUp_mem _).1
  -- the weights
  obtain ⟨K, hK⟩ := exists_weight (M := M) (p := split M (stepUp a) (stepUp b)) (s := a - b)
    (u := u)
    (fun k hk ↦ by
      have h1 := stepUp_ratio a
      have h2 : Real.exp (2 * a) * Real.exp (-(2 * (a - b))) = u := by
        rw [hu, ← Real.exp_add]
        congr 1
        ring
      rw [split_left hk]
      calc stepUp a * Real.exp (-(2 * (a - b)))
          = (1 - stepUp a) * Real.exp (2 * a) * Real.exp (-(2 * (a - b))) := by rw [← h1]
        _ = (1 - stepUp a) * u := by rw [mul_assoc, h2])
    (fun k hk ↦ by
      rw [split_right hk, hu]
      exact stepUp_ratio b) (2 * M)
  -- the function of the height at the origin
  obtain ⟨f, hf⟩ : ∃ f : (ℕ → ℤ) → ℝ, f = fun h ↦ Real.exp ((a - b) * h M) := ⟨_, rfl⟩
  have hbal : Balanced (2 * M) t f := by
    rw [hf]
    constructor
    · intro h
      change Real.exp ((a - b) * ((h M + 2 : ℤ) : ℝ)) = t * Real.exp ((a - b) * h M)
      rw [ht, ← Real.exp_add]
      congr 1
      push_cast
      ring
    · intro h g hg
      change Real.exp ((a - b) * h M) = Real.exp ((a - b) * g M)
      rw [hg M (by omega)]
  have htame : R.Tame f := by
    have h1 := hsteady.tame (fun x ↦ Real.exp ((a - b) * (x - (0 : ℝ)))) (mild_exp (a - b) 0)
    simp only [sub_zero] at h1
    rw [hf]
    exact h1
  have hsemi := sum_semi (R := R) (s := (range (2 * M)).powerset) (w := fun A ↦ u ^ #A) (x := path)
    (P := Balanced (2 * M) t) (c := 1 - 1 / (1 + u * t) - u / (1 + u))
    (fun g hg ↦ by
      rw [hR']
      exact ⟨gen_opened_shift _ _ hg.1, gen_opened_local hn _ _ hg.2⟩)
    (fun g hg ↦ by
      rw [hR']
      exact whole_gen_opened hn hu0 ht0 hg.1 hg.2) hbal htame T
  -- the constant
  have hrate : (1 - 1 / (1 + u * t) - u / (1 + u)) * T =
      (Real.tanh a - Real.tanh b) / 2 * T := by
    rw [hut, ← stepUp_neg_eq_div, hu, ← stepUp_eq_div, stepUp_neg, stepUp_eq, stepUp_eq]
    ring
  rw [hrate] at hsemi
  -- the mean at time `T` and at time `0`
  have h1 : riseMean M (stepUp a) (stepUp b) R T (fun x ↦ Real.exp ((a - b) * x)) =
      coin (split M (stepUp a) (stepUp b)) (2 * M) fun A ↦
        Real.exp (-((a - b) * path A M)) * R.semi T f (path A) := by
    refine congrArg (coin (split M (stepUp a) (stepUp b)) (2 * M)) (funext fun A ↦ ?_)
    rw [← semi_mul_left]
    refine congrArg (fun F ↦ R.semi T F (path A)) (funext fun h ↦ ?_)
    rw [hf]
    change Real.exp ((a - b) * ((h M - path A M : ℤ) : ℝ)) =
      Real.exp (-((a - b) * path A M)) * Real.exp ((a - b) * h M)
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have h2 : coin (split M (stepUp a) (stepUp b)) (2 * M)
      (fun A ↦ Real.exp (-((a - b) * path A M)) * f (path A)) = 1 := by
    have e : (fun A : Finset ℕ ↦ Real.exp (-((a - b) * path A M)) * f (path A)) = fun _ ↦ 1 := by
      funext A
      rw [hf]
      change Real.exp (-((a - b) * path A M)) * Real.exp ((a - b) * path A M) = 1
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [e, coin_const]
  rw [hK] at h2
  rw [← hR, h1, hK, hsemi]
  calc K * (Real.exp ((Real.tanh a - Real.tanh b) / 2 * T) *
        ∑ A ∈ (range (2 * M)).powerset, u ^ #A * f (path A))
      = Real.exp ((Real.tanh a - Real.tanh b) / 2 * T) *
          (K * ∑ A ∈ (range (2 * M)).powerset, u ^ #A * f (path A)) := by ring
    _ = Real.exp ((Real.tanh a - Real.tanh b) / 2 * T) := by rw [h2, mul_one]

/-- The same for the rise minus a number `d`, with `s = a - b`. -/
theorem riseMean_exp_sub {M : ℕ} (hM : 0 < M) {a b s : ℝ} (hs : a - b = s) (T d : ℝ) :
    riseMean M (stepUp a) (stepUp b) (opened (2 * M) (stepUp (-a)) (stepUp b)) T
      (fun x ↦ Real.exp (s * (x - d))) =
        Real.exp ((Real.tanh a - Real.tanh b) / 2 * T - s * d) := by
  subst hs
  have e : (fun x : ℤ ↦ Real.exp ((a - b) * (x - d))) =
      fun x : ℤ ↦ Real.exp (-((a - b) * d)) * Real.exp ((a - b) * x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, riseMean_mul_left M (stepUp a) (stepUp b) _ T (Real.exp (-((a - b) * d)))
    fun x ↦ Real.exp ((a - b) * x), riseMean_exp hM, ← Real.exp_add]
  congr 1
  ring

end FiniteRangeExclusion.Growth.Variance
