/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.MarkovChain.Moves
public import ColdIsingPlusStart.MarkovChain.WeakPoincare

/-!
# Comparing Markov chains, and monotone spin dynamics

* `evolve_le_evolve`: two chains, on two finite sets, are compared through a relation between their
  states.  If one step respects the relation, so does the whole evolution.  This does the work of a
  coupling of the two chains, without a joint law.
* `evolve_comp`: a map between the states that is compatible with the generators is compatible with
  the evolutions.
* `heatBath p`: the dynamics of spins `σ : V → Bool`, where each spin is drawn anew at rate one and
  becomes `true` with probability `p σ v`.  The values `0` and `1` of `p` are frozen spins.
* `evolve_heatBath_le`: a larger rule `p` and a larger start give a larger process.
* `tv_heatBath_le`: for a monotone rule, the distance of the laws from any two starts is at most
  twice the sum over the sites of the difference between the starts `⊤` and `⊥`.
* `rule w`: the conditional probabilities of a positive weight `w`.  The dynamics is reversible for
  `w` (`reversible_heatBath`), and the rule is monotone if `w` satisfies the lattice condition of
  Fortuin, Kasteleyn and Ginibre (`rule_le`).
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteMarkov

/-! ## Comparison through a relation -/

section Compare

variable {Ω Ω' : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']

theorem hasSum_exp_sum (A : Matrix Ω Ω ℝ) (f : Ω → ℝ) (x : Ω) :
    HasSum (fun k : ℕ ↦ (k ! : ℝ)⁻¹ * ∑ u, (A ^ k) x u * f u)
      (∑ u, NormedSpace.exp A x u * f u) := by
  have h : HasSum (fun k : ℕ ↦ ∑ u, (k ! : ℝ)⁻¹ * (A ^ k) x u * f u)
      (∑ u, NormedSpace.exp A x u * f u) :=
    hasSum_sum fun u _ ↦ (hasSum_exp_apply A x u).mul_right (f u)
  have e : (fun k : ℕ ↦ (k ! : ℝ)⁻¹ * ∑ u, (A ^ k) x u * f u) =
      fun k : ℕ ↦ ∑ u, (k ! : ℝ)⁻¹ * (A ^ k) x u * f u := by
    funext k
    rw [mul_sum]
    exact sum_congr rfl fun u _ ↦ (mul_assoc _ _ _).symm
  rw [e]
  exact h

theorem sum_pow_succ_mul (A : Matrix Ω Ω ℝ) (f : Ω → ℝ) (k : ℕ) (x : Ω) :
    ∑ u, (A ^ (k + 1)) x u * f u = ∑ z, A x z * ∑ u, (A ^ k) z u * f u := by
  have h : ∀ u, (A ^ (k + 1)) x u * f u = ∑ z, A x z * ((A ^ k) z u * f u) := by
    intro u
    rw [pow_succ', Matrix.mul_apply, sum_mul]
    exact sum_congr rfl fun z _ ↦ mul_assoc _ _ _
  rw [sum_congr rfl fun u _ ↦ h u, sum_comm]
  exact sum_congr rfl fun z _ ↦ (mul_sum _ _ _).symm

/-- If the matrices `A` and `A'` respect a relation, so do their exponentials. -/
theorem sum_exp_le_sum_exp {rel : Ω → Ω' → Prop} {A : Matrix Ω Ω ℝ} {A' : Matrix Ω' Ω' ℝ}
    (h : ∀ (f : Ω → ℝ) (g : Ω' → ℝ), (∀ x y, rel x y → f x ≤ g y) →
      ∀ x y, rel x y → ∑ u, A x u * f u ≤ ∑ u, A' y u * g u)
    {f : Ω → ℝ} {g : Ω' → ℝ} (hfg : ∀ x y, rel x y → f x ≤ g y) {x : Ω} {y : Ω'}
    (hxy : rel x y) :
    ∑ u, NormedSpace.exp A x u * f u ≤ ∑ u, NormedSpace.exp A' y u * g u := by
  have hpow : ∀ (k : ℕ) (x : Ω) (y : Ω'), rel x y →
      ∑ u, (A ^ k) x u * f u ≤ ∑ u, (A' ^ k) y u * g u := by
    intro k
    induction k with
    | zero =>
      intro x y hxy
      simpa [Matrix.one_apply] using hfg x y hxy
    | succ k ih =>
      intro x y hxy
      rw [sum_pow_succ_mul, sum_pow_succ_mul]
      exact h (fun z ↦ ∑ u, (A ^ k) z u * f u) (fun z ↦ ∑ u, (A' ^ k) z u * g u) ih x y hxy
  refine hasSum_le (fun k ↦ ?_) (hasSum_exp_sum A f x) (hasSum_exp_sum A' g y)
  exact mul_le_mul_of_nonneg_left (hpow k x y hxy) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem evolve_eq (Q : Matrix Ω Ω ℝ) (t r : ℝ) (f : Ω → ℝ) (x : Ω) :
    evolve Q t f x = Real.exp (-(t * r)) *
      ∑ u, NormedSpace.exp (t • Q + (t * r) • (1 : Matrix Ω Ω ℝ)) x u * f u := by
  rw [evolve, semigroup_eq Q t r, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem sum_shift_mul (Q : Matrix Ω Ω ℝ) (t r : ℝ) (f : Ω → ℝ) (x : Ω) :
    ∑ u, (t • Q + (t * r) • (1 : Matrix Ω Ω ℝ)) x u * f u =
      t * (r * f x + ∑ u, Q x u * f u) := by
  have h : ∀ u, (t • Q + (t * r) • (1 : Matrix Ω Ω ℝ)) x u * f u =
      t * (Q x u * f u) + t * r * if x = u then f u else 0 := by
    intro u
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.one_apply]
    split_ifs <;> ring
  rw [sum_congr rfl fun u _ ↦ h u, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq,
    ite_eq_left (mem_univ x)]
  ring

/-- **Comparison of two chains.**  Let `rel` be a relation between the states of two chains.  Call
`f` and `g` related if `f x ≤ g y` for all related `x` and `y`.  If one step, with a waiting rate
`r`, takes related functions to related functions, so does the evolution up to any time. -/
theorem evolve_le_evolve {rel : Ω → Ω' → Prop} {Q : Matrix Ω Ω ℝ} {Q' : Matrix Ω' Ω' ℝ} {r : ℝ}
    (h : ∀ (f : Ω → ℝ) (g : Ω' → ℝ), (∀ x y, rel x y → f x ≤ g y) →
      ∀ x y, rel x y → r * f x + ∑ u, Q x u * f u ≤ r * g y + ∑ u, Q' y u * g u)
    {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} {g : Ω' → ℝ} (hfg : ∀ x y, rel x y → f x ≤ g y)
    {x : Ω} {y : Ω'} (hxy : rel x y) : evolve Q t f x ≤ evolve Q' t g y := by
  rw [evolve_eq Q t r, evolve_eq Q' t r]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine sum_exp_le_sum_exp (rel := rel) (fun f g hfg x y hxy ↦ ?_) hfg hxy
  rw [sum_shift_mul, sum_shift_mul]
  exact mul_le_mul_of_nonneg_left (h f g hfg x y hxy) ht

/-- A map between the states that is compatible with the generators is compatible with the
evolutions. -/
theorem evolve_comp {Q : Matrix Ω Ω ℝ} {Q' : Matrix Ω' Ω' ℝ} (e : Ω → Ω')
    (h : ∀ (g : Ω' → ℝ) (x : Ω), ∑ u, Q' (e x) u * g u = ∑ u, Q x u * g (e u))
    (t : ℝ) (g : Ω' → ℝ) (x : Ω) :
    evolve Q' t g (e x) = evolve Q t (fun u ↦ g (e u)) x := by
  have hsum : ∀ k : ℕ, ∀ x, ∑ u, ((t • Q') ^ k) (e x) u * g u =
      ∑ u, ((t • Q) ^ k) x u * g (e u) := by
    have hgen : ∀ k : ℕ, ∀ (g : Ω' → ℝ) (x : Ω), ∑ u, ((t • Q') ^ k) (e x) u * g u =
        ∑ u, ((t • Q) ^ k) x u * g (e u) := by
      intro k
      induction k with
      | zero =>
        intro g x
        simp [Matrix.one_apply]
      | succ k ih =>
        intro g x
        rw [sum_pow_succ_mul, sum_pow_succ_mul]
        have h1 : ∀ z, ∑ u, ((t • Q) ^ k) z u * g (e u) = ∑ u, ((t • Q') ^ k) (e z) u * g u :=
          fun z ↦ (ih g z).symm
        have h2 := h (fun z ↦ ∑ u, ((t • Q') ^ k) z u * g u) x
        have h3 : ∀ z, (t • Q') (e x) z * ∑ u, ((t • Q') ^ k) z u * g u =
            t * (Q' (e x) z * ∑ u, ((t • Q') ^ k) z u * g u) := fun z ↦ by
          rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
        have h4 : ∀ z, (t • Q) x z * ∑ u, ((t • Q) ^ k) z u * g (e u) =
            t * (Q x z * ∑ u, ((t • Q') ^ k) (e z) u * g u) := fun z ↦ by
          rw [h1 z, Matrix.smul_apply, smul_eq_mul, mul_assoc]
        rw [sum_congr rfl fun z _ ↦ h3 z, sum_congr rfl fun z _ ↦ h4 z, ← mul_sum, ← mul_sum, h2]
    exact fun k ↦ hgen k g
  have h1 := hasSum_exp_sum (t • Q') g (e x)
  simp only [hsum] at h1
  exact h1.unique (hasSum_exp_sum (t • Q) (fun u ↦ g (e u)) x)

omit [DecidableEq Ω] in
theorem mean_push (ν : Ω → ℝ) (K : Matrix Ω Ω ℝ) (f : Ω → ℝ) :
    mean (push ν K) f = ∑ x, ν x * ∑ y, K x y * f y := by
  simp only [mean, push, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ mul_assoc _ _ _

/-- A reversible law is stationary. -/
theorem Reversible.push_semigroup {μ : Ω → ℝ} {Q : Matrix Ω Ω ℝ} (h : Reversible μ Q)
    (hQ : IsGenerator Q) (t : ℝ) : push μ (semigroup Q t) = μ := by
  funext y
  calc push μ (semigroup Q t) y = ∑ x, μ y * semigroup Q t y x :=
        sum_congr rfl fun x _ ↦ h.semigroup_apply t x y
    _ = μ y := by rw [← mul_sum, hQ.sum_semigroup t y, mul_one]

end Compare

/-! ## Spins -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The spin at `v`, as a number. -/
def spinAt (v : V) (σ : V → Bool) : ℝ :=
  if σ v then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem spinAt_nonneg (v : V) (σ : V → Bool) : 0 ≤ spinAt v σ := by
  unfold spinAt
  split_ifs
  · exact zero_le_one
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
theorem spinAt_mono (v : V) : Monotone (spinAt v) := by
  intro σ τ h
  have h1 : σ v ≤ τ v := h v
  unfold spinAt
  cases hσ : σ v <;> cases hτ : τ v
  · simp
  · simp
  · rw [hσ, hτ] at h1
    exact absurd h1 (by decide)
  · simp

omit [DecidableEq V] in
/-- If `σ < τ`, then `τ` has at least one more site with the value `true`. -/
theorem sum_spinAt_add_one_le {σ τ : V → Bool} (h : σ ≤ τ) (hne : σ ≠ τ) :
    ∑ v, spinAt v σ + 1 ≤ ∑ v, spinAt v τ := by
  classical
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hne
  have h1 : σ w = false ∧ τ w = true := by
    have h2 : σ w ≤ τ w := h w
    cases hσ : σ w <;> cases hτ : τ w
    · exact absurd (hσ.trans hτ.symm) hw
    · exact ⟨rfl, rfl⟩
    · rw [hσ, hτ] at h2
      exact absurd h2 (by decide)
    · exact absurd (hσ.trans hτ.symm) hw
  have h3 : ∑ v, (spinAt v σ + if v = w then 1 else 0) ≤ ∑ v, spinAt v τ := by
    refine sum_le_sum fun v _ ↦ ?_
    by_cases hv : v = w
    · rw [ite_eq_left hv, hv, spinAt, spinAt, h1.1, h1.2]
      simp
    · rw [ite_eq_right hv, add_zero]
      exact spinAt_mono v h
  rwa [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ w)] at h3

/-- **The distance of two laws between two others.**  Let `ν₁` and `ν₂` lie between `lo` and `hi` in
the stochastic order.  Then their distance is at most twice the sum over the sites of the difference
of the means of the spins under `hi` and `lo`. -/
theorem tv_le_of_between {ν₁ ν₂ lo hi : (V → Bool) → ℝ} (hν₁ : IsProbability ν₁)
    (hν₂ : IsProbability ν₂)
    (h₁ : ∀ f, Monotone f → mean lo f ≤ mean ν₁ f ∧ mean ν₁ f ≤ mean hi f)
    (h₂ : ∀ f, Monotone f → mean lo f ≤ mean ν₂ f ∧ mean ν₂ f ≤ mean hi f) :
    tv ν₁ ν₂ ≤ 2 * ∑ v, (mean hi (spinAt v) - mean lo (spinAt v)) := by
  obtain ⟨N, hN⟩ : ∃ N : (V → Bool) → ℝ, ∀ σ, N σ = ∑ v, spinAt v σ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : (V → Bool) → ℝ, ∀ σ, a σ = if ν₂ σ ≤ ν₁ σ then 1 else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have ha0 : ∀ σ, 0 ≤ a σ ∧ a σ ≤ 1 := by
    intro σ
    rw [ha σ]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hstep : ∀ σ τ, σ ≤ τ → σ ≠ τ → N σ + 1 ≤ N τ := by
    intro σ τ h hne
    rw [hN, hN]
    exact sum_spinAt_add_one_le h hne
  have hm0 : Monotone N := by
    intro σ τ h
    rw [hN, hN]
    exact sum_le_sum fun v _ ↦ spinAt_mono v h
  have hm1 : Monotone fun σ ↦ N σ - a σ := by
    intro σ τ h
    have h1 : N σ - a σ ≤ N τ - a τ := by
      by_cases hne : σ = τ
      · rw [hne]
      · linarith [hstep σ τ h hne, (ha0 σ).1, (ha0 τ).2]
    exact h1
  have hm2 : Monotone fun σ ↦ N σ + a σ := by
    intro σ τ h
    have h1 : N σ + a σ ≤ N τ + a τ := by
      by_cases hne : σ = τ
      · rw [hne]
      · linarith [hstep σ τ h hne, (ha0 σ).2, (ha0 τ).1]
    exact h1
  have hsub : ∀ ν : (V → Bool) → ℝ, mean ν (fun σ ↦ N σ - a σ) = mean ν N - mean ν a := by
    intro ν
    simp only [mean, mul_sub, sum_sub_distrib]
  have hadd : ∀ ν : (V → Bool) → ℝ, mean ν (fun σ ↦ N σ + a σ) = mean ν N + mean ν a := by
    intro ν
    simp only [mean, mul_add, sum_add_distrib]
  have hNsum : ∀ ν : (V → Bool) → ℝ, mean ν N = ∑ v, mean ν (spinAt v) := by
    intro ν
    simp only [mean, hN, mul_sum]
    exact sum_comm
  have htv : tv ν₁ ν₂ = mean ν₁ a - mean ν₂ a := by
    have e : ∀ σ, |ν₁ σ - ν₂ σ| = 2 * (ν₁ σ * a σ - ν₂ σ * a σ) - (ν₁ σ - ν₂ σ) := by
      intro σ
      rw [ha σ]
      split_ifs with h
      · rw [abs_of_nonneg (sub_nonneg.2 h)]
        ring
      · rw [abs_of_nonpos (sub_nonpos.2 (not_le.1 h).le)]
        ring
    rw [tv, sum_congr rfl fun σ _ ↦ e σ, sum_sub_distrib, ← mul_sum, sum_sub_distrib,
      sum_sub_distrib, hν₁.sum_eq_one, hν₂.sum_eq_one, mean, mean]
    ring
  have g1 := h₁ _ hm1
  have g2 := h₂ _ hm2
  have g3 := h₁ N hm0
  have g4 := h₂ N hm0
  rw [hsub, hsub, hsub] at g1
  rw [hadd, hadd, hadd] at g2
  rw [htv, sum_sub_distrib, ← hNsum, ← hNsum]
  linarith [g1.1, g2.1, g3.2, g4.2]

/-! ## The heat bath dynamics -/

/-- The generator of the dynamics in which each spin is drawn anew at rate one, and the spin at `v`
becomes `true` with probability `p σ v`.  It is written with the flips of single spins. -/
def heatBath (p : (V → Bool) → V → ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  ofMoves (fun σ v ↦ if σ v then 1 - p σ v else p σ v) fun σ v ↦ Function.update σ v (!σ v)

theorem isGenerator_heatBath {p : (V → Bool) → V → ℝ} (hp : ∀ σ v, 0 ≤ p σ v ∧ p σ v ≤ 1) :
    IsGenerator (heatBath p) := by
  refine isGenerator_ofMoves (fun σ v ↦ ?_) _
  have h : 0 ≤ if σ v then 1 - p σ v else p σ v := by
    split_ifs
    · exact sub_nonneg.2 (hp σ v).2
    · exact (hp σ v).1
  exact h

/-- The generator of the heat bath dynamics, applied to a function. -/
theorem sum_heatBath_mul (p : (V → Bool) → V → ℝ) (σ : V → Bool) (f : (V → Bool) → ℝ) :
    ∑ τ, heatBath p σ τ * f τ = ∑ v, (p σ v * f (Function.update σ v true) +
      (1 - p σ v) * f (Function.update σ v false) - f σ) := by
  have key : ∀ v, (if σ v then 1 - p σ v else p σ v) * (f (Function.update σ v (!σ v)) - f σ) =
      p σ v * f (Function.update σ v true) + (1 - p σ v) * f (Function.update σ v false) -
        f σ := by
    intro v
    have h : Function.update σ v (σ v) = σ := Function.update_eq_self v σ
    cases hσ : σ v
    · rw [hσ] at h
      rw [h]
      simp only [Bool.not_false, Bool.false_eq_true, if_false]
      ring
    · rw [hσ] at h
      rw [h]
      simp only [Bool.not_true, if_true]
      ring
  rw [heatBath, sum_ofMoves_mul]
  exact sum_congr rfl fun v _ ↦ key v

omit [Fintype V] in
theorem update_le_update {σ τ : V → Bool} (h : σ ≤ τ) (v : V) {a b : Bool} (hab : a ≤ b) :
    Function.update σ v a ≤ Function.update τ v b := by
  intro w
  by_cases hw : w = v
  · rw [hw, Function.update_self, Function.update_self]
    exact hab
  · rw [Function.update_of_ne hw, Function.update_of_ne hw]
    exact h w

/-- **A larger rule and a larger start give a larger process.** -/
theorem evolve_heatBath_le {p q : (V → Bool) → V → ℝ} (hp : ∀ σ v, 0 ≤ p σ v)
    (hq : ∀ σ v, q σ v ≤ 1) (hpq : ∀ σ τ, σ ≤ τ → ∀ v, p σ v ≤ q τ v) {t : ℝ} (ht : 0 ≤ t)
    {f g : (V → Bool) → ℝ} (hfg : ∀ σ τ, σ ≤ τ → f σ ≤ g τ) {σ τ : V → Bool} (h : σ ≤ τ) :
    evolve (heatBath p) t f σ ≤ evolve (heatBath q) t g τ := by
  refine evolve_le_evolve (rel := fun σ τ ↦ σ ≤ τ) (r := (Fintype.card V : ℝ)) ?_ ht hfg h
  intro f g hfg σ τ h
  have e : ∀ c : ℝ, (Fintype.card V : ℝ) * c = ∑ _v : V, c := by
    intro c
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [sum_heatBath_mul, sum_heatBath_mul, e, e, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  have h1 := hfg _ _ (update_le_update h v (le_refl true))
  have h2 := hfg _ _ (update_le_update h v (le_refl false))
  have h3 := hfg _ _ (update_le_update h v (by decide : false ≤ true))
  have h4 := mul_nonneg (hp σ v) (sub_nonneg.2 h1)
  have h5 := mul_nonneg (sub_nonneg.2 (hpq σ τ h v)) (sub_nonneg.2 h3)
  have h6 := mul_nonneg (sub_nonneg.2 (hq τ v)) (sub_nonneg.2 h2)
  linarith

/-- **Two starts of a monotone dynamics.**  If the rule is monotone, the distance of the laws at
time `t` from any two starts is controlled by the starts `⊤` (all spins `true`) and `⊥`. -/
theorem tv_heatBath_le {p : (V → Bool) → V → ℝ} (hp : ∀ σ v, 0 ≤ p σ v ∧ p σ v ≤ 1)
    (hmono : ∀ σ τ, σ ≤ τ → ∀ v, p σ v ≤ p τ v) {t : ℝ} (ht : 0 ≤ t)
    {ν₁ ν₂ : (V → Bool) → ℝ} (hν₁ : IsProbability ν₁) (hν₂ : IsProbability ν₂) :
    tv (push ν₁ (semigroup (heatBath p) t)) (push ν₂ (semigroup (heatBath p) t)) ≤
      2 * ∑ v, (evolve (heatBath p) t (spinAt v) ⊤ - evolve (heatBath p) t (spinAt v) ⊥) := by
  have hK := (isGenerator_heatBath hp).isKernel_semigroup ht
  have hbetween : ∀ ν : (V → Bool) → ℝ, IsProbability ν → ∀ f, Monotone f →
      mean (fun τ ↦ semigroup (heatBath p) t ⊥ τ) f ≤ mean (push ν (semigroup (heatBath p) t)) f ∧
        mean (push ν (semigroup (heatBath p) t)) f ≤
          mean (fun τ ↦ semigroup (heatBath p) t ⊤ τ) f := by
    intro ν hν f hf
    have h1 : ∀ {σ τ : V → Bool}, σ ≤ τ →
        evolve (heatBath p) t f σ ≤ evolve (heatBath p) t f τ := fun h ↦
      evolve_heatBath_le (fun σ v ↦ (hp σ v).1) (fun σ v ↦ (hp σ v).2) hmono ht
        (fun σ τ h ↦ hf h) h
    have h2 : ∀ c : ℝ, ∑ σ, ν σ * c = c := by
      intro c
      rw [← sum_mul, hν.sum_eq_one, one_mul]
    rw [mean_push]
    constructor
    · calc mean (fun τ ↦ semigroup (heatBath p) t ⊥ τ) f
          = ∑ σ, ν σ * evolve (heatBath p) t f ⊥ := (h2 _).symm
        _ ≤ ∑ σ, ν σ * ∑ τ, semigroup (heatBath p) t σ τ * f τ :=
            sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (h1 bot_le) (hν.nonneg σ)
    · calc ∑ σ, ν σ * ∑ τ, semigroup (heatBath p) t σ τ * f τ
          ≤ ∑ σ, ν σ * evolve (heatBath p) t f ⊤ :=
            sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (h1 le_top) (hν.nonneg σ)
        _ = mean (fun τ ↦ semigroup (heatBath p) t ⊤ τ) f := h2 _
  exact tv_le_of_between (hK.isProbability_push hν₁) (hK.isProbability_push hν₂)
    (hbetween ν₁ hν₁) (hbetween ν₂ hν₂)

/-! ## The dynamics of a weight -/

/-- The conditional probability of the value `true` at `v`, given the other spins, if the
configurations have the weights `w`. -/
noncomputable def rule (w : (V → Bool) → ℝ) (σ : V → Bool) (v : V) : ℝ :=
  w (Function.update σ v true) / (w (Function.update σ v true) + w (Function.update σ v false))

omit [Fintype V] in
theorem rule_mem {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 < w σ) (σ : V → Bool) (v : V) :
    0 ≤ rule w σ v ∧ rule w σ v ≤ 1 := by
  have h1 := hw (Function.update σ v true)
  have h2 := hw (Function.update σ v false)
  refine ⟨div_nonneg h1.le (add_pos h1 h2).le, ?_⟩
  rw [rule, div_le_one (add_pos h1 h2)]
  linarith

/-- The heat bath dynamics with the conditional probabilities of `w` is reversible for `w`. -/
theorem reversible_heatBath {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 < w σ) :
    Reversible w (heatBath (rule w)) := by
  refine reversible_ofMoves (σ := id) (fun _ ↦ rfl) fun σ v _ ↦ ?_
  change Function.update (Function.update σ v (!σ v)) v (!Function.update σ v (!σ v) v) = σ ∧
    (w σ * if σ v then 1 - rule w σ v else rule w σ v) =
      w (Function.update σ v (!σ v)) * if Function.update σ v (!σ v) v then
        1 - rule w (Function.update σ v (!σ v)) v else rule w (Function.update σ v (!σ v)) v
  have h : Function.update σ v (σ v) = σ := Function.update_eq_self v σ
  have hr : rule w (Function.update σ v (!σ v)) v = rule w σ v := by
    simp only [rule, Function.update_idem]
  have h1 := hw (Function.update σ v true)
  have h2 := hw (Function.update σ v false)
  have h3 : w (Function.update σ v true) * (1 - rule w σ v) =
      w (Function.update σ v false) * rule w σ v := by
    have h4 := (add_pos h1 h2).ne'
    have h5 : 1 - rule w σ v = w (Function.update σ v false) /
        (w (Function.update σ v true) + w (Function.update σ v false)) := by
      rw [rule, eq_div_iff h4, sub_mul, div_mul_cancel₀ _ h4]
      ring
    rw [h5, rule]
    ring
  rw [hr, Function.update_self, Function.update_idem, Bool.not_not]
  refine ⟨h, ?_⟩
  cases hσ : σ v
  · rw [hσ] at h
    rw [h] at h3
    simpa using h3.symm
  · rw [hσ] at h
    rw [h] at h3
    simpa using h3

omit [Fintype V] in
/-- **The lattice condition makes the rules comparable.**  With `w = w'` it says that the rule of
`w` is monotone. -/
theorem rule_le {w w' : (V → Bool) → ℝ} (hw : ∀ σ, 0 < w σ) (hw' : ∀ σ, 0 < w' σ)
    (hlat : ∀ σ τ, w σ * w' τ ≤ w (σ ⊓ τ) * w' (σ ⊔ τ)) {σ τ : V → Bool} (h : σ ≤ τ) (v : V) :
    rule w σ v ≤ rule w' τ v := by
  have hinf : Function.update σ v true ⊓ Function.update τ v false = Function.update σ v false := by
    have e : (true ⊓ false) = false := rfl
    funext u
    rw [Pi.inf_apply]
    by_cases hu : u = v
    · rw [hu, Function.update_self, Function.update_self, Function.update_self, e]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu, Function.update_of_ne hu]
      exact inf_eq_left.2 (h u)
  have hsup : Function.update σ v true ⊔ Function.update τ v false = Function.update τ v true := by
    have e : (true ⊔ false) = true := rfl
    funext u
    rw [Pi.sup_apply]
    by_cases hu : u = v
    · rw [hu, Function.update_self, Function.update_self, Function.update_self, e]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu, Function.update_of_ne hu]
      exact sup_eq_right.2 (h u)
  have h1 := hlat (Function.update σ v true) (Function.update τ v false)
  rw [hinf, hsup] at h1
  rw [rule, rule, div_le_div_iff₀ (add_pos (hw _) (hw _)) (add_pos (hw' _) (hw' _))]
  linarith

end FiniteMarkov
