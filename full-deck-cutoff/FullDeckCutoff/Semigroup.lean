/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Markov chains in continuous time on a finite set

A matrix `Q` with nonnegative entries off the diagonal and with row sums zero (`IsGenerator`) is the
generator of a Markov chain in continuous time.  The chain started from `x` is in `y` at time `t`
with probability `semigroup Q t x y`, the entry of the exponential of `t • Q`.

* `IsGenerator.semigroup_nonneg`, `IsGenerator.sum_semigroup`: these are probabilities.
* `Reversible.semigroup_apply`: detailed balance is inherited by the semigroup.
* `hasDerivAt_variance`: along a reversible chain the variance of a function falls at twice the rate
  of its energy (Dirichlet form).

Everything is elementary: finite sums, and the exponential series entry by entry.
-/

@[expose] public section


set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteMarkov

variable {Ω : Type*}

/-! ## Generators, means, variances and energies -/

/-- Detailed balance: under `μ` a jump from `x` to `y` is as frequent as the jump back. -/
def Reversible (μ : Ω → ℝ) (Q : Matrix Ω Ω ℝ) : Prop :=
  ∀ x y, μ x * Q x y = μ y * Q y x

variable [Fintype Ω]

/-- The generator of a Markov chain: `Q x y` is the rate of the jumps from `x` to `y ≠ x`, and the
rows add up to zero. -/
structure IsGenerator (Q : Matrix Ω Ω ℝ) : Prop where
  nonneg : ∀ x y, x ≠ y → 0 ≤ Q x y
  sum_eq_zero : ∀ x, ∑ y, Q x y = 0

/-- `μ` is a probability on the finite set. -/
structure IsProbability (μ : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_eq_one : ∑ x, μ x = 1

/-- The mean of `f`. -/
def mean (μ f : Ω → ℝ) : ℝ :=
  ∑ x, μ x * f x

/-- The variance of `f`. -/
def variance (μ f : Ω → ℝ) : ℝ :=
  ∑ x, μ x * (f x - mean μ f) ^ 2

/-- The energy (Dirichlet form) of `f`. -/
noncomputable def energy (μ : Ω → ℝ) (Q : Matrix Ω Ω ℝ) (f : Ω → ℝ) : ℝ :=
  (∑ x, ∑ y, μ x * Q x y * (f x - f y) ^ 2) / 2

/-- The sum over all pairs of `μ x * Q x y * g x` vanishes. -/
theorem IsGenerator.sum_left {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) (μ g : Ω → ℝ) :
    ∑ x, ∑ y, μ x * Q x y * g x = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  calc ∑ y, μ x * Q x y * g x = ∑ y, μ x * g x * Q x y := sum_congr rfl fun y _ ↦ by ring
    _ = 0 := by rw [← mul_sum, hQ.sum_eq_zero x, mul_zero]

/-- The sum over all pairs of `μ x * Q x y * g y` vanishes, for a reversible chain. -/
theorem IsGenerator.sum_right {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) {μ : Ω → ℝ}
    (h : Reversible μ Q) (g : Ω → ℝ) : ∑ x, ∑ y, μ x * Q x y * g y = 0 := by
  rw [sum_comm, ← hQ.sum_left μ g]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [h x y]

/-- Summation by parts. -/
theorem sum_mul_generator {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) {μ : Ω → ℝ}
    (h : Reversible μ Q) (f : Ω → ℝ) : ∑ x, μ x * f x * ∑ y, Q x y * f y = -energy μ Q f := by
  have h1 : ∑ x, ∑ y, μ x * Q x y * f x ^ 2 = 0 := hQ.sum_left μ fun x ↦ f x ^ 2
  have h2 : ∑ x, ∑ y, μ x * Q x y * f y ^ 2 = 0 := hQ.sum_right h fun x ↦ f x ^ 2
  have h3 : ∑ x, ∑ y, μ x * Q x y * (f x - f y) ^ 2 =
      ∑ x, ∑ y, μ x * Q x y * f x ^ 2 + ∑ x, ∑ y, μ x * Q x y * f y ^ 2 -
        2 * ∑ x, μ x * f x * ∑ y, Q x y * f y := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  rw [energy, h3, h1, h2]
  ring

theorem variance_nonneg {μ : Ω → ℝ} (hμ : IsProbability μ) (f : Ω → ℝ) : 0 ≤ variance μ f :=
  sum_nonneg fun x _ ↦ mul_nonneg (hμ.nonneg x) (sq_nonneg _)

theorem energy_nonneg {μ : Ω → ℝ} (hμ : IsProbability μ) {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q)
    (f : Ω → ℝ) : 0 ≤ energy μ Q f := by
  refine div_nonneg (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_) zero_le_two
  by_cases hxy : x = y
  · subst hxy
    simp
  · exact mul_nonneg (mul_nonneg (hμ.nonneg x) (hQ.nonneg x y hxy)) (sq_nonneg _)

/-- The mean square distance of `f` from a constant. -/
theorem sum_sub_sq {μ : Ω → ℝ} (hμ : IsProbability μ) (f : Ω → ℝ) (c : ℝ) :
    ∑ x, μ x * (f x - c) ^ 2 = variance μ f + (mean μ f - c) ^ 2 := by
  have h1 : ∑ x, μ x * (f x - mean μ f) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ.sum_eq_one, one_mul]
    exact sub_self (mean μ f)
  have h2 : ∑ x, μ x * (f x - c) ^ 2 = variance μ f +
      2 * (mean μ f - c) * ∑ x, μ x * (f x - mean μ f) + (mean μ f - c) ^ 2 * ∑ x, μ x := by
    simp only [variance, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h2, h1, hμ.sum_eq_one]
  ring

/-- The mean is the constant from which `f` has the smallest mean square distance. -/
theorem variance_le_sum {μ : Ω → ℝ} (hμ : IsProbability μ) (f : Ω → ℝ) (c : ℝ) :
    variance μ f ≤ ∑ x, μ x * (f x - c) ^ 2 := by
  rw [sum_sub_sq hμ f c]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The square of the mean is at most the mean of the square. -/
theorem sq_mean_le {μ : Ω → ℝ} (hμ : IsProbability μ) (f : Ω → ℝ) :
    mean μ f ^ 2 ≤ ∑ x, μ x * f x ^ 2 := by
  have h := sum_sub_sq hμ f 0
  simp only [sub_zero] at h
  rw [h]
  exact le_add_of_nonneg_left (variance_nonneg hμ f)

/-- A function with values in `[a, b]` has variance at most `(b - a) ^ 2`. -/
theorem variance_le_sq {μ : Ω → ℝ} (hμ : IsProbability μ) {f : Ω → ℝ} {a b : ℝ}
    (hf : ∀ x, a ≤ f x ∧ f x ≤ b) : variance μ f ≤ (b - a) ^ 2 := by
  calc variance μ f ≤ ∑ x, μ x * (f x - a) ^ 2 := variance_le_sum hμ f a
    _ ≤ ∑ x, μ x * (b - a) ^ 2 := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.2 (hf x).1) (sub_le_sub_right (hf x).2 a) 2) (hμ.nonneg x)
    _ = (b - a) ^ 2 := by rw [← sum_mul, hμ.sum_eq_one, one_mul]

/-! ## The exponential of a matrix, entry by entry -/

variable [DecidableEq Ω]

/-- The entries of `exp A` are the sums of the exponential series. -/
theorem hasSum_exp_apply (A : Matrix Ω Ω ℝ) (x y : Ω) :
    HasSum (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * (A ^ n) x y) (NormedSpace.exp A x y) := by
  letI : NormedRing (Matrix Ω Ω ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix Ω Ω ℝ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix Ω Ω ℝ) := FiniteDimensional.complete ℝ _
  let entry : Matrix Ω Ω ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M x y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (LinearMap.toContinuousLinearMap entry).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)

/-- The exponential of a multiple of the identity. -/
theorem exp_smul_one (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix Ω Ω ℝ)) = Real.exp c • (1 : Matrix Ω Ω ℝ) := by
  ext x y
  refine (hasSum_exp_apply (c • (1 : Matrix Ω Ω ℝ)) x y).unique ?_
  have h : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹ • c ^ n) * (1 : Matrix Ω Ω ℝ) x y)
      (NormedSpace.exp c * (1 : Matrix Ω Ω ℝ) x y) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).mul_right ((1 : Matrix Ω Ω ℝ) x y)
  have e : (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * ((c • (1 : Matrix Ω Ω ℝ)) ^ n) x y) =
      fun n : ℕ ↦ ((n ! : ℝ)⁻¹ • c ^ n) * (1 : Matrix Ω Ω ℝ) x y := by
    funext n
    rw [smul_pow, one_pow, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [e, Real.exp_eq_exp_ℝ]
  exact h

/-- The exponential of a matrix with nonnegative entries has nonnegative entries. -/
theorem exp_apply_nonneg {A : Matrix Ω Ω ℝ} (hA : ∀ x y, 0 ≤ A x y) (x y : Ω) :
    0 ≤ NormedSpace.exp A x y :=
  HasSum.nonneg (fun n ↦ mul_nonneg (by positivity) (Matrix.pow_apply_nonneg hA n x y))
    (hasSum_exp_apply A x y)

/-! ## The semigroup of a generator -/

/-- `semigroup Q t x y` is the probability that the chain with generator `Q`, started from `x`, is
in `y` at time `t`. -/
noncomputable def semigroup (Q : Matrix Ω Ω ℝ) (t : ℝ) : Matrix Ω Ω ℝ :=
  NormedSpace.exp (t • Q)

theorem semigroup_zero (Q : Matrix Ω Ω ℝ) : semigroup Q 0 = 1 := by
  rw [semigroup, zero_smul, NormedSpace.exp_zero]

theorem semigroup_add (Q : Matrix Ω Ω ℝ) (s t : ℝ) :
    semigroup Q (s + t) = semigroup Q s * semigroup Q t := by
  rw [semigroup, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left s).smul_right t)

/-- The semigroup, written with the exponential of a matrix that has a multiple of the identity
added. -/
theorem semigroup_eq (Q : Matrix Ω Ω ℝ) (t r : ℝ) : semigroup Q t =
    Real.exp (-(t * r)) • NormedSpace.exp (t • Q + (t * r) • (1 : Matrix Ω Ω ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix Ω Ω ℝ, A = t • Q + (t * r) • (1 : Matrix Ω Ω ℝ) := ⟨_, rfl⟩
  have h1 : t • Q = A + (-(t * r)) • (1 : Matrix Ω Ω ℝ) := by
    rw [hA, neg_smul, add_neg_cancel_right]
  have h2 : Commute A ((-(t * r)) • (1 : Matrix Ω Ω ℝ)) := (Commute.one_right A).smul_right _
  rw [← hA, semigroup, h1, Matrix.exp_add_of_commute _ _ h2, exp_smul_one, mul_smul_comm, mul_one]

/-- The probabilities `semigroup Q t x y` are nonnegative. -/
theorem IsGenerator.semigroup_nonneg {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) {t : ℝ} (ht : 0 ≤ t)
    (x y : Ω) : 0 ≤ semigroup Q t x y := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ z, -Q z z ≤ r :=
    ⟨∑ z, |Q z z|, fun z ↦ (neg_le_abs (Q z z)).trans
      (single_le_sum (f := fun z ↦ |Q z z|) (fun _ _ ↦ abs_nonneg _) (mem_univ z))⟩
  have hA0 : ∀ u v, 0 ≤ (t • Q + (t * r) • (1 : Matrix Ω Ω ℝ)) u v := by
    intro u v
    have e : (t • Q + (t * r) • (1 : Matrix Ω Ω ℝ)) u v =
        t * (Q u v + r * (1 : Matrix Ω Ω ℝ) u v) := by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    refine mul_nonneg ht ?_
    by_cases h : u = v
    · subst h
      rw [Matrix.one_apply_eq]
      linarith [hr u]
    · rw [Matrix.one_apply_ne h, mul_zero, add_zero]
      exact hQ.nonneg u v h
  rw [semigroup_eq Q t r, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (exp_apply_nonneg hA0 x y)

/-- The probabilities `semigroup Q t x y` add up to one. -/
theorem IsGenerator.sum_semigroup {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) (t : ℝ) (x : Ω) :
    ∑ y, semigroup Q t x y = 1 := by
  have h1 : HasSum (fun n : ℕ ↦ ∑ y, (n ! : ℝ)⁻¹ * ((t • Q) ^ n) x y) (∑ y, semigroup Q t x y) :=
    hasSum_sum fun y _ ↦ hasSum_exp_apply (t • Q) x y
  have h2 : (fun n : ℕ ↦ ∑ y, (n ! : ℝ)⁻¹ * ((t • Q) ^ n) x y) =
      fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
    funext n
    rw [← mul_sum]
    cases n with
    | zero => simp [Matrix.one_apply]
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)]
      refine mul_eq_zero_of_right _ ?_
      have h3 : ∀ z, ∑ y, ((t • Q) ^ n) x z * (t • Q) z y = 0 := by
        intro z
        have h4 : ∀ y, (t • Q) z y = t * Q z y := fun y ↦ rfl
        simp only [h4]
        rw [← mul_sum, ← mul_sum, hQ.sum_eq_zero z, mul_zero, mul_zero]
      simp only [pow_succ, Matrix.mul_apply]
      rw [sum_comm]
      exact Finset.sum_eq_zero fun z _ ↦ h3 z
  rw [h2] at h1
  exact h1.unique (hasSum_ite_eq 0 1)

theorem Reversible.pow {μ : Ω → ℝ} {A : Matrix Ω Ω ℝ} (h : Reversible μ A) (n : ℕ) :
    Reversible μ (A ^ n) := by
  induction n with
  | zero =>
    intro x y
    by_cases hxy : x = y
    · rw [hxy]
    · rw [pow_zero, Matrix.one_apply_ne hxy, Matrix.one_apply_ne (Ne.symm hxy), mul_zero, mul_zero]
  | succ n ih =>
    intro x y
    have h1 : (A ^ (n + 1)) x y = ∑ z, (A ^ n) x z * A z y := by
      rw [pow_succ, Matrix.mul_apply]
    have h2 : (A ^ (n + 1)) y x = ∑ z, A y z * (A ^ n) z x := by
      rw [pow_succ', Matrix.mul_apply]
    rw [h1, h2, mul_sum, mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    calc μ x * ((A ^ n) x z * A z y) = μ x * (A ^ n) x z * A z y := by ring
      _ = (A ^ n) z x * (μ z * A z y) := by rw [ih x z]; ring
      _ = μ y * (A y z * (A ^ n) z x) := by rw [h z y]; ring

/-- Detailed balance is inherited by the semigroup. -/
theorem Reversible.semigroup_apply {μ : Ω → ℝ} {Q : Matrix Ω Ω ℝ} (h : Reversible μ Q) (t : ℝ)
    (x y : Ω) : μ x * semigroup Q t x y = μ y * semigroup Q t y x := by
  have h' : Reversible μ (t • Q) := by
    intro x y
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination t * h x y
  refine ((hasSum_exp_apply (t • Q) x y).mul_left (μ x)).unique ?_
  have e : (fun n : ℕ ↦ μ x * ((n ! : ℝ)⁻¹ * ((t • Q) ^ n) x y)) =
      fun n : ℕ ↦ μ y * ((n ! : ℝ)⁻¹ * ((t • Q) ^ n) y x) := by
    funext n
    linear_combination (n ! : ℝ)⁻¹ * h'.pow n x y
  rw [e]
  exact (hasSum_exp_apply (t • Q) y x).mul_left (μ y)

/-- The mean of `f` at time `t`, as a function of the start. -/
noncomputable def evolve (Q : Matrix Ω Ω ℝ) (t : ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ y, semigroup Q t x y * f y

theorem evolve_zero (Q : Matrix Ω Ω ℝ) (f : Ω → ℝ) : evolve Q 0 f = f := by
  funext x
  simp [evolve, semigroup_zero, Matrix.one_apply]

/-- Bounds for `f` hold at later times too. -/
theorem IsGenerator.evolve_mem {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) {t : ℝ} (ht : 0 ≤ t)
    {f : Ω → ℝ} {a b : ℝ} (hf : ∀ x, a ≤ f x ∧ f x ≤ b) (x : Ω) :
    a ≤ evolve Q t f x ∧ evolve Q t f x ≤ b := by
  have h : ∀ c : ℝ, ∑ y, semigroup Q t x y * c = c := fun c ↦ by
    rw [← sum_mul, hQ.sum_semigroup t x, one_mul]
  constructor
  · calc a = ∑ y, semigroup Q t x y * a := (h a).symm
      _ ≤ evolve Q t f x := sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hf y).1 (hQ.semigroup_nonneg ht x y)
  · calc evolve Q t f x ≤ ∑ y, semigroup Q t x y * b := sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hf y).2 (hQ.semigroup_nonneg ht x y)
      _ = b := h b

/-- The mean under a reversible measure does not change. -/
theorem mean_evolve {μ : Ω → ℝ} {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) (h : Reversible μ Q)
    (t : ℝ) (f : Ω → ℝ) : mean μ (evolve Q t f) = mean μ f := by
  simp only [mean, evolve, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  calc ∑ x, μ x * (semigroup Q t x y * f y) = ∑ x, μ y * f y * semigroup Q t y x :=
        sum_congr rfl fun x _ ↦ by linear_combination f y * h.semigroup_apply t x y
    _ = μ y * f y := by rw [← mul_sum, hQ.sum_semigroup t y, mul_one]

/-! ## The energy is the speed at which the variance falls -/

theorem hasDerivAt_semigroup (Q : Matrix Ω Ω ℝ) (t : ℝ) (x y : Ω) :
    HasDerivAt (fun s ↦ semigroup Q s x y) ((Q * semigroup Q t) x y) t := by
  letI : NormedRing (Matrix Ω Ω ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix Ω Ω ℝ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix Ω Ω ℝ) := FiniteDimensional.complete ℝ _
  let entry : Matrix Ω Ω ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M x y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (LinearMap.toContinuousLinearMap entry).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t)

theorem hasDerivAt_evolve (Q : Matrix Ω Ω ℝ) (f : Ω → ℝ) (t : ℝ) (x : Ω) :
    HasDerivAt (fun s ↦ evolve Q s f x) (∑ y, Q x y * evolve Q t f y) t := by
  have h : HasDerivAt (fun s ↦ ∑ y, semigroup Q s x y * f y)
      (∑ y, (Q * semigroup Q t) x y * f y) t :=
    HasDerivAt.fun_sum fun y _ ↦ (hasDerivAt_semigroup Q t x y).mul_const (f y)
  have e : ∑ y, (Q * semigroup Q t) x y * f y = ∑ y, Q x y * evolve Q t f y := by
    simp only [Matrix.mul_apply, evolve, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ ↦ sum_congr rfl fun y _ ↦ by ring
  rw [← e]
  exact h

/-- **Along a reversible chain the variance falls at twice the rate of the energy.** -/
theorem hasDerivAt_variance {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) {μ : Ω → ℝ}
    (h : Reversible μ Q) (f : Ω → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ variance μ (evolve Q s f)) (-(2 * energy μ Q (evolve Q t f))) t := by
  have e : (fun s ↦ variance μ (evolve Q s f)) =
      fun s ↦ ∑ x, μ x * ((evolve Q s f x - mean μ f) * (evolve Q s f x - mean μ f)) := by
    funext s
    rw [variance, mean_evolve hQ h]
    exact sum_congr rfl fun x _ ↦ by ring
  have h1 : HasDerivAt
      (fun s ↦ ∑ x, μ x * ((evolve Q s f x - mean μ f) * (evolve Q s f x - mean μ f)))
      (∑ x, μ x * ((∑ y, Q x y * evolve Q t f y) * (evolve Q t f x - mean μ f) +
        (evolve Q t f x - mean μ f) * ∑ y, Q x y * evolve Q t f y)) t := by
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    have h2 := (hasDerivAt_evolve Q f t x).sub_const (mean μ f)
    exact (h2.mul h2).const_mul (μ x)
  have h3 : ∑ x, μ x * ((∑ y, Q x y * evolve Q t f y) * (evolve Q t f x - mean μ f) +
        (evolve Q t f x - mean μ f) * ∑ y, Q x y * evolve Q t f y) =
      2 * ∑ x, μ x * evolve Q t f x * ∑ y, Q x y * evolve Q t f y -
        2 * mean μ f * ∑ x, ∑ y, μ x * Q x y * evolve Q t f y := by
    have h4 : ∀ x, ∑ y, μ x * Q x y * evolve Q t f y = μ x * ∑ y, Q x y * evolve Q t f y := by
      intro x
      rw [mul_sum]
      exact sum_congr rfl fun y _ ↦ by ring
    simp only [h4]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h3, sum_mul_generator hQ h, hQ.sum_right h, mul_zero, sub_zero, mul_neg] at h1
  rw [e]
  exact h1

end FiniteMarkov
