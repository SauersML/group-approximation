/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Abstract measure inequalities in Kassabov's relative-property-`(T)` argument

After M. Kassabov, *Universal lattices and unbounded rank expanders*.
-/

@[expose] public section

namespace GroupApproximation

universe u v

namespace KassabovMeasureInequalities

open Set
open scoped BigOperators

/-- A finite, real-valued, finitely additive measure defined on every subset.
The adjective `finite` refers to its real-valued mass: no set can have infinite
mass.  Normalization is deliberately absent. -/
structure RealFiniteAdditiveMeasure (Omega : Type u) where
  mass : Set Omega → ℝ
  empty : mass ∅ = 0
  nonnegative : ∀ A, 0 ≤ mass A
  union_of_disjoint : ∀ A B, Disjoint A B →
    mass (A ∪ B) = mass A + mass B

namespace RealFiniteAdditiveMeasure

variable {Omega : Type u} (mu : RealFiniteAdditiveMeasure Omega)

instance : CoeFun (RealFiniteAdditiveMeasure Omega)
    (fun _ ↦ Set Omega → ℝ) :=
  ⟨RealFiniteAdditiveMeasure.mass⟩

@[simp] theorem empty_apply : mu (∅ : Set Omega) = 0 := mu.empty

end RealFiniteAdditiveMeasure

/-! ## The numerical square-root estimates -/

/-- A one-sided quadratic mass estimate becomes a one-sided square-root
estimate. -/
theorem sqrt_le_sqrt_add_of_le_add_two_mul_sqrt
    {a b epsilon : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hepsilon : 0 ≤ epsilon)
    (h : a ≤ b + 2 * epsilon * Real.sqrt b + epsilon ^ 2) :
    Real.sqrt a ≤ Real.sqrt b + epsilon := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hrhs : 0 ≤ Real.sqrt b + epsilon :=
    add_nonneg (Real.sqrt_nonneg b) hepsilon
  apply (sq_le_sq₀ (Real.sqrt_nonneg a) hrhs).mp
  rw [hsa]
  nlinarith

/-- The numerical core of the disjoint-union argument.  Summing the
individual transport inequalities and applying Cauchy--Schwarz to the square
roots produces `sqrt(card s) * epsilon`, not `card s * epsilon`. -/
theorem sqrt_sum_le_sqrt_bound_add_sqrt_card_mul
    {I : Type v} (s : Finset I) (a b : I → ℝ) (B epsilon : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hB : ∑ i ∈ s, b i ≤ B) (hB0 : 0 ≤ B) (hepsilon : 0 ≤ epsilon)
    (htransport : ∀ i ∈ s,
      a i ≤ b i + 2 * epsilon * Real.sqrt (b i) + epsilon ^ 2) :
    Real.sqrt (∑ i ∈ s, a i) ≤
      Real.sqrt B + Real.sqrt (s.card : ℝ) * epsilon := by
  classical
  let r : ℝ := ∑ i ∈ s, Real.sqrt (b i)
  have hr0 : 0 ≤ r :=
    Finset.sum_nonneg fun i hi ↦ Real.sqrt_nonneg (b i)
  have hcauchy : r ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, b i := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (b i))
    have hsquares :
        ∑ i ∈ s, Real.sqrt (b i) ^ 2 = ∑ i ∈ s, b i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Real.sq_sqrt (hb i hi)
    simpa [r, hsquares] using hcs
  have hcard0 : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have hcauchyB : r ^ 2 ≤ (s.card : ℝ) * B :=
    hcauchy.trans (mul_le_mul_of_nonneg_left hB hcard0)
  have hproductSq :
      (Real.sqrt (s.card : ℝ) * Real.sqrt B) ^ 2 =
        (s.card : ℝ) * B := by
    rw [mul_pow, Real.sq_sqrt hcard0, Real.sq_sqrt hB0]
  have hrBound : r ≤ Real.sqrt (s.card : ℝ) * Real.sqrt B := by
    have hprod0 : 0 ≤ Real.sqrt (s.card : ℝ) * Real.sqrt B :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ hr0 hprod0).mp
    rwa [hproductSq]
  have hsumTransport :
      ∑ i ∈ s, a i ≤
        ∑ i ∈ s, (b i + 2 * epsilon * Real.sqrt (b i) + epsilon ^ 2) :=
    Finset.sum_le_sum htransport
  have hsumUpper :
      ∑ i ∈ s, a i ≤
        (Real.sqrt B + Real.sqrt (s.card : ℝ) * epsilon) ^ 2 := by
    have hcross : 2 * epsilon * r ≤
        2 * epsilon * (Real.sqrt (s.card : ℝ) * Real.sqrt B) :=
      mul_le_mul_of_nonneg_left hrBound (mul_nonneg (by norm_num) hepsilon)
    calc
      ∑ i ∈ s, a i ≤
          ∑ i ∈ s,
            (b i + 2 * epsilon * Real.sqrt (b i) + epsilon ^ 2) :=
        hsumTransport
      _ = (∑ i ∈ s, b i) + 2 * epsilon * r +
          (s.card : ℝ) * epsilon ^ 2 := by
        simp [r, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ B + 2 * epsilon *
          (Real.sqrt (s.card : ℝ) * Real.sqrt B) +
            (s.card : ℝ) * epsilon ^ 2 := by
        linarith
      _ = (Real.sqrt B + Real.sqrt (s.card : ℝ) * epsilon) ^ 2 := by
        nlinarith [Real.sq_sqrt hB0, Real.sq_sqrt hcard0]
  have hsumA0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  have hrhs0 : 0 ≤ Real.sqrt B + Real.sqrt (s.card : ℝ) * epsilon :=
    add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) hepsilon)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hrhs0).mp
  rwa [Real.sq_sqrt hsumA0]

/-! ## Quasi-invariance and disjoint-union transport -/

variable {Omega : Type u}

end KassabovMeasureInequalities

end GroupApproximation
