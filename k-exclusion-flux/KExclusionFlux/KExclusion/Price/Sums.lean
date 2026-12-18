/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Integration

/-!
# Moments of sums of independent variables

`integral_sum_pow_le`: for independent variables `X i` with mean 0 and for every even exponent
`q = 2 * r + 2`,

`E (∑ X i) ^ q ≤ sumConst r * ((∑ E (X i) ^ 2) ^ (q / 2) + ∑ E (X i) ^ q)`.

This is an inequality of H. P. Rosenthal, *On the subspaces of L^p (p > 2) spanned by sequences of
independent random variables*, Israel J. Math. 8 (1970), 273-303, there for all real `q > 2`.  For
even exponents it has a short proof.  Add the variables one after the other.  By the binomial
theorem

`(S + x) ^ q ≤ S ^ q + q * S ^ (q - 1) * x + 2 ^ q * (S ^ (q - 2) * x ^ 2 + x ^ q)`

for all numbers (`add_pow_le_of_even`), and the second term on the right has mean 0.  So as long as
`E S ^ q ≤ B ^ (q / 2)`, a new variable adds at most
`2 ^ q * (2 * B ^ (q / 2 - 1) * E x ^ 2 + E x ^ q)`.  With the right `B` this never gets above
`B ^ (q / 2)` (`integral_sum_pow_le_of_le`).

`integral_sum_pow_le_of_nonneg` is the version for variables that are not negative, without a
condition on the mean.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open Finset (range)
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

/-! ### Two inequalities for numbers -/

theorem abs_pow_mul_abs_pow_le (a b : ℝ) {k m : ℕ} (hm : Even m) (hk : k ≤ m) :
    |a| ^ k * |b| ^ (m - k) ≤ a ^ m + b ^ m := by
  have e : k + (m - k) = m := by omega
  rcases le_total |a| |b| with h | h
  · have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) h k)
      (pow_nonneg (abs_nonneg b) (m - k))
    rw [← pow_add, e, hm.pow_abs] at h₁
    exact h₁.trans (le_add_of_nonneg_left (hm.pow_nonneg a))
  · have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg b) h (m - k))
      (pow_nonneg (abs_nonneg a) k)
    rw [← pow_add, e, hm.pow_abs] at h₁
    exact h₁.trans (le_add_of_nonneg_right (hm.pow_nonneg b))

/-- The binomial theorem, with one bound for all terms from the third on. -/
theorem add_pow_le_of_even (S x : ℝ) {m : ℕ} (hm : Even m) :
    (S + x) ^ (m + 2) ≤ S ^ (m + 2) + (m + 2) * (S ^ (m + 1) * x) +
      2 ^ (m + 2) * (S ^ m * x ^ 2 + x ^ (m + 2)) := by
  have hD : 0 ≤ S ^ m * x ^ 2 + x ^ (m + 2) :=
    add_nonneg (mul_nonneg (hm.pow_nonneg S) (sq_nonneg x)) ((hm.add even_two).pow_nonneg x)
  have t₁ : S ^ (m + 2) * x ^ (m + 2 - (m + 2)) * ((m + 2).choose (m + 2) : ℕ) = S ^ (m + 2) := by
    rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
  have t₂ : S ^ (m + 1) * x ^ (m + 2 - (m + 1)) * ((m + 2).choose (m + 1) : ℕ) =
      (m + 2) * (S ^ (m + 1) * x) := by
    have e : m + 2 - (m + 1) = 1 := by omega
    rw [e, pow_one, Nat.choose_succ_self_right]
    push_cast
    ring
  have t₃ : ∑ k ∈ range (m + 1), S ^ k * x ^ (m + 2 - k) * ((m + 2).choose k : ℕ) ≤
      2 ^ (m + 2) * (S ^ m * x ^ 2 + x ^ (m + 2)) := by
    have h₁ : ∀ k ∈ range (m + 1), S ^ k * x ^ (m + 2 - k) * ((m + 2).choose k : ℕ) ≤
        ((m + 2).choose k : ℕ) * (S ^ m * x ^ 2 + x ^ (m + 2)) := by
      intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have e : m + 2 - k = m - k + 2 := by omega
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc S ^ k * x ^ (m + 2 - k) ≤ |S ^ k * x ^ (m + 2 - k)| := le_abs_self _
        _ = |S| ^ k * |x| ^ (m - k) * x ^ 2 := by
            rw [abs_mul, abs_pow, abs_pow, e, pow_add, sq_abs, mul_assoc]
        _ ≤ (S ^ m + x ^ m) * x ^ 2 :=
            mul_le_mul_of_nonneg_right (abs_pow_mul_abs_pow_le S x hm hk') (sq_nonneg x)
        _ = S ^ m * x ^ 2 + x ^ (m + 2) := by ring
    refine (Finset.sum_le_sum h₁).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hD
    have h₂ : ∑ k ∈ range (m + 1), (m + 2).choose k ≤ 2 ^ (m + 2) := by
      rw [← Nat.sum_range_choose]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    exact_mod_cast h₂
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ, t₁, t₂]
  linarith

theorem pow_mul_le_add {y B : ℝ} (hy : 0 ≤ y) (hB : 0 ≤ B) (r : ℕ) :
    y ^ r * B ≤ y ^ (r + 1) + B ^ (r + 1) := by
  rcases le_total y B with h | h
  · have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h r) hB
    rw [← pow_succ] at h₁
    exact h₁.trans (le_add_of_nonneg_left (pow_nonneg hy _))
  · have h₁ := mul_le_mul_of_nonneg_left h (pow_nonneg hy r)
    rw [← pow_succ] at h₁
    exact h₁.trans (le_add_of_nonneg_right (pow_nonneg hB _))

/-! ### One more variable -/

section Integrals

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_pow_of_le {f : Ω → ℝ} (hf : Measurable f) {k n : ℕ} (hn : Even n)
    (h : Integrable (fun ω ↦ f ω ^ n) μ) (hk : k ≤ n) : Integrable (fun ω ↦ f ω ^ k) μ := by
  refine (h.add (integrable_const (1 : ℝ))).mono' (hf.pow_const k).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have h₁ := abs_pow_mul_abs_pow_le (f ω) 1 hn hk
  rw [abs_one, one_pow, one_pow, mul_one] at h₁
  rw [Real.norm_eq_abs, abs_pow]
  exact h₁

/-- One more independent variable of mean 0. -/
theorem integral_add_pow_le {S X : Ω → ℝ} (hS : Measurable S) (hX : Measurable X)
    (h : IndepFun S X μ) (h₀ : ∫ ω, X ω ∂μ = 0) {r : ℕ}
    (hSi : Integrable (fun ω ↦ S ω ^ (2 * r + 2)) μ)
    (hXi : Integrable (fun ω ↦ X ω ^ (2 * r + 2)) μ) {B : ℝ} (hB : 0 < B)
    (hSB : ∫ ω, S ω ^ (2 * r + 2) ∂μ ≤ B ^ (r + 1)) :
    Integrable (fun ω ↦ (S ω + X ω) ^ (2 * r + 2)) μ ∧
      ∫ ω, (S ω + X ω) ^ (2 * r + 2) ∂μ ≤ ∫ ω, S ω ^ (2 * r + 2) ∂μ +
        2 ^ (2 * r + 2) * (2 * B ^ r * ∫ ω, X ω ^ 2 ∂μ + ∫ ω, X ω ^ (2 * r + 2) ∂μ) := by
  have he : Even (2 * r + 2) := (even_two_mul r).add even_two
  have hS₁ := integrable_pow_of_le (k := 2 * r + 1) hS he hSi (by omega)
  have hS₂ := integrable_pow_of_le (k := 2 * r) hS he hSi (by omega)
  have hX₂ := integrable_pow_of_le (k := 2) hX he hXi (by omega)
  have hX₁ : Integrable X μ := by
    have := integrable_pow_of_le (k := 1) hX he hXi (by omega)
    simpa only [pow_one] using this
  -- the two mixed terms
  have i₁ : IndepFun (fun ω ↦ S ω ^ (2 * r + 1)) X μ :=
    h.comp (φ := fun y : ℝ ↦ y ^ (2 * r + 1)) (ψ := fun y : ℝ ↦ y)
      (measurable_id.pow_const _) measurable_id
  have i₂ : IndepFun (fun ω ↦ S ω ^ (2 * r)) (fun ω ↦ X ω ^ 2) μ :=
    h.comp (φ := fun y : ℝ ↦ y ^ (2 * r)) (ψ := fun y : ℝ ↦ y ^ 2)
      (measurable_id.pow_const _) (measurable_id.pow_const _)
  have m₁ : ∫ ω, S ω ^ (2 * r + 1) * X ω ∂μ = 0 := by
    rw [i₁.integral_fun_mul_eq_mul_integral (hS.pow_const _).aestronglyMeasurable
      hX.aestronglyMeasurable, h₀, mul_zero]
  have m₂ : ∫ ω, S ω ^ (2 * r) * X ω ^ 2 ∂μ =
      (∫ ω, S ω ^ (2 * r) ∂μ) * ∫ ω, X ω ^ 2 ∂μ :=
    i₂.integral_fun_mul_eq_mul_integral (hS.pow_const _).aestronglyMeasurable
      (hX.pow_const _).aestronglyMeasurable
  have n₁ : Integrable (fun ω ↦ S ω ^ (2 * r + 1) * X ω) μ := i₁.integrable_mul hS₁ hX₁
  have n₂ : Integrable (fun ω ↦ S ω ^ (2 * r) * X ω ^ 2) μ := i₂.integrable_mul hS₂ hX₂
  -- a lower moment of `S`
  have hS₃ : ∫ ω, S ω ^ (2 * r) ∂μ ≤ 2 * B ^ r := by
    have h₁ : ∫ ω, S ω ^ (2 * r) * B ∂μ ≤ ∫ ω, (S ω ^ (2 * r + 2) + B ^ (r + 1)) ∂μ := by
      refine integral_mono (hS₂.mul_const B) (hSi.add (integrable_const _)) fun ω ↦ ?_
      have h₂ := pow_mul_le_add (sq_nonneg (S ω)) hB.le r
      rwa [← pow_mul, ← pow_mul, show 2 * (r + 1) = 2 * r + 2 by ring] at h₂
    rw [integral_mul_const, integral_add hSi (integrable_const _), integral_const, probReal_univ,
      one_smul] at h₁
    refine le_of_mul_le_mul_right (h₁.trans ((add_le_add hSB le_rfl).trans (le_of_eq ?_))) hB
    ring
  -- the bound of the binomial theorem
  obtain ⟨g, hg⟩ : ∃ g : Ω → ℝ, g = fun ω ↦ S ω ^ (2 * r + 2) +
      (((2 * r : ℕ) : ℝ) + 2) * (S ω ^ (2 * r + 1) * X ω) +
        (2 : ℝ) ^ (2 * r + 2) * (S ω ^ (2 * r) * X ω ^ 2 + X ω ^ (2 * r + 2)) := ⟨_, rfl⟩
  have p₁ : Integrable (fun ω ↦ (((2 * r : ℕ) : ℝ) + 2) * (S ω ^ (2 * r + 1) * X ω)) μ :=
    n₁.const_mul _
  have p₂ : Integrable (fun ω ↦ S ω ^ (2 * r + 2) +
      (((2 * r : ℕ) : ℝ) + 2) * (S ω ^ (2 * r + 1) * X ω)) μ := hSi.add p₁
  have p₃ : Integrable (fun ω ↦ (2 : ℝ) ^ (2 * r + 2) *
      (S ω ^ (2 * r) * X ω ^ 2 + X ω ^ (2 * r + 2))) μ := (n₂.add hXi).const_mul _
  have hgi : Integrable g μ := by
    rw [hg]
    exact p₂.add p₃
  have hle : ∀ ω, (S ω + X ω) ^ (2 * r + 2) ≤ g ω := fun ω ↦ by
    rw [hg]
    exact add_pow_le_of_even (S ω) (X ω) (even_two_mul r)
  have hi : Integrable (fun ω ↦ (S ω + X ω) ^ (2 * r + 2)) μ := by
    refine hgi.mono' ((hS.add hX).pow_const _).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (he.pow_nonneg _)]
    exact hle ω
  refine ⟨hi, (integral_mono hi hgi hle).trans ?_⟩
  have e : ∫ ω, g ω ∂μ = ∫ ω, S ω ^ (2 * r + 2) ∂μ + (((2 * r : ℕ) : ℝ) + 2) * 0 +
      2 ^ (2 * r + 2) * ((∫ ω, S ω ^ (2 * r) ∂μ) * ∫ ω, X ω ^ 2 ∂μ +
        ∫ ω, X ω ^ (2 * r + 2) ∂μ) := by
    have e₁ : ∫ ω, g ω ∂μ = ∫ ω, (S ω ^ (2 * r + 2) +
        (((2 * r : ℕ) : ℝ) + 2) * (S ω ^ (2 * r + 1) * X ω) +
          (2 : ℝ) ^ (2 * r + 2) * (S ω ^ (2 * r) * X ω ^ 2 + X ω ^ (2 * r + 2))) ∂μ := by
      rw [hg]
    rw [e₁, integral_add p₂ p₃, integral_add hSi p₁, integral_const_mul, integral_const_mul,
      integral_add n₂ hXi, m₁, m₂]
  rw [e, mul_zero, add_zero]
  have h₂ : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  have h₃ : (0 : ℝ) ≤ 2 ^ (2 * r + 2) := pow_nonneg zero_le_two _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hS₃ h₂) le_rfl) h₃)

/-! ### All variables -/

variable {ι : Type*} {X : ι → Ω → ℝ}

/-- The bound for the sum, if `B` is large enough for all variables together. -/
theorem integral_sum_pow_le_of_le (hX : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (h₀ : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℕ} (hi : ∀ i, Integrable (fun ω ↦ X i ω ^ (2 * r + 2)) μ)
    {B : ℝ} (hB : 0 < B) (s : Finset ι) :
    4 * 2 ^ (2 * r + 2) * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ B →
    2 * 2 ^ (2 * r + 2) * ∑ i ∈ s, ∫ ω, X i ω ^ (2 * r + 2) ∂μ ≤ B ^ (r + 1) →
    Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ (2 * r + 2)) μ ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ (2 * r + 2) ∂μ ≤ B ^ (r + 1) := by
  classical
  have he : Even (2 * r + 2) := (even_two_mul r).add even_two
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (2 * r + 2) := ⟨_, rfl⟩
  have hK₀ : 0 < K := by
    rw [hK]
    exact pow_pos two_pos _
  obtain ⟨V, hV⟩ : ∃ V : ι → ℝ, V = fun i ↦ ∫ ω, X i ω ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ι → ℝ, T = fun i ↦ ∫ ω, X i ω ^ (2 * r + 2) ∂μ := ⟨_, rfl⟩
  have hV₀ : ∀ i, 0 ≤ V i := fun i ↦ by
    rw [hV]
    exact integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  have hT₀ : ∀ i, 0 ≤ T i := fun i ↦ by
    rw [hT]
    exact integral_nonneg fun ω ↦ he.pow_nonneg (X i ω)
  have hBr : 0 ≤ B ^ r := pow_nonneg hB.le r
  -- what comes out is small enough to go on
  have small : ∀ t : Finset ι, 4 * K * ∑ i ∈ t, V i ≤ B → 2 * K * ∑ i ∈ t, T i ≤ B ^ (r + 1) →
      K * (2 * B ^ r * ∑ i ∈ t, V i + ∑ i ∈ t, T i) ≤ B ^ (r + 1) := by
    intro t h₁ h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ hBr
    rw [← pow_succ] at h₃
    have h₄ : K * (2 * B ^ r * ∑ i ∈ t, V i + ∑ i ∈ t, T i) =
        (B ^ r * (4 * K * ∑ i ∈ t, V i) + 2 * K * ∑ i ∈ t, T i) / 2 := by ring
    rw [h₄]
    linarith
  have main : 4 * K * ∑ i ∈ s, V i ≤ B → 2 * K * ∑ i ∈ s, T i ≤ B ^ (r + 1) →
      Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ (2 * r + 2)) μ ∧
        ∫ ω, (∑ i ∈ s, X i ω) ^ (2 * r + 2) ∂μ ≤
          K * (2 * B ^ r * ∑ i ∈ s, V i + ∑ i ∈ s, T i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      have e : (fun ω ↦ (∑ i ∈ (∅ : Finset ι), X i ω) ^ (2 * r + 2)) = fun _ ↦ 0 :=
        funext fun ω ↦ by rw [Finset.sum_empty, zero_pow (by omega)]
      rw [e, integral_zero, Finset.sum_empty, Finset.sum_empty, mul_zero, add_zero, mul_zero]
      exact ⟨integrable_const 0, le_rfl⟩
    | insert i s his ih =>
      intro h₁ h₂
      rw [Finset.sum_insert his] at h₁ h₂
      have h₃ : 4 * K * ∑ i ∈ s, V i ≤ B :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hV₀ i)) (by linarith)).trans h₁
      have h₄ : 2 * K * ∑ i ∈ s, T i ≤ B ^ (r + 1) :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hT₀ i)) (by linarith)).trans h₂
      obtain ⟨h₅, h₆⟩ := ih h₃ h₄
      have h₇ : IndepFun (fun ω ↦ ∑ j ∈ s, X j ω) (X i) μ := by
        have h₈ := hX.indepFun_finsetSum_of_notMem hm his
        have e : ∑ j ∈ s, X j = fun ω ↦ ∑ j ∈ s, X j ω := funext fun ω ↦ Finset.sum_apply ω s X
        rwa [e] at h₈
      have h₈ := integral_add_pow_le (Finset.measurable_fun_sum s fun j _ ↦ hm j) (hm i) h₇ (h₀ i)
        h₅ (hi i) hB (h₆.trans (small s h₃ h₄))
      have e : (fun ω ↦ (∑ j ∈ insert i s, X j ω) ^ (2 * r + 2)) =
          fun ω ↦ (∑ j ∈ s, X j ω + X i ω) ^ (2 * r + 2) :=
        funext fun ω ↦ by rw [Finset.sum_insert his, add_comm]
      have hVi : ∫ ω, X i ω ^ 2 ∂μ = V i := by rw [hV]
      have hTi : ∫ ω, X i ω ^ (2 * r + 2) ∂μ = T i := by rw [hT]
      rw [e, Finset.sum_insert his, Finset.sum_insert his]
      refine ⟨h₈.1, h₈.2.trans ?_⟩
      rw [hVi, hTi, ← hK]
      refine (add_le_add h₆ le_rfl).trans (le_of_eq ?_)
      ring
  intro h₁ h₂
  rw [← hK] at h₁ h₂
  have h₃ : 4 * K * ∑ i ∈ s, V i ≤ B := by
    rw [hV]
    exact h₁
  have h₄ : 2 * K * ∑ i ∈ s, T i ≤ B ^ (r + 1) := by
    rw [hT]
    exact h₂
  exact ⟨(main h₃ h₄).1, (main h₃ h₄).2.trans (small s h₃ h₄)⟩

/-- The constant in the inequality for the exponent `2 * r + 2`. -/
noncomputable def sumConst (r : ℕ) : ℝ :=
  2 ^ r * ((4 * 2 ^ (2 * r + 2)) ^ (r + 1) + 2 * 2 ^ (2 * r + 2))

theorem sumConst_nonneg (r : ℕ) : 0 ≤ sumConst r := by
  unfold sumConst
  positivity

/-- **Rosenthal's inequality for even exponents.** -/
theorem integral_sum_pow_le (hX : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (h₀ : ∀ i, ∫ ω, X i ω ∂μ = 0) {r : ℕ} (hi : ∀ i, Integrable (fun ω ↦ X i ω ^ (2 * r + 2)) μ)
    (s : Finset ι) :
    Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ (2 * r + 2)) μ ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ (2 * r + 2) ∂μ ≤
        sumConst r * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) ^ (r + 1) +
          ∑ i ∈ s, ∫ ω, X i ω ^ (2 * r + 2) ∂μ) := by
  have he : Even (2 * r + 2) := (even_two_mul r).add even_two
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (2 * r + 2) := ⟨_, rfl⟩
  have hK₀ : 0 < K := by
    rw [hK]
    exact pow_pos two_pos _
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ i ∈ s, ∫ ω, X i ω ^ (2 * r + 2) ∂μ := ⟨_, rfl⟩
  have hV₀ : 0 ≤ V := by
    rw [hV]
    exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  have hT₀ : 0 ≤ T := by
    rw [hT]
    exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ he.pow_nonneg (X i ω)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (2 * K * T) ^ (((r + 1 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hKT : 0 ≤ 2 * K * T := mul_nonneg (mul_nonneg zero_le_two hK₀.le) hT₀
  have hU₀ : 0 ≤ U := by
    rw [hU]
    exact Real.rpow_nonneg hKT _
  have hU₁ : U ^ (r + 1) = 2 * K * T := by
    rw [hU]
    exact Real.rpow_inv_natCast_pow hKT (Nat.succ_ne_zero r)
  have hKV : 0 ≤ 4 * K * V := mul_nonneg (mul_nonneg zero_le_four hK₀.le) hV₀
  -- every `B` above `4 * K * V + U` is large enough
  have h₁ : ∀ δ : ℝ, 0 < δ → Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ (2 * r + 2)) μ ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ (2 * r + 2) ∂μ ≤ (4 * K * V + U + δ) ^ (r + 1) := by
    intro δ hδ
    have hB : 0 < 4 * K * V + U + δ := by linarith
    refine integral_sum_pow_le_of_le hX hm h₀ hi hB s ?_ ?_
    · rw [← hK, ← hV]
      linarith
    · rw [← hK, ← hT, ← hU₁]
      exact pow_le_pow_left₀ hU₀ (by linarith) _
  refine ⟨(h₁ 1 one_pos).1, ?_⟩
  have hc : Continuous fun δ : ℝ ↦ (4 * K * V + U + δ) ^ (r + 1) := by fun_prop
  have h₂ : Tendsto (fun δ : ℝ ↦ (4 * K * V + U + δ) ^ (r + 1)) (𝓝[>] 0)
      (𝓝 ((4 * K * V + U + 0) ^ (r + 1))) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₃ : ∫ ω, (∑ i ∈ s, X i ω) ^ (2 * r + 2) ∂μ ≤ (4 * K * V + U + 0) ^ (r + 1) := by
    refine ge_of_tendsto h₂ ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (h₁ δ hδ).2
  rw [add_zero] at h₃
  have h₄ := add_pow_le hKV hU₀ (r + 1)
  rw [hU₁, mul_pow, Nat.add_sub_cancel] at h₄
  refine h₃.trans (h₄.trans ?_)
  have hV₁ : 0 ≤ V ^ (r + 1) := pow_nonneg hV₀ _
  have hK₁ : 0 ≤ (4 * K) ^ (r + 1) := pow_nonneg (by linarith) _
  have h₈ : sumConst r * (V ^ (r + 1) + T) =
      2 ^ r * (((4 * K) ^ (r + 1) + 2 * K) * (V ^ (r + 1) + T)) := by
    rw [sumConst, ← hK]
    ring
  rw [← hV, ← hT, h₈]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two r)
  have h₅ := mul_nonneg hK₁ hT₀
  have h₆ := mul_nonneg hK₀.le hV₁
  have h₇ : ((4 * K) ^ (r + 1) + 2 * K) * (V ^ (r + 1) + T) =
      (4 * K) ^ (r + 1) * V ^ (r + 1) + 2 * K * T + ((4 * K) ^ (r + 1) * T +
        2 * (K * V ^ (r + 1))) := by ring
  rw [h₇]
  linarith

/-! ### Variables that are not negative -/

theorem sum_pow_succ_le_pow_sum {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (s : Finset ι) (n : ℕ) :
    ∑ i ∈ s, m i ^ (n + 1) ≤ (∑ i ∈ s, m i) ^ (n + 1) := by
  rw [pow_succ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hm i) (Finset.single_le_sum (fun j _ ↦ hm j) hi) n) (hm i)

/-- **Moments of a sum of independent variables that are not negative.** -/
theorem integral_sum_pow_le_of_nonneg {Y : ι → Ω → ℝ} (hY : iIndepFun Y μ)
    (hm : ∀ i, Measurable (Y i)) (h₀ : ∀ i ω, 0 ≤ Y i ω) {r : ℕ}
    (hi : ∀ i, Integrable (fun ω ↦ Y i ω ^ (2 * r + 2)) μ) (s : Finset ι) :
    Integrable (fun ω ↦ (∑ i ∈ s, Y i ω) ^ (2 * r + 2)) μ ∧
      ∫ ω, (∑ i ∈ s, Y i ω) ^ (2 * r + 2) ∂μ ≤
        2 ^ (2 * r + 1) * (sumConst r + 1) * ((∑ i ∈ s, ∫ ω, Y i ω ∂μ) ^ (2 * r + 2) +
          (∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ) ^ (r + 1) + ∑ i ∈ s, ∫ ω, Y i ω ^ (2 * r + 2) ∂μ) := by
  have he : Even (2 * r + 2) := (even_two_mul r).add even_two
  obtain ⟨m, hm'⟩ : ∃ m : ι → ℝ, m = fun i ↦ ∫ ω, Y i ω ∂μ := ⟨_, rfl⟩
  have hme : ∀ i, ∫ ω, Y i ω ∂μ = m i := fun i ↦ by rw [hm']
  have hm₀ : ∀ i, 0 ≤ m i := fun i ↦ by
    rw [hm']
    exact integral_nonneg (h₀ i)
  have hY₂ : ∀ i, Integrable (fun ω ↦ Y i ω ^ 2) μ := fun i ↦
    integrable_pow_of_le (hm i) he (hi i) (by omega)
  have hY₁ : ∀ i, Integrable (Y i) μ := fun i ↦ by
    have := integrable_pow_of_le (k := 1) (hm i) he (hi i) (by omega)
    simpa only [pow_one] using this
  -- the variables minus their means
  have hc : iIndepFun (fun i ω ↦ Y i ω - m i) μ :=
    hY.comp (fun i y ↦ y - m i) fun i ↦ measurable_id.sub_const (m i)
  have hcm : ∀ i, Measurable fun ω ↦ Y i ω - m i := fun i ↦ (hm i).sub_const _
  have hc₀ : ∀ i, ∫ ω, (Y i ω - m i) ∂μ = 0 := fun i ↦ by
    rw [integral_sub (hY₁ i) (integrable_const _), integral_const, probReal_univ, one_smul, hme,
      sub_self]
  have hcle : ∀ i ω, (Y i ω - m i) ^ (2 * r + 2) ≤ Y i ω ^ (2 * r + 2) + m i ^ (2 * r + 2) := by
    intro i ω
    rw [← he.pow_abs]
    rcases le_total (Y i ω) (m i) with h | h
    · refine (pow_le_pow_left₀ (abs_nonneg _) ?_ _).trans
        (le_add_of_nonneg_left (he.pow_nonneg _))
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact sub_le_self _ (h₀ i ω)
    · refine (pow_le_pow_left₀ (abs_nonneg _) ?_ _).trans
        (le_add_of_nonneg_right (he.pow_nonneg _))
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact sub_le_self _ (hm₀ i)
  have hci : ∀ i, Integrable (fun ω ↦ (Y i ω - m i) ^ (2 * r + 2)) μ := by
    intro i
    refine ((hi i).add (integrable_const (m i ^ (2 * r + 2)))).mono'
      ((hcm i).pow_const _).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (he.pow_nonneg _)]
    exact hcle i ω
  obtain ⟨h₁, h₂⟩ := integral_sum_pow_le hc hcm hc₀ hci s
  -- second moments and high moments of the centred variables
  have h₃ : ∑ i ∈ s, ∫ ω, (Y i ω - m i) ^ 2 ∂μ ≤ ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have e : (fun ω ↦ (Y i ω - m i) ^ 2) = fun ω ↦ Y i ω ^ 2 + (m i ^ 2 - 2 * m i * Y i ω) :=
      funext fun ω ↦ by ring
    have h₄ : Integrable (fun ω ↦ m i ^ 2 - 2 * m i * Y i ω) μ :=
      (integrable_const _).sub ((hY₁ i).const_mul _)
    rw [e, integral_add (hY₂ i) h₄, integral_sub (integrable_const _) ((hY₁ i).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hme]
    nlinarith [sq_nonneg (m i)]
  have h₄ : ∑ i ∈ s, ∫ ω, (Y i ω - m i) ^ (2 * r + 2) ∂μ ≤
      ∑ i ∈ s, ∫ ω, Y i ω ^ (2 * r + 2) ∂μ + (∑ i ∈ s, m i) ^ (2 * r + 2) := by
    refine le_trans ?_ (add_le_add le_rfl (sum_pow_succ_le_pow_sum hm₀ s (2 * r + 1)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (integral_mono (hci i) ((hi i).add (integrable_const (m i ^ (2 * r + 2))))
      (hcle i)).trans (le_of_eq ?_)
    have h₅ : ∫ ω, (Y i ω ^ (2 * r + 2) + m i ^ (2 * r + 2)) ∂μ =
        ∫ ω, Y i ω ^ (2 * r + 2) ∂μ + m i ^ (2 * r + 2) := by
      rw [integral_add (hi i) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact h₅
  -- back to the variables themselves
  have h₅ : ∀ ω, (∑ i ∈ s, Y i ω) ^ (2 * r + 2) ≤ 2 ^ (2 * r + 1) *
      ((∑ i ∈ s, (Y i ω - m i)) ^ (2 * r + 2) + (∑ i ∈ s, m i) ^ (2 * r + 2)) := by
    intro ω
    have h₆ := he.add_pow_le (a := ∑ i ∈ s, (Y i ω - m i)) (b := ∑ i ∈ s, m i)
    have e₁ : ∑ i ∈ s, (Y i ω - m i) + ∑ i ∈ s, m i = ∑ i ∈ s, Y i ω := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_add_cancel (Y i ω) (m i)
    have e₂ : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    rw [e₁, e₂] at h₆
    exact h₆
  have h₆ : Integrable (fun ω ↦ 2 ^ (2 * r + 1) *
      ((∑ i ∈ s, (Y i ω - m i)) ^ (2 * r + 2) + (∑ i ∈ s, m i) ^ (2 * r + 2))) μ :=
    (h₁.add (integrable_const _)).const_mul _
  have h₇ : Integrable (fun ω ↦ (∑ i ∈ s, Y i ω) ^ (2 * r + 2)) μ := by
    refine h₆.mono' ((Finset.measurable_fun_sum s fun i _ ↦ hm i).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (he.pow_nonneg _)]
    exact h₅ ω
  refine ⟨h₇, (integral_mono h₇ h₆ h₅).trans ?_⟩
  have h₈ : ∫ ω, 2 ^ (2 * r + 1) *
      ((∑ i ∈ s, (Y i ω - m i)) ^ (2 * r + 2) + (∑ i ∈ s, m i) ^ (2 * r + 2)) ∂μ =
        2 ^ (2 * r + 1) * (∫ ω, (∑ i ∈ s, (Y i ω - m i)) ^ (2 * r + 2) ∂μ +
          (∑ i ∈ s, m i) ^ (2 * r + 2)) := by
    rw [integral_const_mul, integral_add h₁ (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have h₉ : ∑ i ∈ s, ∫ ω, Y i ω ∂μ = ∑ i ∈ s, m i := Finset.sum_congr rfl fun i _ ↦ hme i
  refine h₈.le.trans ?_
  rw [h₉, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ i ∈ s, m i) ^ (2 * r + 2) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ) ^ (r + 1) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ i ∈ s, ∫ ω, Y i ω ^ (2 * r + 2) ∂μ := ⟨_, rfl⟩
  have hV₀ : 0 ≤ V := by
    rw [hV]
    exact pow_nonneg (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _) _
  have hT₀ : 0 ≤ T := by
    rw [hT]
    exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ he.pow_nonneg _
  have h₁₀ : (∑ i ∈ s, ∫ ω, (Y i ω - m i) ^ 2 ∂μ) ^ (r + 1) ≤ V := by
    rw [hV]
    exact pow_le_pow_left₀
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (Y i ω - m i)) h₃ _
  have h₁₁ := mul_le_mul_of_nonneg_left (add_le_add h₁₀ h₄) (sumConst_nonneg r)
  rw [← hM, ← hT] at h₁₁
  rw [← hM, ← hV, ← hT]
  have h₁₂ : (sumConst r + 1) * (M + V + T) =
      sumConst r * (V + (T + M)) + M + (V + T) := by ring
  have h₁₃ := h₂.trans h₁₁
  rw [h₁₂]
  linarith

end Integrals

end KExclusionFlux.KExclusion.Price
