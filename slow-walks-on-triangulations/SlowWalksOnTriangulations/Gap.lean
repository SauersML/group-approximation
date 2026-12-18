/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Statements
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# The relaxation time and test functions

For a symmetric matrix `P` with nonnegative entries and row sums 1, for which only the constants are
fixed, every function `f` satisfies `(1 - λ₂) * ∑ (f - mean)² ≤ (∑ P x y (f x - f y)²) / 2`, and
`λ₂ < 1`. This is the usual variational bound for the relaxation time.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset

variable {α : Type*} [Fintype α]

/-- A symmetric transition matrix. (The entries on the diagonal play no role below.) -/
structure IsWalk (P : Matrix α α ℝ) : Prop where
  symm : ∀ x y, P x y = P y x
  nonneg : ∀ x y, x ≠ y → 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1

/-- The Dirichlet form for the counting measure. -/
noncomputable def energy (P : Matrix α α ℝ) (f : α → ℝ) : ℝ :=
  (∑ x, ∑ y, P x y * (f x - f y) ^ 2) / 2

theorem energy_eq {P : Matrix α α ℝ} (h : IsWalk P) (f : α → ℝ) :
    energy P f = ∑ x, f x ^ 2 - ∑ x, f x * P.mulVec f x := by
  have h1 : ∑ x, ∑ y, P x y * f x ^ 2 = ∑ x, f x ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, h.row_sum, one_mul]
  have h2 : ∑ x, ∑ y, P x y * f y ^ 2 = ∑ x, f x ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, sum_congr rfl fun x _ => h.symm x y, h.row_sum, one_mul]
  have h3 : ∑ x, ∑ y, P x y * (f x * f y) = ∑ x, f x * P.mulVec f x := by
    refine sum_congr rfl fun x _ => ?_
    have : P.mulVec f x = ∑ y, P x y * f y := rfl
    rw [this, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have h4 : ∑ x, ∑ y, P x y * (f x - f y) ^ 2 =
      ∑ x, ∑ y, P x y * f x ^ 2 + ∑ x, ∑ y, P x y * f y ^ 2
        - 2 * ∑ x, ∑ y, P x y * (f x * f y) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [energy, h4, h1, h2, h3]
  ring

theorem term_nonneg {P : Matrix α α ℝ} (h : IsWalk P) (f : α → ℝ) (x y : α) :
    0 ≤ P x y * (f x - f y) ^ 2 := by
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, sq, mul_zero, mul_zero]
  · exact mul_nonneg (h.nonneg x y hne) (sq_nonneg _)

theorem energy_nonneg {P : Matrix α α ℝ} (h : IsWalk P) (f : α → ℝ) : 0 ≤ energy P f :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => term_nonneg h f x y) (by norm_num)

/-- A function that `P` fixes has the same value at two neighbours. -/
theorem eq_of_fixed {P : Matrix α α ℝ} (h : IsWalk P) {f : α → ℝ} (hf : P.mulVec f = f) {x y : α}
    (hxy : 0 < P x y) : f x = f y := by
  have h1 : energy P f = 0 := by
    rw [energy_eq h, hf, sub_eq_zero]
    exact sum_congr rfl fun x _ => sq (f x)
  have h2 : ∑ x, ∑ y, P x y * (f x - f y) ^ 2 = 0 := by
    rw [energy] at h1
    linarith
  have h3 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ =>
    term_nonneg h f x y).1 h2 x (mem_univ x)
  have h4 := (sum_eq_zero_iff_of_nonneg fun y _ => term_nonneg h f x y).1 h3 y (mem_univ y)
  have h5 := (mul_eq_zero.1 h4).resolve_left hxy.ne'
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)

/-- A function that `P` multiplies by a number other than 1 has the sum 0. -/
theorem sum_eq_zero_of_eigen {P : Matrix α α ℝ} (h : IsWalk P) {f : α → ℝ} {l : ℝ}
    (hf : P.mulVec f = l • f) (hl : l ≠ 1) : ∑ x, f x = 0 := by
  have h1 : ∑ x, P.mulVec f x = ∑ x, f x := by
    have : ∀ x, P.mulVec f x = ∑ y, P x y * f y := fun _ => rfl
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, sum_congr rfl fun x _ => h.symm x y, h.row_sum, one_mul]
  have h2 : ∑ x, P.mulVec f x = l * ∑ x, f x := by
    rw [hf, mul_sum]
    exact sum_congr rfl fun x _ => rfl
  have h3 : (l - 1) * ∑ x, f x = 0 := by linarith
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hl)

/-- The eigenvalues that `secondEigenvalue` ranges over. -/
def spec (P : Matrix α α ℝ) : Set ℝ :=
  {l : ℝ | ∃ f : α → ℝ, f ≠ 0 ∧ ∑ x, f x = 0 ∧ P.mulVec f = l • f}

section Basis

variable [DecidableEq α]

omit [DecidableEq α] in
theorem inner_eq_sum(x y : EuclideanSpace ℝ α) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

/-- An orthonormal basis of eigenvectors, as plain functions. -/
theorem exists_eigenbasis {P : Matrix α α ℝ} (h : IsWalk P) :
    ∃ (l : α → ℝ) (b : α → α → ℝ), (∀ i, b i ≠ 0) ∧ (∀ i, P.mulVec (b i) = l i • b i) ∧
      ∀ f g : α → ℝ, ∑ i, (∑ x, f x * b i x) * (∑ x, b i x * g x) = ∑ x, f x * g x := by
  have hA : P.IsHermitian := by
    ext x y
    simp [Matrix.conjTranspose_apply, h.symm x y]
  refine ⟨hA.eigenvalues, fun i x => hA.eigenvectorBasis i x, fun i hi => ?_, fun i => ?_,
    fun f g => ?_⟩
  · refine hA.eigenvectorBasis.toBasis.ne_zero i ?_
    rw [OrthonormalBasis.coe_toBasis]
    ext x
    exact congrFun hi x
  · exact hA.mulVec_eigenvectorBasis i
  · have := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 f) (WithLp.toLp 2 g)
    simp only [inner_eq_sum] at this
    exact this

omit [DecidableEq α] in
/-- A symmetric matrix can be moved to the other factor. -/
theorem sum_mul_mulVec {P : Matrix α α ℝ} (h : IsWalk P) (f g : α → ℝ) :
    ∑ x, f x * P.mulVec g x = ∑ x, P.mulVec f x * g x := by
  have e : ∀ (u : α → ℝ) x, P.mulVec u x = ∑ y, P x y * u y := fun _ _ => rfl
  simp only [e, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [h.symm x y]
  ring

theorem spec_finite {P : Matrix α α ℝ} (h : IsWalk P) : (spec P).Finite := by
  obtain ⟨l, b, -, hb, hs⟩ := exists_eigenbasis h
  refine (Set.finite_range l).subset ?_
  rintro μ ⟨f, hf0, -, hf⟩
  by_contra hμ
  have hz : ∀ i, ∑ x, b i x * f x = 0 := by
    intro i
    have h1 : ∑ x, b i x * P.mulVec f x = μ * ∑ x, b i x * f x := by
      rw [hf, mul_sum]
      exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h2 : ∑ x, P.mulVec (b i) x * f x = l i * ∑ x, b i x * f x := by
      rw [hb, mul_sum]
      exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h3 : (l i - μ) * ∑ x, b i x * f x = 0 := by
      have := sum_mul_mulVec h (b i) f
      linarith
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun e => hμ ⟨i, e⟩)
  have h4 : ∑ x, f x * f x = 0 := by
    rw [← hs f f]
    exact sum_eq_zero fun i _ => by rw [hz i, mul_zero]
  refine hf0 (funext fun x => ?_)
  have h5 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg (f x)).1 h4 x (mem_univ x)
  exact mul_self_eq_zero.1 h5

theorem sum_mul_mulVec_le {P : Matrix α α ℝ} (h : IsWalk P)
    (conn : ∀ f : α → ℝ, P.mulVec f = f → ∀ x y, f x = f y) {g : α → ℝ} (hg : ∑ x, g x = 0) :
    ∑ x, g x * P.mulVec g x ≤ secondEigenvalue P * ∑ x, g x ^ 2 := by
  obtain ⟨l, b, hb0, hb, hs⟩ := exists_eigenbasis h
  have e1 : ∑ x, g x ^ 2 = ∑ i, (∑ x, b i x * g x) ^ 2 := by
    rw [sum_congr rfl fun x _ => sq (g x), ← hs g g]
    refine sum_congr rfl fun i _ => ?_
    rw [sq, sum_congr rfl fun x _ => mul_comm (g x) (b i x)]
  have e2 : ∑ x, g x * P.mulVec g x = ∑ i, l i * (∑ x, b i x * g x) ^ 2 := by
    rw [← hs g (P.mulVec g)]
    refine sum_congr rfl fun i _ => ?_
    have h2 : ∑ x, b i x * P.mulVec g x = l i * ∑ x, b i x * g x := by
      rw [sum_mul_mulVec h, hb, mul_sum]
      exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h2, sum_congr rfl fun x _ => mul_comm (g x) (b i x)]
    ring
  rw [e1, e2, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : l i = 1
  · have hc : ∀ x y, b i x = b i y := conn (b i) (by rw [hb, hi, one_smul])
    have hz : ∑ x, b i x * g x = 0 := by
      rcases isEmpty_or_nonempty α with he | ⟨⟨x0⟩⟩
      · simp
      · rw [sum_congr rfl fun x _ => by rw [hc x x0], ← mul_sum, hg, mul_zero]
    rw [hz]
    simp
  · have hm : l i ∈ spec P := ⟨b i, hb0 i, sum_eq_zero_of_eigen h (hb i) hi, hb i⟩
    exact mul_le_mul_of_nonneg_right (le_csSup (spec_finite h).bddAbove hm) (sq_nonneg _)

end Basis

/-- **The variational bound.** -/
theorem gap_mul_variance_le {P : Matrix α α ℝ} (h : IsWalk P)
    (conn : ∀ f : α → ℝ, P.mulVec f = f → ∀ x y, f x = f y) (f : α → ℝ) (c : ℝ)
    (hc : ∑ x, (f x - c) = 0) :
    (1 - secondEigenvalue P) * ∑ x, (f x - c) ^ 2 ≤ energy P f := by
  classical
  have h1 : energy P f = energy P fun x => f x - c := by
    simp only [energy, sub_sub_sub_cancel_right]
  have h2 := sum_mul_mulVec_le h conn (g := fun x => f x - c) hc
  rw [h1, energy_eq h]
  linarith

/-- If only the constants are fixed, the second eigenvalue is less than 1. -/
theorem secondEigenvalue_lt_one {P : Matrix α α ℝ} (h : IsWalk P)
    (conn : ∀ f : α → ℝ, P.mulVec f = f → ∀ x y, f x = f y) : secondEigenvalue P < 1 := by
  classical
  have hdef : secondEigenvalue P = sSup (spec P) := rfl
  rcases (spec P).eq_empty_or_nonempty with he | hne
  · rw [hdef, he, Real.sSup_empty]
    exact one_pos
  · obtain ⟨f, hf0, hsum, hf⟩ := hne.csSup_mem (spec_finite h)
    rw [← hdef] at hf
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf0 (funext hcon)
    have hpos : 0 < ∑ x, f x ^ 2 :=
      sum_pos' (fun x _ => sq_nonneg _) ⟨x, mem_univ x, by positivity⟩
    have h1 : ∑ x, f x * P.mulVec f x = secondEigenvalue P * ∑ x, f x ^ 2 := by
      rw [hf, mul_sum]
      exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h2 := energy_nonneg h f
    rw [energy_eq h, h1] at h2
    have h3 : secondEigenvalue P ≤ 1 := by
      by_contra hlt
      push Not at hlt
      nlinarith
    refine lt_of_le_of_ne h3 fun h4 => hx ?_
    rw [h4, one_smul] at hf
    have hconst := conn f hf
    rw [sum_congr rfl fun y _ => hconst y x, sum_const, nsmul_eq_mul] at hsum
    refine (mul_eq_zero.1 hsum).resolve_left ?_
    exact_mod_cast (card_pos.2 ⟨x, mem_univ x⟩).ne'

end SlowWalksOnTriangulations
