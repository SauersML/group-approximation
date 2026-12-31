/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.Spectral

/-!
# Eigenvectors of a sum of operators in different coordinates

Let `A i` be a matrix on the functions on `V i`. `piSum A` is the operator `∑ i, A i` on the functions on
`∀ i, V i`, where `A i` acts in the coordinate `i`. If `e i` are orthonormal eigenvectors of `A i` that span
everything, then the products `x ↦ ∏ i, e i (ω i) (x i)` are orthonormal eigenvectors of `piSum A` that span
everything, with the sums of the eigenvalues.

This is used three times: for one card on a product of networks, for `k` independent cards, and for the rows of a
table that are shuffled independently.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix

namespace FullDeckCutoff

noncomputable section

section Complete

variable {X : Type*} [Fintype X] [DecidableEq X] {J : Type*} [Fintype J] [DecidableEq J]

lemma sum_mul_eq_ite {e : J → X → ℝ} (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (hs : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) (x y : X) :
    ∑ j, e j x * e j y = if x = y then 1 else 0 := by
  have h := congrFun (eq_sum_of_mem_span he (hs (Pi.single y 1))) x
  simp only [dotProduct_single, mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma mem_span_of_sum_mul_eq_ite {e : J → X → ℝ}
    (hδ : ∀ x y, ∑ j, e j x * e j y = if x = y then 1 else 0) (f : X → ℝ) :
    f ∈ Submodule.span ℝ (Set.range e) := by
  have h : f = ∑ j, (∑ y, f y * e j y) • e j := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ y, ∑ j, f y * e j y * e j x = f y * if x = y then 1 else 0 := by
      intro y
      rw [← hδ x y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp [h1]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Complete

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)]

/-- A sum over the points that agree with `x` outside the coordinate `i`. -/
lemma sum_ite_agree (x : ∀ i, V i) (i : ι) (F : (∀ i, V i) → ℝ) :
    ∑ y, (if ∀ j, j ≠ i → x j = y j then F y else 0) = ∑ z, F (Function.update x i z) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => y i) (fun z => Function.update x i z) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact Finset.mem_univ _
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    rw [Function.update_of_ne hj]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_of_ne hj, hy j hj]
  · intro z _; simp
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    congr 1
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_of_ne hj, hy j hj]

/-- The operator `∑ i, A i`, where `A i` acts in the coordinate `i`. -/
def piSum (A : ∀ i, Matrix (V i) (V i) ℝ) : Matrix (∀ i, V i) (∀ i, V i) ℝ :=
  Matrix.of fun x y => ∑ i, if ∀ j, j ≠ i → x j = y j then A i (x i) (y i) else 0

lemma piSum_mulVec (A : ∀ i, Matrix (V i) (V i) ℝ) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    (piSum A *ᵥ f) x = ∑ i, ∑ z, A i (x i) z * f (Function.update x i z) := by
  simp only [piSum, mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ y : ∀ i, V i, (if ∀ j, j ≠ i → x j = y j then A i (x i) (y i) else 0) * f y =
      if ∀ j, j ≠ i → x j = y j then A i (x i) (y i) * f y else 0 := by
    intro y; split_ifs <;> simp
  simp only [h]
  rw [sum_ite_agree x i fun y => A i (x i) (y i) * f y]
  simp

/-- The product of functions of the single coordinates. -/
def piFun {J : ι → Type*} (e : ∀ i, J i → V i → ℝ) (ω : ∀ i, J i) (x : ∀ i, V i) : ℝ :=
  ∏ i, e i (ω i) (x i)

variable {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {A : ∀ i, Matrix (V i) (V i) ℝ} {e : ∀ i, J i → V i → ℝ} {μ : ∀ i, J i → ℝ}

theorem isEigenFamily_piFun (h : ∀ i, IsEigenFamily (A i) (e i) (μ i)) :
    IsEigenFamily (piSum A) (piFun e) (fun ω => ∑ i, μ i (ω i)) where
  orth := by
    intro ω ω'
    have h1 : piFun e ω ⬝ᵥ piFun e ω' = ∏ i, ∑ z, e i (ω i) z * e i (ω' i) z := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun x _ => by rw [piFun, piFun, ← Finset.prod_mul_distrib]
    have h2 : ∀ i, ∑ z, e i (ω i) z * e i (ω' i) z = if ω i = ω' i then 1 else 0 :=
      fun i => (h i).orth (ω i) (ω' i)
    rw [h1, Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_ite_zero]
    simp [funext_iff]
  eig := by
    intro ω
    ext x
    rw [piSum_mulVec, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ z, piFun e ω (Function.update x i z) =
        e i (ω i) z * ∏ j ∈ Finset.univ.erase i, e j (ω j) (x j) := by
      intro z
      rw [piFun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 : ∑ z, A i (x i) z * e i (ω i) z = μ i (ω i) * e i (ω i) (x i) := by
      have h3 := congrFun ((h i).eig (ω i)) (x i)
      simpa [mulVec, dotProduct] using h3
    calc ∑ z, A i (x i) z * piFun e ω (Function.update x i z)
        = (∑ z, A i (x i) z * e i (ω i) z) * ∏ j ∈ Finset.univ.erase i, e j (ω j) (x j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by rw [h1]; ring
      _ = μ i (ω i) * piFun e ω x := by
          rw [h2, piFun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc]

theorem piFun_span (h : ∀ i, IsEigenFamily (A i) (e i) (μ i))
    (hs : ∀ i f, f ∈ Submodule.span ℝ (Set.range (e i))) (f : (∀ i, V i) → ℝ) :
    f ∈ Submodule.span ℝ (Set.range (piFun e)) := by
  refine mem_span_of_sum_mul_eq_ite (fun x y => ?_) f
  have h1 : ∑ ω, piFun e ω x * piFun e ω y = ∏ i, ∑ j, e i j (x i) * e i j (y i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun ω _ => by rw [piFun, piFun, ← Finset.prod_mul_distrib]
  rw [h1, Finset.prod_congr rfl fun i _ => sum_mul_eq_ite (h i).orth (hs i) (x i) (y i),
    Finset.prod_ite_zero]
  simp [funext_iff]

/-- The trace of the exponential of a sum of operators in different coordinates is a product. -/
theorem trace_exp_piSum (hA : ∀ i, (A i).IsSymm) (c : ℝ) :
    trace (NormedSpace.exp (c • piSum A)) = ∏ i, trace (NormedSpace.exp (c • A i)) := by
  choose n e μ h hs using fun i => exists_eigenFamily_top ((hA i).smul c)
  have hsum : c • piSum A = piSum fun i => c • A i := by
    ext x y
    simp only [piSum, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hsum, trace_exp_eq_sum (isEigenFamily_piFun h) (piFun_span h hs),
    Finset.prod_congr rfl fun i _ => trace_exp_eq_sum (h i) (hs i), Finset.prod_univ_sum,
    Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun ω _ => Real.exp_sum _ _

end

end FullDeckCutoff
