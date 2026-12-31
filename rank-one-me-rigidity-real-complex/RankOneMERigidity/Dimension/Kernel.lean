/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Dimension.Crossed
public import Mathlib.Data.Matrix.Mul

/-!
# Matrices over the crossed product from equivariant kernels

A kernel is a matrix of finite lists of monomials `f u_g`. Composition of kernels is the matrix
product, and two kernels with the same coefficient functions give the same matrix, so identities
between cochain operators can be checked pointwise.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace RankOneMERigidity.Lib.Dim

open MeasureTheory
open scoped ComplexConjugate ComplexOrder

variable {Y : Type} [MeasurableSpace Y] {G : Type} [Group G] [MulAction G Y]
  [MeasurableConstSMul G Y] {μ : Measure Y} [IsFiniteMeasure μ] [SMulInvariantMeasure G Y μ]
  {N : Type} [TracialVonNeumannAlgebra N] {π : Mono Y G →* N}
  {I J K : Type} [Fintype J]

/-- A matrix of finite sums of monomials. -/
abbrev Kern (Y : Type) [MeasurableSpace Y] (G I J : Type) := I → J → List (Mono Y G)

/-- The composition of kernels. -/
noncomputable def Kern.comp (a : Kern Y G I J) (b : Kern Y G J K) : Kern Y G I K :=
  fun i k => (Finset.univ : Finset J).toList.flatMap fun j =>
    (a i j).flatMap fun x => (b j k).map fun y => x * y

/-- The matrix of a kernel. -/
noncomputable def Kern.mat (π : Mono Y G →* N) (a : Kern Y G I J) : Matrix I J N :=
  fun i j => ((a i j).map π).sum

theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → N) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem Kern.mat_comp (a : Kern Y G I J) (b : Kern Y G J K) :
    Kern.mat π (a.comp b) = Kern.mat π a * Kern.mat π b := by
  ext i k
  rw [Matrix.mul_apply]
  unfold Kern.mat Kern.comp
  rw [sum_map_flatMap, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_map_flatMap, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rw [List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun y _ => map_mul π x y)

open Classical in
/-- The coefficient function of `u_g` in a list of monomials. -/
noncomputable def coef (l : List (Mono Y G)) (g : G) (y : Y) : ℂ :=
  (l.map fun x => if x.g = g then x.fn.f y else 0).sum

theorem integrable_coef_term (b : Mono Y G) (x : Mono Y G) :
    Integrable (fun y => conj (b.fn.f y) * x.fn.f y) μ := by
  obtain ⟨C, hC⟩ := b.fn.bdd
  obtain ⟨D, hD⟩ := x.fn.bdd
  refine Integrable.of_bound ((Complex.continuous_conj.measurable.comp b.fn.meas).mul
    x.fn.meas).aestronglyMeasurable (C * D) (ae_of_all _ fun y => ?_)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (hC y) (hD y) (norm_nonneg _) ((norm_nonneg _).trans (hC y))

theorem integrable_coef (b : Mono Y G) (l : List (Mono Y G)) :
    Integrable (fun y => conj (b.fn.f y) * coef l b.g y) μ := by
  classical
  induction l with
  | nil => simp [coef]
  | cons x l ih =>
    have e : (fun y => conj (b.fn.f y) * coef (x :: l) b.g y) = fun y =>
        (if x.g = b.g then conj (b.fn.f y) * x.fn.f y else 0) +
          conj (b.fn.f y) * coef l b.g y := by
      funext y
      simp only [coef, List.map_cons, List.sum_cons, mul_add, mul_ite, mul_zero]
    rw [e]
    refine Integrable.add ?_ ih
    by_cases h : x.g = b.g
    · simpa only [if_pos h] using integrable_coef_term b x
    · simp only [if_neg h]
      exact integrable_zero _ _ _

theorem tau_star_mul_sum (hstar : ∀ a, π (star a) = star (π a)) (htau : ∀ a, τ (π a) = phi μ a)
    (b : Mono Y G) (l : List (Mono Y G)) :
    τ (star (π b) * (l.map π).sum) = ∫ y, conj (b.fn.f y) * coef l b.g y ∂μ := by
  classical
  induction l with
  | nil => simp [coef]
  | cons x l ih =>
    have e : (fun y => conj (b.fn.f y) * coef (x :: l) b.g y) = fun y =>
        (if x.g = b.g then conj (b.fn.f y) * x.fn.f y else 0) +
          conj (b.fn.f y) * coef l b.g y := by
      funext y
      simp only [coef, List.map_cons, List.sum_cons, mul_add, mul_ite, mul_zero]
    have h1 : Integrable (fun y => if x.g = b.g then conj (b.fn.f y) * x.fn.f y else 0) μ := by
      by_cases h : x.g = b.g
      · simpa only [if_pos h] using integrable_coef_term b x
      · simp only [if_neg h]
        exact integrable_zero _ _ _
    rw [List.map_cons, List.sum_cons, mul_add, map_add, ih, e,
      integral_add h1 (integrable_coef b l), ← hstar, ← map_mul, htau, phi_star_mul]
    congr 1
    by_cases h : b.g = x.g
    · rw [if_pos h]
      simp only [if_pos h.symm]
    · rw [if_neg h]
      simp only [if_neg (Ne.symm h), integral_zero]

/-- Lists with the same coefficient functions have the same sum in the algebra. -/
theorem sum_eq_of_coef (hstar : ∀ a, π (star a) = star (π a)) (htau : ∀ a, τ (π a) = phi μ a)
    {l l' : List (Mono Y G)} (h : ∀ g, ∀ᵐ y ∂μ, coef l g y = coef l' g y) :
    (l.map π).sum = (l'.map π).sum := by
  set d := (l.map π).sum - (l'.map π).sum with hd
  have key : ∀ b : Mono Y G, τ (star (π b) * d) = 0 := by
    intro b
    rw [hd, mul_sub, map_sub, tau_star_mul_sum hstar htau, tau_star_mul_sum hstar htau,
      sub_eq_zero]
    exact integral_congr_ae ((h b.g).mono fun y hy => by simp only [hy])
  have key' : ∀ m : List (Mono Y G), τ (star (m.map π).sum * d) = 0 := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih => rw [List.map_cons, List.sum_cons, star_add, add_mul, map_add, key, ih, add_zero]
  have h0 : τ (star d * d) = 0 := by
    conv_lhs => arg 2; arg 1; arg 1; rw [hd]
    rw [star_sub, sub_mul, map_sub, key', key', sub_zero]
  have : d = 0 := by
    by_contra hne
    exact (τ_pos hne).ne' h0
  exact sub_eq_zero.1 this

theorem Kern.mat_congr (hstar : ∀ a, π (star a) = star (π a)) (htau : ∀ a, τ (π a) = phi μ a)
    {a b : Kern Y G I J} (h : ∀ i j g, ∀ᵐ y ∂μ, coef (a i j) g y = coef (b i j) g y) :
    Kern.mat π a = Kern.mat π b := by
  ext i j
  exact sum_eq_of_coef hstar htau (h i j)

/-- The operator of a kernel on functions of `(y, h)`, `h` in the group. -/
def Kern.act (a : Kern Y G I J) (v : J → Y → G → ℂ) : I → Y → G → ℂ := fun i y h =>
  ∑ j, ((a i j).map fun x => x.fn.f y * v j (x.g⁻¹ • y) (x.g⁻¹ * h)).sum

theorem list_sum_sum {α : Type} {M : Type*} [AddCommMonoid M] (l : List α) (f : α → J → M) :
    (l.map fun x => ∑ j, f x j).sum = ∑ j, (l.map fun x => f x j).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Finset.sum_add_distrib]

theorem sum_map_flatMap' {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem Kern.act_comp [Fintype K] (a : Kern Y G I J) (b : Kern Y G J K) (v : K → Y → G → ℂ) :
    (a.comp b).act v = a.act (b.act v) := by
  funext i y h
  unfold Kern.act Kern.comp
  have e : ∀ k, (((Finset.univ : Finset J).toList.flatMap fun j =>
      (a i j).flatMap fun x => (b j k).map fun z => x * z).map
        fun x => x.fn.f y * v k (x.g⁻¹ • y) (x.g⁻¹ * h)).sum =
      ∑ j, ((a i j).map fun x => ((b j k).map fun z => x.fn.f y *
        (z.fn.f (x.g⁻¹ • y) * v k (z.g⁻¹ • x.g⁻¹ • y) (z.g⁻¹ * (x.g⁻¹ * h)))).sum).sum := by
    intro k
    rw [sum_map_flatMap', Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_map_flatMap']
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
    change x.fn.f y * z.fn.f (x.g⁻¹ • y) * v k ((x.g * z.g)⁻¹ • y) ((x.g * z.g)⁻¹ * h) = _
    rw [mul_inv_rev, mul_smul, mul_assoc, mul_assoc z.g⁻¹]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← list_sum_sum]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← List.sum_map_mul_left]

open Classical in
theorem Kern.act_delta [DecidableEq J] (a : Kern Y G I J) (i : I) (j : J) (g : G) (y : Y) :
    a.act (fun j' _ h => if j' = j ∧ h = 1 then 1 else 0) i y g = coef (a i j) g y := by
  unfold Kern.act coef
  rw [Finset.sum_eq_single j]
  · refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp only [true_and, inv_mul_eq_one, mul_ite, mul_one, mul_zero]
  · intro b _ hb
    simp [hb]
  · simp

/-- Kernels acting equally have the same matrix. -/
theorem Kern.mat_congr_act (hstar : ∀ a, π (star a) = star (π a))
    (htau : ∀ a, τ (π a) = phi μ a) {a b : Kern Y G I J} (h : ∀ v, a.act v = b.act v) :
    Kern.mat π a = Kern.mat π b := by
  classical
  refine Kern.mat_congr hstar htau fun i j g => ae_of_all _ fun y => ?_
  rw [← Kern.act_delta, ← Kern.act_delta, h]

end RankOneMERigidity.Lib.Dim
