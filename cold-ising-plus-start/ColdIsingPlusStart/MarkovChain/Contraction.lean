/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.MarkovChain.Semigroup

/-!
# A contraction gives a Poincaré inequality

Let a reversible chain on a finite set have a distance `d` that decreases at rate `κ` when two
copies of the chain run together.  Then `κ * variance f ≤ energy f` for every function `f`
(`variance_le_of_contraction`).  This is due to M.-F. Chen.  It is enough to look at pairs of
neighbours, if `d` is the length of the shortest path between two states; for discrete time this is
the path coupling of R. Bubley and M. Dyer.

The hypothesis `hdrift` is the dual form of the contraction: if `f` is `1`-Lipschitz and
`f x - f y = d x y`, then the generator lowers this difference at rate at least `κ * d x y`.  In
this form no coupling has to be written down.  In applications one writes the generator as a sum
over moves and compares the moves from `x` with those from `y`.

The proof looks at an eigenfunction of the generator, and at a pair of neighbours at which its
difference quotient is largest.  There is no semigroup in it.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteMarkov

variable {Ω : Type*} [Fintype Ω]

/-- The spectral theorem for a symmetric real matrix, in coordinates: there are eigenvectors `v i`
with eigenvalues `l i`, and the coordinates with respect to them compute the scalar product. -/
theorem exists_eigenvectors [DecidableEq Ω] {A : Matrix Ω Ω ℝ} (hA : A.IsHermitian) :
    ∃ (v : Ω → Ω → ℝ) (l : Ω → ℝ), (∀ i x, ∑ y, A x y * v i y = l i * v i x) ∧
      ∀ w w' : Ω → ℝ, ∑ i, (∑ x, v i x * w x) * (∑ x, v i x * w' x) = ∑ x, w x * w' x := by
  refine ⟨fun i x ↦ hA.eigenvectorBasis i x, hA.eigenvalues, fun i x ↦ ?_, fun w w' ↦ ?_⟩
  · have h := congrFun (hA.mulVec_eigenvectorBasis i) x
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h
  · have key : ∀ (i : Ω) (u : Ω → ℝ),
        inner ℝ (hA.eigenvectorBasis i) (WithLp.toLp 2 u) = ∑ x, hA.eigenvectorBasis i x * u x := by
      intro i u
      simp [PiLp.inner_apply, mul_comm]
    have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 w) (WithLp.toLp 2 w')
    have h2 : inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 w' : EuclideanSpace ℝ Ω) =
        ∑ x, w x * w' x := by
      simp [PiLp.inner_apply, mul_comm]
    rw [← h2, ← h]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← key i w, ← key i w', real_inner_comm]

/-- **A contraction gives a Poincaré inequality.**  The pairs with `Λ x y` are the neighbours, and
`hpath` says that a function is Lipschitz for the distance `d` as soon as it is so for the
neighbours. -/
theorem variance_le_of_contraction {μ : Ω → ℝ} {Q : Matrix Ω Ω ℝ} (hμ : IsProbability μ)
    (hpos : ∀ x, 0 < μ x) (hQ : IsGenerator Q) (h : Reversible μ Q) {d : Ω → Ω → ℝ}
    {Λ : Ω → Ω → Prop} (hd : ∀ x y, Λ x y → 0 < d x y)
    (hpath : ∀ (f : Ω → ℝ) (M : ℝ), 0 ≤ M → (∀ x y, Λ x y → f x - f y ≤ M * d x y) →
      ∀ x y, f x - f y ≤ M * d x y)
    {κ : ℝ} (hdrift : ∀ x y, Λ x y → ∀ f : Ω → ℝ, (∀ u v, f u - f v ≤ d u v) →
      f x - f y = d x y → ∑ u, Q x u * f u - ∑ u, Q y u * f u ≤ -(κ * d x y))
    (f : Ω → ℝ) : κ * variance μ f ≤ energy μ Q f := by
  classical
  -- a symmetric matrix with the same eigenvalues as `-Q`
  obtain ⟨s, hs⟩ : ∃ s : Ω → ℝ, ∀ x, s x = √(μ x) := ⟨_, fun _ ↦ rfl⟩
  have hs0 : ∀ x, 0 < s x := fun x ↦ by
    rw [hs x]
    exact Real.sqrt_pos.2 (hpos x)
  have hss : ∀ x, s x * s x = μ x := fun x ↦ by
    rw [hs x]
    exact Real.mul_self_sqrt (hμ.nonneg x)
  obtain ⟨A, hA⟩ : ∃ A : Matrix Ω Ω ℝ, ∀ x y, A x y = -(s x * Q x y / s y) :=
    ⟨Matrix.of fun x y ↦ -(s x * Q x y / s y), fun _ _ ↦ rfl⟩
  have hsymm : ∀ x y, A y x = A x y := by
    intro x y
    have h1 := h x y
    rw [← hss x, ← hss y] at h1
    have h2 : s y * Q y x / s x = s x * Q x y / s y := by
      rw [div_eq_div_iff (hs0 x).ne' (hs0 y).ne']
      linear_combination -h1
    rw [hA, hA, h2]
  have hherm : A.IsHermitian := Matrix.IsHermitian.ext fun x y ↦ by
    rw [star_trivial]
    exact hsymm x y
  obtain ⟨v, l, hv, hb⟩ := exists_eigenvectors hherm
  -- the eigenfunctions of `Q`
  have hQv : ∀ i x, ∑ y, Q x y * (v i y / s y) = -(l i * (v i x / s x)) := by
    intro i x
    have h1 : ∑ y, A x y * v i y = -(s x * ∑ y, Q x y * (v i y / s y)) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [hA x y]
      ring
    have h2 : s x * ∑ y, Q x y * (v i y / s y) = -(l i * v i x) := by
      rw [← hv i x, h1, neg_neg]
    have h3 : ∑ y, Q x y * (v i y / s y) = -(l i * v i x) / s x := by
      rw [eq_div_iff (hs0 x).ne', mul_comm]
      exact h2
    rw [h3]
    ring
  -- an eigenfunction is constant, or its eigenvalue is at least `κ`
  have hl : ∀ i, (∀ x y, v i x / s x = v i y / s y) ∨ κ ≤ l i := by
    intro i
    obtain ⟨g, hg⟩ : ∃ g : Ω → ℝ, ∀ x, g x = v i x / s x := ⟨_, fun _ ↦ rfl⟩
    have hQg : ∀ x, ∑ y, Q x y * g y = -(l i * g x) := by
      intro x
      simp only [hg]
      exact hQv i x
    simp only [← hg]
    by_cases hc : ∀ x y, Λ x y → g x - g y ≤ 0
    · left
      have h1 : ∀ x y, g x - g y ≤ 0 := by
        intro x y
        have h2 := hpath g 0 le_rfl (fun x y hxy ↦ by rw [zero_mul]; exact hc x y hxy) x y
        rwa [zero_mul] at h2
      intro x y
      linarith [h1 x y, h1 y x]
    · right
      obtain ⟨x₁, y₁, h₁, hlt⟩ : ∃ x y, Λ x y ∧ 0 < g x - g y := by
        by_contra h0
        exact hc fun x y hxy ↦ not_lt.1 fun h1 ↦ h0 ⟨x, y, hxy, h1⟩
      obtain ⟨p, hp, hmax⟩ := exists_max_image (univ.filter fun p : Ω × Ω ↦ Λ p.1 p.2)
        (fun p ↦ (g p.1 - g p.2) / d p.1 p.2) ⟨(x₁, y₁), by simpa using h₁⟩
      obtain ⟨x, y⟩ := p
      have hxy : Λ x y := by simpa using hp
      have hdxy := hd x y hxy
      obtain ⟨M, hM⟩ : ∃ M, M = (g x - g y) / d x y := ⟨_, rfl⟩
      have hmax' : ∀ u w, Λ u w → (g u - g w) / d u w ≤ M := by
        intro u w huw
        rw [hM]
        exact hmax (u, w) (by simpa using huw)
      have hM0 : 0 < M := (div_pos hlt (hd _ _ h₁)).trans_le (hmax' _ _ h₁)
      have hlip : ∀ u w, g u - g w ≤ M * d u w :=
        hpath g M hM0.le fun u w huw ↦ (div_le_iff₀ (hd u w huw)).1 (hmax' u w huw)
      have hgxy : g x - g y = M * d x y := by
        rw [hM, div_mul_cancel₀ _ hdxy.ne']
      have hQM : ∀ z, ∑ u, Q z u * (g u / M) = -(l i * g z) / M := by
        intro z
        rw [← hQg z, sum_div]
        exact sum_congr rfl fun u _ ↦ (mul_div_assoc _ _ _).symm
      have h2 := hdrift x y hxy (fun u ↦ g u / M)
        (fun u w ↦ by
          rw [← sub_div, div_le_iff₀ hM0, mul_comm]
          exact hlip u w)
        (by rw [← sub_div, hgxy, mul_div_cancel_left₀ _ hM0.ne'])
      rw [hQM x, hQM y] at h2
      have h3 : -(l i * g x) / M - -(l i * g y) / M = -(l i * d x y) := by
        have h4 : g x = g y + M * d x y := by linarith
        rw [h4, div_sub_div_same, div_eq_iff hM0.ne']
        ring
      rw [h3] at h2
      exact le_of_mul_le_mul_right (by linarith) hdxy
  -- expand `s * (f - mean f)` in the eigenvectors
  obtain ⟨g, hg⟩ : ∃ g : Ω → ℝ, ∀ x, g x = f x - mean μ f := ⟨_, fun _ ↦ rfl⟩
  have hg0 : ∑ x, μ x * g x = 0 := by
    simp only [hg, mul_sub, sum_sub_distrib, ← sum_mul, hμ.sum_eq_one, one_mul]
    exact sub_self (mean μ f)
  have hvar : variance μ f = ∑ i, (∑ x, v i x * (s x * g x)) * ∑ x, v i x * (s x * g x) := by
    rw [hb, variance]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← hg x, ← hss x]
    ring
  have hAg : ∀ x, ∑ y, A x y * (s y * g y) = -(s x * ∑ y, Q x y * g y) := by
    intro x
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    have h1 : s x * Q x y / s y * (s y * g y) = s x * (Q x y * g y) := by
      rw [div_mul_eq_mul_div, div_eq_iff (hs0 y).ne']
      ring
    rw [hA x y, neg_mul, h1]
  have hen : energy μ Q f = ∑ i, l i *
      ((∑ x, v i x * (s x * g x)) * ∑ x, v i x * (s x * g x)) := by
    have h1 : energy μ Q f = energy μ Q g := by
      simp only [energy, hg, sub_sub_sub_cancel_right]
    have h2 : energy μ Q g = ∑ x, s x * g x * ∑ y, A x y * (s y * g y) := by
      rw [← neg_neg (energy μ Q g), ← sum_mul_generator hQ h, ← sum_neg_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [hAg x, ← hss x]
      ring
    rw [h1, h2, ← hb]
    refine sum_congr rfl fun i _ ↦ ?_
    have h3 : ∑ x, v i x * ∑ y, A x y * (s y * g y) = l i * ∑ x, v i x * (s x * g x) := by
      calc ∑ x, v i x * ∑ y, A x y * (s y * g y)
          = ∑ y, ∑ x, v i x * (A x y * (s y * g y)) := by
            simp only [mul_sum]
            exact sum_comm
        _ = ∑ y, (∑ x, A y x * v i x) * (s y * g y) := by
            refine sum_congr rfl fun y _ ↦ ?_
            rw [sum_mul]
            refine sum_congr rfl fun x _ ↦ ?_
            rw [hsymm x y]
            ring
        _ = l i * ∑ x, v i x * (s x * g x) := by
            rw [mul_sum]
            refine sum_congr rfl fun y _ ↦ ?_
            rw [hv i y]
            ring
    rw [h3]
    ring
  rw [hvar, hen, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rcases hl i with hc | hc
  · have h1 : ∑ x, v i x * (s x * g x) = 0 := by
      rcases isEmpty_or_nonempty Ω with hΩ | hΩ
      · exact sum_of_isEmpty _
      · obtain ⟨z⟩ := hΩ
        calc ∑ x, v i x * (s x * g x) = ∑ x, v i z / s z * (μ x * g x) := by
              refine sum_congr rfl fun x _ ↦ ?_
              rw [← hc x z, ← hss x, div_mul_eq_mul_div, eq_div_iff (hs0 x).ne']
              ring
          _ = 0 := by rw [← mul_sum, hg0, mul_zero]
    rw [h1, mul_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right hc (mul_self_nonneg _)

end FiniteMarkov
