/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A polytope whose faces are good for the planes, and how to cut off its faces

This is the part of the construction that is about a convex body only (`lem:faces` and `lem:cut` of the
written proof).

* `eq_zero_or_eq_zero_of_mem_face`: let the body be `{f + ν |w| ≤ 1}`, with `f` convex and `w` affine,
  and let `x, y` lie on its boundary with the middle of `[x, y]` on the boundary too.  Then `w x` and
  `w y` do not have strictly opposite signs.  So on a face `r` of a polytope of this shape each of the
  coordinates of `w` has a constant sign, and the zero set of `w` on `r` is a face of `r`.
-/

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The strict triangle inequality at a change of sign. -/
theorem abs_add_lt_of_mul_neg {a b : ℝ} (h : a * b < 0) : |a + b| < |a| + |b| := by
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_pos ha, abs_of_neg hb, abs_lt]
    constructor <;> linarith
  · rw [abs_of_neg ha, abs_of_pos hb, abs_lt]
    constructor <;> linarith

/-- **A coordinate that is counted in the body does not change its sign on a face.**  Here the body is
`{g ≤ 1}` with `g = f + ν * ∑ |w i|`, `f` convex, `w i` affine, and `x`, `y` and their middle are on the
level `g = 1`. -/
theorem mul_nonneg_of_mem_face {I : Type*} [Fintype I] {f : E → ℝ} (hf : ConvexOn ℝ univ f)
    (w : I → E →ᵃ[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν) {x y : E}
    (hx : f x + ν * ∑ i, |w i x| = 1) (hy : f y + ν * ∑ i, |w i y| = 1)
    (hm : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) +
      ν * ∑ i, |w i ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)| = 1) (i : I) :
    0 ≤ w i x * w i y := by
  by_contra hc
  have hc' : w i x * w i y < 0 := not_le.1 hc
  have hmid : ∀ j, w j ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = (1 / 2) * w j x + (1 / 2) * w j y := by
    intro j
    have h := Convex.combo_affine_apply (x := x) (y := y) (a := (1 / 2 : ℝ)) (b := 1 / 2)
      (f := w j) (by norm_num)
    simpa using h
  have hle : ∀ j, |w j ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)| ≤
      (1 / 2) * |w j x| + (1 / 2) * |w j y| := fun j => by
    rw [hmid]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hlt : |w i ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)| < (1 / 2) * |w i x| + (1 / 2) * |w i y| := by
    rw [hmid]
    have h : (1 / 2 * w i x) * (1 / 2 * w i y) < 0 := by nlinarith
    refine (abs_add_lt_of_mul_neg h).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum : ∑ j, |w j ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)| <
      (1 / 2) * ∑ j, |w j x| + (1 / 2) * ∑ j, |w j y| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
  have hfm : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (1 / 2) * f x + (1 / 2) * f y := by
    have h := hf.2 (mem_univ x) (mem_univ y) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simpa using h
  nlinarith [mul_lt_mul_of_pos_left hsum hν]

/-- **A nonnegative affine function on a polytope is bounded by another one whose zeros are zeros of
it.**  The polytope is the convex hull of the finite set `V`; it is enough to compare at the points of
`V`. -/
theorem exists_le_mul_of_zero {V : Finset E} (u v : E →ᵃ[ℝ] ℝ) (hu : ∀ x ∈ V, 0 ≤ u x)
    (hv : ∀ x ∈ V, 0 ≤ v x) (h : ∀ x ∈ V, v x = 0 → u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ convexHull ℝ (V : Set E), u x ≤ C * v x := by
  have hC : ∀ x : E, ∃ C : ℝ, x ∈ V → u x ≤ C * v x := fun x => by
    by_cases hx : x ∈ V
    · rcases (hv x hx).eq_or_lt with h0 | h0
      · exact ⟨0, fun _ => by rw [h x hx h0.symm]; simp⟩
      · exact ⟨u x / v x, fun _ => (div_mul_cancel₀ _ h0.ne').ge⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose C hC using hC
  set M := 1 + ∑ x ∈ V, |C x| with hM
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ x ∈ V, |C x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨M, hMpos, ?_⟩
  have hvert : (V : Set E) ⊆ {x | (M • v - u) x ∈ Ici (0 : ℝ)} := fun x hx => by
    have h1 : C x ≤ M := by
      have := Finset.single_le_sum (f := fun y => |C y|) (fun _ _ => abs_nonneg _)
        (Finset.mem_coe.1 hx)
      exact (le_abs_self _).trans (this.trans (by linarith))
    have h2 := (hC x hx).trans (mul_le_mul_of_nonneg_right h1 (hv x hx))
    change 0 ≤ M * v x - u x
    linarith
  have hconv : Convex ℝ {x | (M • v - u) x ∈ Ici (0 : ℝ)} :=
    (convex_Ici (0 : ℝ)).affine_preimage (M • v - u)
  intro x hx
  have h := convexHull_min hvert hconv hx
  change 0 ≤ M * v x - u x at h
  linarith

end SmoothAsphericalDimFour.Geometry
