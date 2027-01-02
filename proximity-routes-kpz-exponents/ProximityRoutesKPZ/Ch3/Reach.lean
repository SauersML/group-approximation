/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Count

/-!
# Chapter 3, (1.3): the contacts lie near the source

A contact is at most as far from the first source as the cost from it to the right face allows.
So the number of all contacts is at most the square of this cost.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence

namespace ProximityRoutesKPZ
namespace Ch3

open Cut

variable {M : Map} {L : ℕ} {q : ℤ × ℤ}

lemma toRight_nonneg' (h : Valid M) (x : ℂ) : 0 ≤ toRight M x := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨y, -, rfl⟩
  exact d_nonneg h x y

lemma contact_near_source (h : Regular M L q)
    (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    {S : Sources} (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) {g : ℝ}
    (c : Contact M S (xc q) (sa L ^ 7) g) :
    dist (xc q) S.o₁ ≤ sa L ^ 7 + M.μ * (toRight M S.o₁ + g + 2 * gap L) := by
  obtain ⟨x, mx, dx, low, e1, -⟩ := contact_low h conn s1 s2 c
  have hv := h.valid
  have μ0 : 0 < M.μ := one_pos.trans_le hv.one_le_μ
  have b1 : best M S ≤ toRight M S.o₁ + S.c₁ := min_le_left _ _
  have t0 := toRight_nonneg' hv x
  have k : d M S.o₁ x ≤ toRight M S.o₁ + g + 2 * gap L := by linarith
  have j := dist_le_mul hv (conn _ _ (onMap_source hv s1) mx) k
  have tri := dist_triangle (xc q) x S.o₁
  rw [dist_comm (xc q) x, dist_comm x S.o₁] at tri
  linarith

/-- The number of all contacts of a map. -/
lemma card_contacts (a : ℤ) {S : Sources} (e1 : S.o₁ = ⟨0, a⟩) (s2 : S.o₂.re = 0) {g : ℝ}
    (g0 : 0 ≤ g) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    (Q : Finset (ℤ × ℤ))
    (hQ : ∀ q ∈ Q, Regular M L q ∧ Contact M S (xc q) (sa L ^ 7) g) :
    (Q.card : ℝ)
      ≤ (2 * (sa L ^ 7 + M.μ * (toRight M S.o₁ + g + 2 * gap L) + 1) + 1) ^ 2 := by
  rcases Q.eq_empty_or_nonempty with e | ⟨q₀, hq₀⟩
  · rw [e, Finset.card_empty, Nat.cast_zero]
    positivity
  have hv := (hQ q₀ hq₀).1.valid
  have μ0 : 0 < M.μ := one_pos.trans_le hv.one_le_μ
  have s1 : S.o₁.re = 0 := by rw [e1]
  have u : 0 ≤ sa L ^ 7 := pow_nonneg (by linarith [sa_big L]) _
  have w : 0 ≤ M.μ * (toRight M S.o₁ + g + 2 * gap L) :=
    mul_nonneg μ0.le (by linarith [toRight_nonneg' hv S.o₁, gap_nonneg L])
  refine card_cells (q₀ := (0, a)) (by linarith) fun q hq => ?_
  obtain ⟨r, c⟩ := hQ q hq
  have k := contact_near_source r conn s1 s2 c
  have half : dist S.o₁ (xc (0, a)) ≤ 1 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have x : (S.o₁ - xc (0, a)).re = -(1 / 2) := by
      rw [e1, Complex.sub_re]
      change (0 : ℝ) - (((0 : ℤ) : ℝ) + 1 / 2) = _
      norm_num
    have y : (S.o₁ - xc (0, a)).im = -(1 / 2) := by
      rw [e1, Complex.sub_im]
      change (a : ℝ) - ((a : ℝ) + 1 / 2) = _
      ring
    rw [x, y, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have tri := dist_triangle (xc q) S.o₁ (xc (0, a))
  linarith

end Ch3
end ProximityRoutesKPZ
