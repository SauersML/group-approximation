/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Reach
public import ProximityRoutesKPZ.Ch3.Trace
public import ProximityRoutesKPZ.Ch2.Lemma51
public import ProximityRoutesKPZ.Ch2.CrossTools

/-!
# Chapter 3, §4: contacts near the left face

A contact gives a route from the first source through its low point which is almost a shortest one.
By Lemma 5.1 of chapter 2 such a route leaves the left face in a cone. So a contact near the left
face is near the source, outside the event of that lemma.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence

namespace ProximityRoutesKPZ
namespace Ch3

open Cut

/-- **A contact near the left face is near the source.** -/
lemma contact_left {M : Map} {L : ℕ} {q : ℤ × ℤ} (h : Regular M L q)
    (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    {S : Sources} {a : ℝ} (e1 : S.o₁ = Ch2.src a) (s2 : S.o₂.re = 0) {g R0 D : ℝ} (D0 : 0 ≤ D)
    (c : Contact M S (xc q) (sa L ^ 7) g) (dirs : Ch2.Dirs M a R0)
    (tolerance : g + 2 * gap L + 1 ≤ √R0) (left : (xc q).re ≤ D) :
    dist (xc q) S.o₁ ≤ R0 + 2 * D + 3 * sa L ^ 7 := by
  have s1 : S.o₁.re = 0 := by
    rw [e1]
    rfl
  obtain ⟨x, mx, dx, low, b1, -⟩ := contact_low h conn s1 s2 c
  have hv := h.valid
  have m1 := onMap_source hv s1
  have h0 : 0 ≤ sa L ^ 7 := pow_nonneg (by linarith [sa_big L]) _
  -- the route through the low point
  obtain ⟨l1, w1, n1⟩ := exists_walk_lt (conn _ _ m1 mx) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨y, l2, w2, ye, n2⟩ := Ch2.exists_near_opt hv conn mx (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨w, cw⟩ := w1.trans w2
  have best1 : best M S ≤ toRight M S.o₁ + S.c₁ := min_le_left _ _
  have short : cost M (l1 ++ l2.tail) ≤ toRight M S.o₁ + √R0 := by
    rw [cw]
    linarith
  rw [e1] at w short
  have cone := (dirs y _ w ye short).2 x (List.mem_append_left _ (List.mem_of_getLast? w1.last))
  have d1 := dist_triangle (xc q) x S.o₁
  rw [dist_comm (xc q) x] at d1
  have xre : x.re ≤ D + sa L ^ 7 := by
    have k := (le_abs_self _).trans (Complex.abs_re_le_norm (x - xc q))
    rw [Complex.sub_re, ← dist_eq_norm] at k
    linarith
  have dxo : dist x S.o₁ ≤ R0 + 2 * (D + sa L ^ 7) := by
    rcases le_total R0 (dist x S.o₁) with far | near
    · rw [e1] at far ⊢
      have k := cone far
      have er : (x - Ch2.src a).re = x.re := by
        rw [Complex.sub_re]
        exact sub_zero _
      have R00 : 0 ≤ R0 := by
        by_contra neg
        rw [not_le] at neg
        have z : √R0 = 0 := Real.sqrt_eq_zero_of_nonpos neg.le
        have tn : 0 ≤ g := by
          have := toRight_nonneg' hv x
          have : best M S ≤ pot M S x + toRight M x := best_le hv conn s1 s2 mx
          linarith
        linarith [gap_nonneg L]
      linarith
    · linarith
  linarith

end Ch3
end ProximityRoutesKPZ
