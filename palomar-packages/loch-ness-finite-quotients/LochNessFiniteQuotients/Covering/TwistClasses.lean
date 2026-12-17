/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Classes
public import LochNessFiniteQuotients.Twist.LineTwist

/-!
# A twist fixes the class of its own circle

`mem_classGroup_of_twist`: if `h` is a twist about the circle below the line `l`, then `h` is in the
group of the class of `l.gen`. On the points of height `c` the twist is the identity on the surface,
and these points form a connected set that contains `z` and `l.gen • z`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients.HalfPlane

open PingPong

/-- The points of a given height form a connected set. -/
theorem isPreconnected_height (l : Line surfaceGroup Plane) (r : ℝ) :
    IsPreconnected {z | l.height z = r} := by
  have h : {z | l.height z = r} = (fun t : ℝ => l.chart.symm (t, r)) '' Set.univ := by
    ext z
    constructor
    · intro hz
      have hz' : l.height z = r := hz
      have e : ((l.chart z).1, r) = l.chart z := Prod.ext rfl hz'.symm
      exact ⟨(l.chart z).1, Set.mem_univ _,
        (congrArg l.chart.symm e).trans (l.chart.symm_apply_apply z)⟩
    · rintro ⟨t, -, rfl⟩
      change (l.chart (l.chart.symm (t, r))).2 = r
      rw [l.chart.apply_symm_apply]
  rw [h]
  exact isPreconnected_univ.image _
    (l.chart.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

theorem mem_classGroup_of_twist {Γ : Subgroup (Surface ≃ₜ Surface)} {l : Line surfaceGroup Plane}
    {ε c : ℝ} {θ : ℝ → ℝ} {k : Plane ≃ₜ Plane} {j₀ j₁ : ℤ} {h : fixing Γ basePoint}
    (H : IsTwistLift puncturedCover l ε c θ
    (restrictPunctured (toHomeo h) (toHomeo_fix h)) k j₀ j₁) :
    h ∈ classGroup Γ l.gen := by
  have hc : |c| < ε := by
    rw [abs_of_pos H.pos]
    exact H.lt
  obtain ⟨z₀, h0⟩ : ∃ z₀, l.height z₀ = c :=
    ⟨l.chart.symm (0, c), congrArg Prod.snd (l.chart.apply_symm_apply (0, c))⟩
  refine mem_classGroup_of_fix (isPreconnected_height l c) (z₀ := z₀) h0 ?_ fun z hz => ?_
  · have h1 := l.height_zpow 1 z₀
    rw [zpow_one] at h1
    exact h1.trans h0
  · have hz' : l.height z = c := hz
    have h1 := H.form z (by rw [hz']; exact hc)
    have h2 : θ (l.height z) = (j₁ : ℝ) := by
      rw [hz']
      exact H.high
    have h3 : l.chart.symm ((l.chart z).1 + j₁, l.height z) = l.gen ^ j₁ • z :=
      symm_add_int l.chart_gen z j₁
    rw [h2, h3, puncturedCover_smul] at h1
    exact congrArg Subtype.val h1

end LochNessFiniteQuotients.HalfPlane

end
