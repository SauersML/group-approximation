/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Convex.Deriv

/-!
# A concave function without corners has a continuous derivative, up to the ends

Let `f` be concave on `[a, b]` and let it have a derivative at every point between `a` and `b`.  Let
its slopes at the two ends be bounded.  Then `f` is continuously differentiable on `[a, b]`, the
ends included (`contDiffOn_of_concaveOn`).

*Proof.*  At an end the slopes are monotone and bounded, so they have a limit.  So `f` has a
derivative on all of `[a, b]`.  The derivative of a concave function falls.  By Darboux's theorem it
leaves out no value between two of its values.  A monotone function that leaves out no value has no
jump.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace KExclusionFlux.KExclusion

variable {f F : ℝ → ℝ} {a b B : ℝ}

/-- **A falling function that leaves out no value is continuous.** -/
theorem continuousOn_of_antitoneOn (hF : AntitoneOn F (Icc a b))
    (hc : (F '' Icc a b).OrdConnected) : ContinuousOn F (Icc a b) := by
  intro x hx
  have hab : a ≤ b := hx.1.trans hx.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine tendsto_order.2 ⟨fun c hcx ↦ ?_, fun c hcx ↦ ?_⟩
  · rcases lt_or_ge c (F b) with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact h.trans_le (hF hy hb hy.2)
    · obtain ⟨m, hm, hm'⟩ := exists_between hcx
      obtain ⟨z, hz, hzm⟩ := hc.out (mem_image_of_mem F hb) (mem_image_of_mem F hx)
        ⟨h.trans hm.le, hm'.le⟩
      have hxz : x < z := by
        by_contra h1
        have h2 := hF hz hx (not_lt.1 h1)
        rw [hzm] at h2
        exact absurd hm' (not_lt.2 h2)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxz)] with y hy
        hyz
      have h1 := hF hy hz (le_of_lt hyz)
      rw [hzm] at h1
      exact hm.trans_le h1
  · rcases lt_or_ge (F a) c with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hF ha hy hy.1).trans_lt h
    · obtain ⟨m, hm, hm'⟩ := exists_between hcx
      obtain ⟨z, hz, hzm⟩ := hc.out (mem_image_of_mem F hx) (mem_image_of_mem F ha)
        ⟨hm.le, hm'.le.trans h⟩
      have hzx : z < x := by
        by_contra h1
        have h2 := hF hx hz (not_lt.1 h1)
        rw [hzm] at h2
        exact absurd hm (not_lt.2 h2)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hzx)] with y hy
        hyz
      have h1 := hF hz hy (le_of_lt hyz)
      rw [hzm] at h1
      exact h1.trans_lt hm'

/-- At the left end bounded slopes give a derivative. -/
theorem differentiableWithinAt_left (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f)
    (hB : ∀ x ∈ Ioc a b, f x - f a ≤ B * (x - a)) : DifferentiableWithinAt ℝ f (Icc a b) a := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hs := hf.slope_anti ha
  have hmem : ∀ x ∈ Ioc a b, x ∈ Icc a b \ {a} := fun x hx ↦ ⟨⟨hx.1.le, hx.2⟩, hx.1.ne'⟩
  have hbd : BddAbove (slope f a '' Ioc a b) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hx.1)]
    exact hB x hx
  have hne : (slope f a '' Ioc a b).Nonempty := ⟨_, b, ⟨hab, le_rfl⟩, rfl⟩
  refine HasDerivWithinAt.differentiableWithinAt (f' := sSup (slope f a '' Ioc a b)) ?_
  refine hasDerivWithinAt_iff_tendsto_slope.2 (tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩)
  · obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu.1)] with y hy
      hyu
    exact h.trans_le (hs hy (hmem u hu) (le_of_lt hyu))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 : y ∈ Ioc a b := ⟨lt_of_le_of_ne hy.1.1 fun h ↦ hy.2 h.symm, hy.1.2⟩
    exact (le_csSup hbd (mem_image_of_mem _ h1)).trans_lt hc

/-- At the right end bounded slopes give a derivative. -/
theorem differentiableWithinAt_right (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f)
    (hB : ∀ x ∈ Ico a b, f x - f b ≤ B * (b - x)) : DifferentiableWithinAt ℝ f (Icc a b) b := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hs := hf.slope_anti hb
  have hmem : ∀ x ∈ Ico a b, x ∈ Icc a b \ {b} := fun x hx ↦ ⟨⟨hx.1, hx.2.le⟩, hx.2.ne⟩
  have hbd : BddBelow (slope f b '' Ico a b) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.2 hx.2)]
    have h1 := hB x hx
    linarith
  have hne : (slope f b '' Ico a b).Nonempty := ⟨_, a, ⟨le_rfl, hab⟩, rfl⟩
  refine HasDerivWithinAt.differentiableWithinAt (f' := sInf (slope f b '' Ico a b)) ?_
  refine hasDerivWithinAt_iff_tendsto_slope.2 (tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 : y ∈ Ico a b := ⟨hy.1.1, lt_of_le_of_ne hy.1.2 fun h ↦ hy.2 h⟩
    exact hc.trans_le (csInf_le hbd (mem_image_of_mem _ h1))
  · obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.2)] with y hy
      hyu
    exact (hs (hmem u hu) hy (le_of_lt hyu)).trans_lt h

/-- **A concave function without corners and with bounded slopes at the ends is continuously
differentiable, the ends included.** -/
theorem contDiffOn_of_concaveOn (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f)
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) (hl : ∀ x ∈ Ioc a b, f x - f a ≤ B * (x - a))
    (hr : ∀ x ∈ Ico a b, f x - f b ≤ B * (b - x)) : ContDiffOn ℝ 1 f (Icc a b) := by
  have h1 : DifferentiableOn ℝ f (Icc a b) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | h2
    · exact differentiableWithinAt_left hab hf hl
    · rcases eq_or_lt_of_le hx.2 with rfl | h3
      · exact differentiableWithinAt_right hab hf hr
      · exact (hd x ⟨h2, h3⟩).differentiableWithinAt
  exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨h1, continuousOn_of_antitoneOn (hf.antitoneOn_derivWithin h1)
      (ordConnected_Icc.image_derivWithin h1)⟩

end KExclusionFlux.KExclusion
