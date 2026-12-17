/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Twist.Strip
public import LochNessFiniteQuotients.Twist.Turn
public import LochNessFiniteQuotients.Twist.TwistLift

/-!
# The twist about a circle on the surface, from a line in the plane above it

`p` is a covering of the surface without the point `(0, 0)` by a plane `P`, with group `F`, and
`l` is a line in `P` with a strip of height `ε`. The image of the line is a circle on the
surface.

`exists_twist_of_line`: let the strip of height `ε` meet its translates only by powers of the
generator of `l`, and let `0 < c < ε`. Then there is a homeomorphism `T` of the whole surface that
preserves the orientation, fixes `(0, 0)` and is the identity outside the image of the closed strip
of height `c`. It has a lift `k` to `P` that in the strip of height `ε` is `(t, r) ↦ (t + θ r, r)`,
with `θ = 0` at height `-c` and `θ = 1` at height `c`. So `k` is the identity at height `-c` and the
generator at height `c`. `T` is the twist that `Twist/TwistCount.lean` speaks about.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients

open Set Topology

variable {F P : Type*} [TopologicalSpace P] [Group F] [MulAction F P]

/-- A homeomorphism of the surface that fixes `(0, 0)`, on the surface without this point. -/
def restrictPunctured (T : Surface ≃ₜ Surface) (h : T basePoint = basePoint) :
    {x : Surface // x ≠ basePoint} ≃ₜ {x : Surface // x ≠ basePoint} :=
  T.subtype fun _ => not_congr
    ⟨fun e => (congrArg T e).trans h, fun e => T.injective (e.trans h.symm)⟩

/-- **The twist about the circle below a line**, with its lift. -/
theorem exists_twist_of_line [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
    {p : P → {x : Surface // x ≠ basePoint}} (hp : IsQuotientCoveringMap p F) (l : Line F P)
    {ε c : ℝ} (hc : 0 < c) (hcε : c < ε) (hd : ∀ (g : F) (x : P), |l.height x| < ε →
      |l.height (g • x)| < ε → g ∈ Subgroup.zpowers l.gen) :
    ∃ (T : Surface ≃ₜ Surface) (h : T basePoint = basePoint) (θ : ℝ → ℝ) (k : P ≃ₜ P),
      T ∈ orientationPreserving ∧
      T ∈ supportedIn ((fun x => (p x : Surface)) '' {x | |l.height x| ≤ c}) ∧
      IsTwistLift p l ε c θ (restrictPunctured T h) k 0 1 := by
  let a : P → Surface := fun x => p x
  have ha : Continuous a := continuous_subtypeVal.comp hp.continuous
  have hne : IsOpen {x : Surface | x ≠ basePoint} := isOpen_ne
  have hv : IsOpenMap (Subtype.val : {x : Surface // x ≠ basePoint} → Surface) :=
    hne.isOpenMap_subtypeVal
  have hao : IsOpenMap a := hv.comp hp.isCoveringMap.isOpenMap
  have hF : ∀ x y : P, a x = a y ↔ x ∈ MulAction.orbit F y := fun x y =>
    ⟨fun h => hp.apply_eq_iff_mem_orbit.1 (Subtype.ext h),
      fun h => congrArg Subtype.val (hp.apply_eq_iff_mem_orbit.2 h)⟩
  obtain ⟨e, h1, h2, h3⟩ := exists_annulusChart l.chart ha hao hF l.chart_gen hd
  have hs : Real.exp (-c) < Real.exp c := Real.exp_lt_exp.2 (by linarith)
  obtain ⟨T, hT, hTs, hTe, hTo⟩ := exists_turn e (Real.exp_lt_exp.2 (neg_lt_neg hcε)) hs
    (Real.exp_lt_exp.2 hcε) h2
  have hn : ∀ x, |l.height x| < ε → ‖e (a x)‖ = Real.exp (l.height x) := fun x hx => by
    rw [h3 x hx]
    exact norm_wrap _
  have hb : T basePoint = basePoint := by
    refine hTo _ fun h => ?_
    rw [h1] at h
    obtain ⟨x, -, hx⟩ := h
    exact (p x).2 hx
  -- the angle, as a function of the height
  let θ : ℝ → ℝ := fun r => ramp (Real.exp (-c)) (Real.exp c) (Real.exp r) / (2 * Real.pi)
  have hθ : Continuous θ := ((continuous_ramp _ _).comp Real.continuous_exp).div_const _
  have low : ∀ r, r ≤ -c → θ r = ((0 : ℤ) : ℝ) := fun r hr => by
    change ramp (Real.exp (-c)) (Real.exp c) (Real.exp r) / (2 * Real.pi) = ((0 : ℤ) : ℝ)
    rw [ramp_of_le hs (Real.exp_le_exp.2 hr), zero_div, Int.cast_zero]
  have high : ∀ r, c ≤ r → θ r = ((1 : ℤ) : ℝ) := fun r hr => by
    change ramp (Real.exp (-c)) (Real.exp c) (Real.exp r) / (2 * Real.pi) = ((1 : ℤ) : ℝ)
    rw [ramp_of_ge hs (Real.exp_le_exp.2 hr), div_self Real.two_pi_pos.ne', Int.cast_one]
  have form : ∀ x, |l.height x| < ε → restrictPunctured T hb (p x) =
      p (l.chart.symm ((l.chart x).1 + θ (l.height x), l.height x)) := by
    intro x hx
    have hx' : a x ∈ e.source := by
      rw [h1]
      exact ⟨x, hx, rfl⟩
    have e1 := turn_in_strip l.chart h1 h3 hx (ramp (Real.exp (-c)) (Real.exp c) ‖e (a x)‖)
    rw [← hTe _ hx', hn x hx] at e1
    exact Subtype.ext e1
  have out : ∀ y, y ∉ p '' {x | |l.height x| < ε} → restrictPunctured T hb y = y := by
    intro y hy
    refine Subtype.ext (hTo _ fun h => hy ?_)
    rw [h1] at h
    obtain ⟨x, hx, hxy⟩ := h
    exact ⟨x, hx, Subtype.ext hxy⟩
  have supp : T ∈ supportedIn ((fun x => (p x : Surface)) '' {x | |l.height x| ≤ c}) := by
    intro x hx
    refine hTs x fun h => hx ?_
    obtain ⟨hx1, hx2, hx3⟩ := h
    rw [h1] at hx1
    obtain ⟨y, hy, rfl⟩ := hx1
    rw [hn y hy, Real.exp_le_exp] at hx2 hx3
    exact ⟨y, abs_le.2 ⟨hx2, hx3⟩, rfl⟩
  obtain ⟨k, hk⟩ := exists_isTwistLift hp l hc hcε hd hθ low high form out
  exact ⟨T, hb, θ, k, hT, supp, hk⟩

end LochNessFiniteQuotients

end
