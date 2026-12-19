/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Average
public import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The common part of two translates of a density

For a continuous density `p ≥ 0` with compact support on a group, `overlap μ p x` is the mass that
`p` and its translate by `x` have in common. If `p` is positive at 1 and on a compact set `K`, this
is at least a positive number for all `x` in `K` (`exists_overlap_le`).
-/

@[expose] public section

open MeasureTheory Topology

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

universe w

variable {G : Type w} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] {p : G → ℝ}

/-! ### The common part of two translates of a density -/

/-- The mass that `p` and its translate by `x` have in common. -/
def overlap (μ : Measure G) (p : G → ℝ) (x : G) : ℝ := ∫ k, min (p k) (p (x⁻¹ * k)) ∂μ

theorem min_eq_zero (h0 : ∀ g, 0 ≤ p g) (x k : G) (h : p k = 0) :
    min (p k) (p (x⁻¹ * k)) = 0 := by
  rw [h]
  exact min_eq_left (h0 _)

theorem continuous_overlap (hp : Continuous p) (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g) :
    Continuous (overlap μ p) := by
  have h1 : Continuous (Function.uncurry fun x k : G => min (p k) (p (x⁻¹ * k))) :=
    (hp.comp continuous_snd).min (hp.comp (continuous_fst.inv.mul continuous_snd))
  have h2 := continuous_parametric_integral_of_continuous (μ := μ) h1 hc.isCompact
  refine h2.congr fun x => setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk => ?_
  exact min_eq_zero h0 x k (image_eq_zero_of_notMem_tsupport hk)

theorem hasCompactSupport_min (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g) (x : G) :
    HasCompactSupport fun k => min (p k) (p (x⁻¹ * k)) :=
  hc.mono fun k hk h => hk (min_eq_zero h0 x k h)

theorem continuous_min (hp : Continuous p) (x : G) :
    Continuous fun k => min (p k) (p (x⁻¹ * k)) :=
  hp.min (hp.comp (continuous_const_mul x⁻¹))

theorem overlap_pos (hp : Continuous p) (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g)
    (h1 : 0 < p 1) {x : G} (hx : 0 < p x) : 0 < overlap μ p x := by
  refine (continuous_min hp x).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_min hc h0 x) (fun k => le_min (h0 _) (h0 _)) (x := x) ?_
  rw [inv_mul_cancel]
  exact (lt_min hx h1).ne'

theorem exists_overlap_le (hp : Continuous p) (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g)
    (h1 : 0 < p 1) {K : Set G} (hK : IsCompact K) (hx : ∀ x ∈ K, 0 < p x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, a ≤ overlap μ p x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn hne (continuous_overlap (μ := μ) hp hc h0).continuousOn
  exact ⟨overlap μ p x, overlap_pos hp hc h0 h1 (hx x hxK), fun y hy => hmin hy⟩

theorem integrable_weight (hp : Continuous p) (hc : HasCompactSupport p) {θ : G → ℝ}
    (hθ : Continuous θ) : Integrable (fun k => p k * θ k) μ :=
  (hp.mul hθ).integrable_of_hasCompactSupport hc.mul_right

end HyperbolicLatticeCouplings.Lib.Taut.Lr
