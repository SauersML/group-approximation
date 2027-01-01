/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Jacobian
public import QuaternionicCayleyMERigidity.Taut.Minors.LemmaTwo

set_option autoImplicit false

/-!
# The minors of the derivative of a natural map

The mean of the Hessians and the quadratic form of a probability measure with small atoms satisfy
the hypotheses of Lemma 2 (`barycentrePair`). So the minors of order at least 3 of the derivative of
a natural map are bounded by a constant that does not depend on the map or the point
(`minorBound`). Bounds of this kind are due to G. Besson, G. Courtois and S. Gallot, *Lemme de
Schwarz réel et applications géométriques*, Acta Math. 183 (1999), 145-169.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

theorem second_isPositive (μ : Measure (Boundary V)) [IsFiniteMeasure μ] :
    (second μ).IsPositive :=
  (ContinuousLinearMap.isPositive_iff _).2 ⟨fun v u => second_symm μ v u, second_nonneg μ⟩

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem nontrivial_of_measure (μ : Measure (Boundary V)) [IsProbabilityMeasure μ] :
    Nontrivial V := by
  obtain ⟨ξ⟩ : Nonempty (Boundary V) := nonempty_of_isProbabilityMeasure μ
  refine ⟨(ξ : V), 0, fun h => ?_⟩
  have h1 := norm_bd ξ
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem norm_second_lt_one {μ : Measure (Boundary V)} [IsProbabilityMeasure μ]
    (hμ : SmallAtoms μ) : ‖second μ‖ < 1 := by
  haveI := nontrivial_of_measure μ
  obtain ⟨u, hu, hu'⟩ := exists_inner_eq_norm (second_isPositive μ)
  have h0 : u ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hu
    exact zero_ne_one hu
  have h1 := second_lt hμ h0
  rwa [hu', hu, one_pow] at h1

namespace Lines

/-- The two quadratic forms of a probability measure whose atoms are smaller than 1/2. -/
theorem barycentrePair (L : Lines V) {μ : Measure (Boundary V)} [IsProbabilityMeasure μ]
    (hμ : SmallAtoms μ) : BarycentrePair (second μ) (L.hess μ) where
  pos := second_isPositive μ
  trace_le := (trace_second μ).le
  lt_one := norm_second_lt_one hμ
  le x := by
    have i1 : Integrable (fun ξ : Boundary V => ⟪(ξ : V), x⟫ * ⟪(ξ : V), x⟫) μ :=
      integrable_of_continuous (by fun_prop) μ
    have i2 : Integrable (fun ξ : Boundary V => ⟪L.proj ξ x, x⟫) μ :=
      integrable_of_continuous
        ((L.continuous_proj.clm_apply continuous_const).inner continuous_const) μ
    have h1 : ‖x‖ ^ 2 - ⟪second μ x, x⟫ =
        ∫ ξ : Boundary V, (⟪x, x⟫ - ⟪(ξ : V), x⟫ * ⟪(ξ : V), x⟫) ∂μ := by
      rw [integral_sub (integrable_const _) i1, integral_const, probReal_univ, one_smul,
        inner_second, real_inner_self_eq_norm_sq]
    rw [h1, inner_hess]
    refine integral_mono ((integrable_const _).sub i1)
      (((integrable_const _).sub (i1.const_mul 2)).add i2) fun ξ => ?_
    have h2 := L.inner_sq_le_norm_proj_sq ξ x
    simp only [L.inner_proj_self]
    nlinarith

variable {L : Lines V}

theorem minorBound (hL : L.Homogeneous) : L.MinorBound := by
  intro ν h Φ hν hΦ y hy g k hg hk j hj
  haveI := hν.prob
  have hΨ := hΦ.conj hν g k
  haveI : IsProbabilityMeasure (ν.map (k.bd ∘ Φ ∘ g.bd.symm)) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.measurable.aemeasurable).2 inferInstance
  have hs : SmallAtoms (ν.map (k.bd ∘ Φ ∘ g.bd.symm)) :=
    SmallAtoms.of_noAtoms (IsProbabilityMeasure.ne_zero _)
      (hΨ.map_singleton Measure.AbsolutelyContinuous.rfl)
  haveI := nontrivial_of_measure ν
  have hp := L.barycentrePair hs
  set H : V →L[ℝ] V := second (ν.map (k.bd ∘ Φ ∘ g.bd.symm)) with hH
  have hN : (1 : ℝ) ≤ Module.finrank ℝ V := Nat.one_le_cast.2 Module.finrank_pos
  have h1 := lemmaTwoForDerivatives V V H _
    (L.hess (ν.map (k.bd ∘ Φ ∘ g.bd.symm)) ∘L L.naturalDeriv ν h Φ g k) (L.naturalDeriv ν h Φ g k)
    h hp hν.pos.le (fun v u => ?_) rfl j (by omega)
  · refine h1.trans ?_
    have h2 : (1 - ‖H‖) ^ (((j : ℝ) - 3) / 2) ≤ 1 := by
      have h3 : (3 : ℝ) ≤ j := by exact_mod_cast hj
      exact Real.rpow_le_one (sub_nonneg.2 hp.lt_one.le) (sub_le_self _ (norm_nonneg _))
        (by linarith)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h2)
      (pow_nonneg hν.pos.le j)
  · refine (naturalDeriv_sq_le hL hν hΦ hy hg hk v u).trans ?_
    have h2 : ‖v‖ ^ 2 / Module.finrank ℝ V ≤ ‖v‖ ^ 2 := div_le_self (sq_nonneg _) hN
    calc h ^ 2 * (⟪H u, u⟫ * (‖v‖ ^ 2 / Module.finrank ℝ V))
        ≤ h ^ 2 * (⟪H u, u⟫ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (second_nonneg _ u))
            (sq_nonneg _)
      _ = h ^ 2 * ‖v‖ ^ 2 * ⟪H u, u⟫ := by ring

end Lines

end QuaternionicCayleyMERigidity.Lib.Taut.Bary
