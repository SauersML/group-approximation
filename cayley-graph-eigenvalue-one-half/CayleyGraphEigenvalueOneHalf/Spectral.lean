/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The spectral measure of a bounded self-adjoint operator at a unit vector

Let `A` be a bounded self-adjoint operator on a complex Hilbert space and `e` a unit vector.
There is a Borel probability measure `μ` on `ℝ` with `⟨e, (A - z)⁻¹ e⟩ = ∫ (t - z)⁻¹ dμ(t)` for
all `z` that are not real. If `A ξ = x ξ` and `ξ` is not orthogonal to `e`, then `μ {x} ≠ 0`.

The measure comes from the continuous functional calculus `f ↦ f(A)` on the spectrum and the
theorem of Riesz, Markov and Kakutani for the functional `f ↦ ⟨e, f(A) e⟩`.
-/

@[expose] public section

set_option autoImplicit false

namespace CayleyGraphEigenvalueOneHalf

open MeasureTheory Filter Topology
open scoped InnerProductSpace CompactlySupported

noncomputable section

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma op_add (S T : E →L[ℂ] E) (x : E) : (S + T) x = S x + T x := rfl

lemma op_sub (S T : E →L[ℂ] E) (x : E) : (S - T) x = S x - T x := rfl

lemma op_mul (S T : E →L[ℂ] E) (x : E) : (S * T) x = S (T x) := rfl

lemma op_one (x : E) : (1 : E →L[ℂ] E) x = x := rfl

lemma op_smul (c : ℂ) (T : E →L[ℂ] E) (x : E) : (c • T) x = c • T x := rfl

lemma op_sum {ι : Type*} (s : Finset ι) (T : ι → E →L[ℂ] E) (x : E) :
    (∑ i ∈ s, T i) x = ∑ i ∈ s, T i x := by
  let φ : (E →L[ℂ] E) →+ E :=
    { toFun := fun T => T x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum φ T s

end Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : E →L[ℂ] E}

lemma inner_cfcHom (hA : IsSelfAdjoint A) (f : C(spectrum ℝ A, ℝ)) (u v : E) :
    ⟪u, cfcHom hA f v⟫_ℂ = ⟪cfcHom hA f u, v⟫_ℂ := by
  have h : IsSelfAdjoint (cfcHom hA f) := cfcHom_predicate hA f
  exact (h.isSymmetric u v).symm

lemma inner_cfcHom_self (hA : IsSelfAdjoint A) (f : C(spectrum ℝ A, ℝ)) (e : E) :
    (((⟪e, cfcHom hA f e⟫_ℂ).re : ℝ) : ℂ) = ⟪e, cfcHom hA f e⟫_ℂ := by
  rw [← Complex.conj_eq_iff_re, inner_conj_symm, inner_cfcHom]

lemma inner_cfcHom_mul_self (hA : IsSelfAdjoint A) (f : C(spectrum ℝ A, ℝ)) (e : E) :
    (⟪e, cfcHom hA (f * f) e⟫_ℂ).re = ‖cfcHom hA f e‖ ^ 2 := by
  rw [map_mul, op_mul, inner_cfcHom]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The functional `f ↦ ⟨e, f(A) e⟩`. -/
def vectorState (hA : IsSelfAdjoint A) (e : E) : C(spectrum ℝ A, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪e, cfcHom hA f e⟫_ℂ).re
  map_add' f g := by
    rw [map_add, op_add, inner_add_right, Complex.add_re]
  map_smul' r f := by
    have h : cfcHom hA (r • f) e = (r : ℂ) • cfcHom hA f e := by
      rw [map_smul]
      rfl
    rw [h, inner_smul_right, Complex.re_ofReal_mul]
    rfl

lemma vectorState_nonneg (hA : IsSelfAdjoint A) (e : E) (f : C(spectrum ℝ A, ℝ))
    (hf : ∀ t, 0 ≤ f t) : 0 ≤ vectorState hA e f := by
  obtain ⟨g, hg⟩ : ∃ g : C(spectrum ℝ A, ℝ), g * g = f :=
    ⟨⟨fun t => √(f t), f.continuous.sqrt⟩, ContinuousMap.ext fun t => Real.mul_self_sqrt (hf t)⟩
  change 0 ≤ (⟪e, cfcHom hA f e⟫_ℂ).re
  rw [← hg, inner_cfcHom_mul_self]
  exact sq_nonneg _

/-- The measure on the spectrum. -/
lemma exists_measure_spectrum (hA : IsSelfAdjoint A) {e : E} (he : ‖e‖ = 1) :
    ∃ μ : Measure (spectrum ℝ A), IsProbabilityMeasure μ ∧
      ∀ f : C(spectrum ℝ A, ℝ), ∫ t, f t ∂μ = (⟪e, cfcHom hA f e⟫_ℂ).re := by
  haveI : CompactSpace (spectrum ℝ A) :=
    isCompact_iff_compactSpace.1 (ContinuousFunctionalCalculus.isCompact_spectrum A)
  let Λ₀ : C_c(spectrum ℝ A, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => vectorState hA e f.toContinuousMap
      map_add' := fun f g => (vectorState hA e).map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun r f => (vectorState hA e).map_smul r f.toContinuousMap }
  let Λ : C_c(spectrum ℝ A, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ Λ₀ fun f hf => vectorState_nonneg hA e _ fun t => hf t
  have hΛ : ∀ f : C(spectrum ℝ A, ℝ),
      ∫ t, f t ∂(RealRMK.rieszMeasure Λ) = (⟪e, cfcHom hA f e⟫_ℂ).re := fun f =>
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv f)
  haveI : IsFiniteMeasure (RealRMK.rieszMeasure Λ) := inferInstance
  refine ⟨RealRMK.rieszMeasure Λ, ⟨?_⟩, hΛ⟩
  have h1 := hΛ 1
  rw [map_one, op_one] at h1
  have h2 : (⟪e, e⟫_ℂ).re = ‖e‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) e
  rw [h2, he, one_pow] at h1
  have h3 : (RealRMK.rieszMeasure Λ).real Set.univ = 1 := by
    rw [← h1]
    simp
  exact (ENNReal.toReal_eq_one_iff _).1 h3

/-- The coordinate on the spectrum. -/
def coord (A : E →L[ℂ] E) : C(spectrum ℝ A, ℝ) :=
  (ContinuousMap.id ℝ).restrict (spectrum ℝ A)

lemma cfcHom_coord (hA : IsSelfAdjoint A) : cfcHom hA (coord A) = A := cfcHom_id hA

/-- The resolvent at `x + y i`, applied to `e`. -/
lemma resolvent_eq (hA : IsSelfAdjoint A) (e : E) {x y : ℝ} (p q : C(spectrum ℝ A, ℝ))
    (h1 : coord A * p = x • p + 1 - y • q) (h2 : coord A * q = x • q + y • p) :
    A (cfcHom hA p e + Complex.I • cfcHom hA q e) -
      ((x : ℂ) + y * Complex.I) • (cfcHom hA p e + Complex.I • cfcHom hA q e) = e := by
  have hP : A (cfcHom hA p e) =
      (x : ℂ) • cfcHom hA p e + e - (y : ℂ) • cfcHom hA q e := by
    have h := congrArg (fun T => cfcHom hA T e) h1
    simp only [map_mul, map_sub, map_add, map_smul, map_one, cfcHom_coord] at h
    exact h
  have hQ : A (cfcHom hA q e) = (x : ℂ) • cfcHom hA q e + (y : ℂ) • cfcHom hA p e := by
    have h := congrArg (fun T => cfcHom hA T e) h2
    simp only [map_mul, map_add, map_smul, cfcHom_coord] at h
    exact h
  have h5 : ((x : ℂ) + y * Complex.I) • Complex.I • cfcHom hA q e =
      ((x : ℂ) * Complex.I) • cfcHom hA q e - (y : ℂ) • cfcHom hA q e := by
    rw [smul_smul, add_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, add_smul, neg_smul,
      sub_eq_add_neg]
  rw [smul_add, h5, map_add, map_smul, hP, hQ]
  module

/-- **The spectral measure.** -/
theorem exists_spectral_measure (hA : IsSelfAdjoint A) {e : E} (he : ‖e‖ = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ z : ℂ, z.im ≠ 0 → ∃ g : E, A g - z • g = e ∧ ⟪e, g⟫_ℂ = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂μ) ∧
      ∀ (x : ℝ) (ξ : E), A ξ = (x : ℂ) • ξ → ⟪ξ, e⟫_ℂ ≠ 0 → μ {x} ≠ 0 := by
  haveI : CompactSpace (spectrum ℝ A) :=
    isCompact_iff_compactSpace.1 (ContinuousFunctionalCalculus.isCompact_spectrum A)
  obtain ⟨μ, hμ, hint⟩ := exists_measure_spectrum hA he
  have hval : Measurable (Subtype.val : spectrum ℝ A → ℝ) := measurable_subtype_coe
  refine ⟨μ.map Subtype.val, (Measure.isProbabilityMeasure_map_iff hval.aemeasurable).2 hμ, ?_, ?_⟩
  · -- the resolvent
    intro z hz
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = z.re := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = z.im := ⟨_, rfl⟩
    have hzxy : z = (x : ℂ) + y * Complex.I := by rw [hx, hy, Complex.re_add_im]
    have hy0 : y ≠ 0 := by rwa [hy]
    have hd : ∀ t : ℝ, (t - x) ^ 2 + y ^ 2 ≠ 0 := fun t => by positivity
    let p : C(spectrum ℝ A, ℝ) := ⟨fun t => ((t : ℝ) - x) / (((t : ℝ) - x) ^ 2 + y ^ 2),
      Continuous.div (by fun_prop) (by fun_prop) fun t => hd t⟩
    let q : C(spectrum ℝ A, ℝ) := ⟨fun t => y / (((t : ℝ) - x) ^ 2 + y ^ 2),
      Continuous.div (by fun_prop) (by fun_prop) fun t => hd t⟩
    have h1 : ∀ t : spectrum ℝ A, (t : ℝ) * p t = x * p t + 1 - y * q t := fun t => by
      have := hd t
      change (t : ℝ) * (((t : ℝ) - x) / (((t : ℝ) - x) ^ 2 + y ^ 2)) =
        x * (((t : ℝ) - x) / (((t : ℝ) - x) ^ 2 + y ^ 2)) + 1 -
          y * (y / (((t : ℝ) - x) ^ 2 + y ^ 2))
      field_simp
      ring
    have h2 : ∀ t : spectrum ℝ A, (t : ℝ) * q t = x * q t + y * p t := fun t => by
      have := hd t
      change (t : ℝ) * (y / (((t : ℝ) - x) ^ 2 + y ^ 2)) =
        x * (y / (((t : ℝ) - x) ^ 2 + y ^ 2)) +
          y * (((t : ℝ) - x) / (((t : ℝ) - x) ^ 2 + y ^ 2))
      field_simp
      ring
    refine ⟨cfcHom hA p e + Complex.I • cfcHom hA q e, ?_, ?_⟩
    · rw [hzxy]
      exact resolvent_eq hA e p q (ContinuousMap.ext h1) (ContinuousMap.ext h2)
    · have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h => hz (by
        have := congrArg Complex.im h
        simpa using this)
      have hcont : Continuous fun t : ℝ => ((t : ℂ) - z)⁻¹ :=
        Continuous.inv₀ (by fun_prop) hne
      have hpt : ∀ t : spectrum ℝ A,
          (((t : ℝ) : ℂ) - z)⁻¹ = (p t : ℂ) + (q t : ℂ) * Complex.I := fun t => by
        have h1' : ((t : ℝ) : ℂ) * (p t : ℂ) = x * p t + 1 - y * q t := by exact_mod_cast h1 t
        have h2' : ((t : ℝ) : ℂ) * (q t : ℂ) = x * q t + y * p t := by exact_mod_cast h2 t
        refine inv_eq_of_mul_eq_one_right ?_
        rw [hzxy]
        linear_combination h1' + Complex.I * h2' - (y : ℂ) * q t * Complex.I_mul_I
      have hip : ∀ f : C(spectrum ℝ A, ℝ), Integrable (fun t => (f t : ℂ)) μ := fun f =>
        Continuous.integrable_of_hasCompactSupport (Complex.continuous_ofReal.comp f.continuous)
          (HasCompactSupport.of_compactSpace _)
      have hio : ∀ f : C(spectrum ℝ A, ℝ), ∫ t, (f t : ℂ) ∂μ = ((∫ t, f t ∂μ : ℝ) : ℂ) :=
        fun f => integral_ofReal (𝕜 := ℂ)
      rw [integral_map hval.aemeasurable hcont.aestronglyMeasurable, integral_congr_ae
        (Eventually.of_forall hpt), integral_add (hip p) ((hip q).mul_const _),
        integral_mul_const, hio, hio, hint, hint, inner_cfcHom_self,
        inner_cfcHom_self, inner_add_right, inner_smul_right, mul_comm Complex.I]
  · -- the atom
    intro x ξ hξ h0 hatom
    have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 fun h => h0 (by rw [h, inner_zero_left])
    have hd : ∀ (m : ℕ) (t : ℝ), 0 < 1 + (m : ℝ) * (t - x) ^ 2 := fun m t => by positivity
    let f : ℕ → C(spectrum ℝ A, ℝ) := fun m =>
      ⟨fun t => (1 + (m : ℝ) * ((t : ℝ) - x) ^ 2)⁻¹,
        Continuous.inv₀ (by fun_prop) fun t => (hd m t).ne'⟩
    have hf : ∀ m t, f m t = (1 + (m : ℝ) * ((t : ℝ) - x) ^ 2)⁻¹ := fun _ _ => rfl
    -- `f m` fixes the eigenvector
    have hfix : ∀ m, cfcHom hA (f m) ξ = ξ := fun m => by
      have h1 : f m * (1 + (m : ℝ) • ((coord A - x • 1) * (coord A - x • 1))) = 1 := by
        refine ContinuousMap.ext fun t => ?_
        change (1 + (m : ℝ) * ((t : ℝ) - x) ^ 2)⁻¹ *
          (1 + (m : ℝ) * (((t : ℝ) - x * 1) * ((t : ℝ) - x * 1))) = 1
        have := (hd m t).ne'
        rw [mul_one, ← pow_two]
        exact inv_mul_cancel₀ this
      have h2 : cfcHom hA (coord A - x • 1) ξ = 0 := by
        rw [map_sub, map_smul, map_one, cfcHom_coord, op_sub, hξ]
        exact sub_self _
      have h3 := congrArg (fun T => cfcHom hA T ξ) h1
      simp only [map_mul, map_add, map_smul, map_one] at h3
      have h4 : (cfcHom hA (f m)) (ξ + (m : ℝ) • cfcHom hA (coord A - x • 1)
          (cfcHom hA (coord A - x • 1) ξ)) = ξ := h3
      rwa [h2, map_zero, smul_zero, add_zero] at h4
    -- so the integrals of the squares stay above a positive number
    have hge : ∀ m, (‖⟪ξ, e⟫_ℂ‖ / ‖ξ‖) ^ 2 ≤ ∫ t, (f m * f m) t ∂μ := fun m => by
      rw [hint, inner_cfcHom_mul_self]
      have h1 : ‖⟪ξ, e⟫_ℂ‖ ≤ ‖ξ‖ * ‖cfcHom hA (f m) e‖ := by
        have h2 : ⟪ξ, e⟫_ℂ = ⟪ξ, cfcHom hA (f m) e⟫_ℂ := by rw [inner_cfcHom, hfix]
        rw [h2]
        exact norm_inner_le_norm _ _
      have h3 : ‖⟪ξ, e⟫_ℂ‖ / ‖ξ‖ ≤ ‖cfcHom hA (f m) e‖ := by
        rwa [div_le_iff₀ hξ0, mul_comm]
      gcongr
    -- but without an atom they tend to zero
    have hae : ∀ᵐ t : spectrum ℝ A ∂μ, (t : ℝ) ≠ x := by
      rw [Measure.map_apply hval (measurableSet_singleton x)] at hatom
      rw [ae_iff]
      convert hatom using 2
      ext t
      simp
    have hlim : Tendsto (fun m : ℕ => ∫ t, (f m * f m) t ∂μ) atTop (𝓝 (∫ _t, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun m => (f m * f m).continuous.aestronglyMeasurable) (integrable_const _)
        (fun m => Eventually.of_forall fun t => ?_) ?_
      · have h1 : f m t ≤ 1 := by
          rw [hf]
          exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
        have h2 : 0 ≤ f m t := by
          rw [hf]
          exact (inv_pos.2 (hd m t)).le
        change ‖f m t * f m t‖ ≤ 1
        rw [Real.norm_of_nonneg (mul_nonneg h2 h2)]
        nlinarith
      · filter_upwards [hae] with t ht
        have h1 : (0 : ℝ) < ((t : ℝ) - x) ^ 2 := by
          have := sub_ne_zero.2 ht
          positivity
        have h2 : Tendsto (fun m : ℕ => f m t) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
            (tendsto_natCast_atTop_atTop.atTop_mul_const h1))
        have h3 := h2.mul h2
        rwa [mul_zero] at h3
    have h1 := ge_of_tendsto' hlim hge
    rw [integral_zero] at h1
    have h2 : 0 < (‖⟪ξ, e⟫_ℂ‖ / ‖ξ‖) ^ 2 := by
      have := norm_pos_iff.2 h0
      positivity
    linarith

end

end CayleyGraphEigenvalueOneHalf
