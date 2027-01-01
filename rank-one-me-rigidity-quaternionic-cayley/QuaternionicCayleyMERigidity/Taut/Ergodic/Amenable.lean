/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Ergodic.Average
public import QuaternionicCayleyMERigidity.Taut.Ergodic.Limit
public import QuaternionicCayleyMERigidity.Taut.Ergodic.Statement
public import QuaternionicCayleyMERigidity.Taut.Ergodic.Weights
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# The action on the boundary is amenable

The proof of `AmenabilityStatement`. Since `Γ₂` has a fundamental domain in `Ω`, there is a
measurable equivariant map `ζ : Ω → Z` (`exists_equivariant_map`). On `Γ₁` there are the
equivariant weights `w y` of `Taut.Ergodic.Weights`. For `(ω, b)` in `Ω × B` take a point `y` at
random on the ray to `b`, up to the time `n + 1`, then `γ` with the weights `w y`, and then the
point `ζ (γ⁻¹ ω)` of `Z`. This gives a measurable family of probability measures on `Z` for every
`n`. An element `g` maps the ray to `b` to a ray that becomes the ray to `g b`, so these families
are equivariant in the limit `n → ∞`. A limit exists by compactness (`Taut.Ergodic.Limit`).
-/

set_option autoImplicit false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Ergodic

/-- A group with a fundamental domain in `Ω` has an equivariant measurable map from `Ω` to every
space on which it acts. -/
theorem exists_equivariant_map {Γ Ω Z : Type*} [Group Γ] [Countable Γ] [MulAction Γ Ω]
    [MeasurableSpace Ω] [MeasurableConstSMul Γ Ω] {m : Measure Ω} [SMulInvariantMeasure Γ Ω m]
    {Y : Set Ω} (hY : IsFundamentalDomain Γ Y m) [MulAction Γ Z] [MeasurableSpace Z]
    [Nonempty Z] :
    ∃ ζ : Ω → Z, Measurable ζ ∧ ∀ᵐ ω ∂m, ∀ h : Γ, ζ (h • ω) = h • ζ ω := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  obtain ⟨Y₀, -, hY₀, hYY₀⟩ := hY.nullMeasurableSet.exists_measurable_subset_ae_eq
  -- the points whose orbit meets the domain at most once
  let P : Set Ω := {ω | ∀ h h' : Γ, h • ω ∈ Y₀ → h' • ω ∈ Y₀ → h = h'}
  have hmem : ∀ h : Γ, MeasurableSet {ω : Ω | h • ω ∈ Y₀} := fun h ↦ measurable_const_smul h hY₀
  have hP : MeasurableSet P := by
    have h1 : P = ⋂ h : Γ, ⋂ h' : Γ, {ω | h • ω ∈ Y₀ → h' • ω ∈ Y₀ → h = h'} := by
      ext ω
      simp only [P, mem_ofPred_eq, mem_iInter]
    rw [h1]
    refine MeasurableSet.iInter fun h ↦ MeasurableSet.iInter fun h' ↦ ?_
    by_cases e : h = h'
    · have h2 : {ω : Ω | h • ω ∈ Y₀ → h' • ω ∈ Y₀ → h = h'} = univ :=
        eq_univ_of_forall fun ω _ _ ↦ e
      rw [h2]
      exact MeasurableSet.univ
    · have h2 : {ω : Ω | h • ω ∈ Y₀ → h' • ω ∈ Y₀ → h = h'} =
          ({ω | h • ω ∈ Y₀} ∩ {ω | h' • ω ∈ Y₀})ᶜ := by
        ext ω
        exact ⟨fun h3 h4 ↦ e (h3 h4.1 h4.2), fun h3 h4 h5 ↦ (h3 ⟨h4, h5⟩).elim⟩
      rw [h2]
      exact ((hmem h).inter (hmem h')).compl
  obtain ⟨ζ, hζ, hζt⟩ := exists_measurable_piecewise (fun h : Γ ↦ {ω : Ω | h • ω ∈ Y₀} ∩ P)
    (fun h ↦ (hmem h).inter hP) (fun (h : Γ) (_ : Ω) ↦ h⁻¹ • z₀) (fun _ ↦ measurable_const)
    fun h h' hne ω hω ↦ absurd (hω.1.2 h h' hω.1.1 hω.2.1) hne
  refine ⟨ζ, hζ, ?_⟩
  have h1 : ∀ᵐ ω ∂m, ∀ h : Γ, h • ω ∈ Y₀ ↔ h • ω ∈ Y := ae_all_iff.2 fun h ↦
    (measurePreserving_smul h m).quasiMeasurePreserving.ae (p := fun ω ↦ (ω ∈ Y₀ ↔ ω ∈ Y))
      (eventuallyEqSet_iff.1 hYY₀)
  have h2 : ∀ᵐ ω ∂m, ∀ h h' : Γ, h • ω ∈ Y → h' • ω ∈ Y → h = h' := by
    refine ae_all_iff.2 fun h ↦ ae_all_iff.2 fun h' ↦ ?_
    by_cases e : h = h'
    · exact Eventually.of_forall fun _ _ _ ↦ e
    · have h3 : m (h⁻¹ • Y ∩ h'⁻¹ • Y) = 0 := hY.aedisjoint fun e' ↦ e (inv_injective e')
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω hh hh'
      exact (hω ⟨mem_smul_set_iff_inv_smul_mem.2 (by rwa [inv_inv]),
        mem_smul_set_iff_inv_smul_mem.2 (by rwa [inv_inv])⟩).elim
  filter_upwards [h1, h2, hY.ae_covers] with ω h1 h2 h3 k
  obtain ⟨h, hh⟩ := h3
  have hωP : ∀ h h' : Γ, h • ω ∈ Y₀ → h' • ω ∈ Y₀ → h = h' := fun h h' hh hh' ↦
    h2 h h' ((h1 h).1 hh) ((h1 h').1 hh')
  have hkP : ∀ h h' : Γ, h • k • ω ∈ Y₀ → h' • k • ω ∈ Y₀ → h = h' := fun h h' hh hh' ↦ by
    rw [smul_smul] at hh hh'
    exact mul_right_cancel (hωP _ _ hh hh')
  have h4 : ζ ω = h⁻¹ • z₀ := hζt h ⟨(h1 h).2 hh, hωP⟩
  have h6 : (h * k⁻¹) • k • ω ∈ Y₀ := by
    rw [smul_smul, inv_mul_cancel_right]
    exact (h1 h).2 hh
  have h5 : ζ (k • ω) = (h * k⁻¹)⁻¹ • z₀ := hζt (h * k⁻¹) ⟨h6, hkP⟩
  rw [h4, h5, mul_inv_rev, inv_inv, mul_smul]

/-- The image of a Markov kernel under a map that depends on the parameter. -/
theorem exists_kernel_map {X A Z : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace Z] (κ : Kernel X A) [IsMarkovKernel κ] {f : X × A → Z} (hf : Measurable f) :
    ∃ κ' : Kernel X Z, IsMarkovKernel κ' ∧ ∀ x, κ' x = (κ x).map fun a ↦ f (x, a) := by
  have h1 : ∀ x, Measurable fun a ↦ f (x, a) := fun x ↦ hf.comp measurable_prodMk_left
  have h2 : Measurable fun x ↦ (κ x).map fun a ↦ f (x, a) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h3 : (fun x ↦ ((κ x).map fun a ↦ f (x, a)) s) = fun x ↦ κ x (Prod.mk x ⁻¹' (f ⁻¹' s)) :=
      funext fun x ↦ Measure.map_apply (h1 x) hs
    rw [h3]
    exact Kernel.measurable_kernel_prodMk_left (hf hs)
  exact ⟨⟨_, h2⟩, ⟨fun x ↦
    inferInstanceAs (IsProbabilityMeasure ((κ x).map fun a ↦ f (x, a)))⟩, fun _ ↦ rfl⟩

/-- The average of the weights along the ray to `b`, up to the time `n + 1`. -/
theorem exists_average {Γ H B : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [DiscreteMeasurableSpace Γ] [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [MulAction Γ H] [MulAction Γ B]
    (R : Rays Γ H B) (w : Kernel H Γ) [IsMarkovKernel w] (n : ℕ) :
    ∃ l : Kernel B Γ, IsMarkovKernel l ∧ ∀ (φ : Γ → ℝ) (C : ℝ), (∀ γ, |φ γ| ≤ C) → ∀ b,
      ∫ γ, φ γ ∂l b = ∫ r, ∫ γ, φ γ ∂w (R.ray b ((n + 1) * r)) ∂unif := by
  have hf : Measurable fun x : B × ℝ ↦ R.ray x.1 ((n + 1) * x.2) :=
    (R.continuous_ray.comp (continuous_fst.prodMk
      (continuous_const.mul continuous_snd))).measurable
  obtain ⟨ρ, hρ, hρeq⟩ := exists_kernel_map (Kernel.const B unif) hf
  refine ⟨w ∘ₖ ρ, inferInstance, fun φ C hC b ↦ ?_⟩
  have h1 : Integrable φ ((w ∘ₖ ρ) b) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C (Eventually.of_forall hC)
  have h2 : Measurable fun r : ℝ ↦ R.ray b ((n + 1) * r) := hf.comp measurable_prodMk_left
  have h3 : ρ b = unif.map fun r : ℝ ↦ R.ray b ((n + 1) * r) := hρeq b
  have h4 : StronglyMeasurable fun y : H ↦ ∫ γ, φ γ ∂w y :=
    StronglyMeasurable.integral_kernel Measurable.of_discrete.stronglyMeasurable
  rw [Kernel.integral_comp h1, h3]
  exact integral_map h2.aemeasurable h4.aestronglyMeasurable

/-- **The action on the boundary is amenable.** -/
theorem amenabilityStatement : AmenabilityStatement := by
  intro H B Z Ω Γ₁ Γ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K m _ _ _ Y
    ν _ R hK hcov hY hν
  letI : MeasurableSpace Γ₁ := ⊤
  have : DiscreteMeasurableSpace Γ₁ := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  letI : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  obtain ⟨w, L, hw, hLip, hwinv⟩ := exists_weights (Γ := Γ₁) hK hcov
  obtain ⟨ζ, hζ, hζeq⟩ := exists_equivariant_map (Z := Z) hY
  by_cases h0 : m.prod ν = 0
  · obtain ⟨z⟩ := ‹Nonempty Z›
    refine ⟨Kernel.const _ (Measure.dirac z), inferInstance, fun g h ↦ ?_⟩
    rw [h0, ae_zero]
    exact eventually_bot
  have : NeZero (m.prod ν) := ⟨h0⟩
  -- the families of measures before the limit
  choose l hl hleq using fun n : ℕ ↦ exists_average R w n
  have hfm : Measurable fun x : (Ω × B) × Γ₁ ↦ ζ (x.2⁻¹ • x.1.1) :=
    measurable_from_prod_countable_left fun γ ↦
      hζ.comp ((measurable_const_smul γ⁻¹).comp measurable_fst)
  choose κ hκ hκeq using fun n : ℕ ↦
    exists_kernel_map ((l n).comap (Prod.snd : Ω × B → B) measurable_snd) hfm
  have hκint : ∀ F : Z → ℝ, Continuous F → ∀ (n : ℕ) (x : Ω × B),
      ∫ z, F z ∂κ n x = ∫ γ, F (ζ (γ⁻¹ • x.1)) ∂l n x.2 := fun F hF n x ↦ by
    rw [hκeq n x]
    exact integral_map Measurable.of_discrete.aemeasurable hF.aestronglyMeasurable
  let η : Measure (Ω × B) := (m.prod ν).toFinite
  have hηae : ae η = ae (m.prod ν) := ae_toFinite
  obtain ⟨P, hP, hPlim⟩ := exists_limit_kernel η κ
  refine ⟨P, hP, fun g h ↦ ?_⟩
  -- the action of `(g, h)` on `Ω × B`
  have hgB : ∀ g : Γ₁, Measurable fun b : B ↦ g • b := fun g ↦ (continuous_const_smul g).measurable
  let S : Ω × B ≃ᵐ Ω × B :=
    { toFun := fun x ↦ (g • h • x.1, g • x.2)
      invFun := fun x ↦ (h⁻¹ • g⁻¹ • x.1, g⁻¹ • x.2)
      left_inv := fun x ↦ by simp only [inv_smul_smul]
      right_inv := fun x ↦ by simp only [smul_inv_smul]
      measurable_toFun := ((measurable_const_smul g).comp
        ((measurable_const_smul h).comp measurable_fst)).prodMk ((hgB g).comp measurable_snd)
      measurable_invFun := ((measurable_const_smul h⁻¹).comp
        ((measurable_const_smul g⁻¹).comp measurable_fst)).prodMk ((hgB g⁻¹).comp measurable_snd) }
  have hSq : QuasiMeasurePreserving S (m.prod ν) (m.prod ν) :=
    QuasiMeasurePreserving.prodMap ((measurePreserving_smul g m).comp
      (measurePreserving_smul h m)).quasiMeasurePreserving (hν g)
  have hSac : Measure.map S η ≪ η := (hSq.mono (toFinite_absolutelyContinuous (m.prod ν))
    (absolutelyContinuous_toFinite (m.prod ν))).absolutelyContinuous
  -- equivariance in the limit
  have hconv : ∀ c : C(Z, ℝ), ∀ᵐ y ∂η,
      Tendsto (fun n ↦ (∫ z, c z ∂κ n (S y)) - ∫ z, c (h • z) ∂κ n y) atTop (𝓝 0) := by
    intro c
    rw [hηae]
    have h2 : ∀ᵐ ω ∂m, ∀ γ : Γ₁, ζ (h • γ⁻¹ • ω) = h • ζ (γ⁻¹ • ω) := ae_all_iff.2 fun γ ↦
      (measurePreserving_smul γ⁻¹ m).quasiMeasurePreserving.ae
        (p := fun ω ↦ ζ (h • ω) = h • ζ ω) (hζeq.mono fun ω hω ↦ hω h)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2] with y hy
    let φ : Γ₁ → ℝ := fun γ ↦ c (ζ (γ⁻¹ • g • h • y.1))
    have hφ : ∀ γ, |φ γ| ≤ ‖c‖ := fun γ ↦ c.norm_coe_le_norm _
    have hφ' : ∀ γ, φ (g * γ) = c (h • ζ (γ⁻¹ • y.1)) := fun γ ↦ by
      have h3 : (g * γ)⁻¹ • g • h • y.1 = h • γ⁻¹ • y.1 := by
        rw [mul_inv_rev, mul_smul, inv_smul_smul]
        exact smul_comm γ⁻¹ h y.1
      change c (ζ ((g * γ)⁻¹ • g • h • y.1)) = _
      rw [h3, hy γ]
    have hLw : LipschitzWith (L * ‖c‖).toNNReal fun x : H ↦ ∫ γ, φ γ ∂w x :=
      LipschitzWith.of_dist_le_mul fun x x' ↦ (hLip φ ‖c‖ hφ x x').trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
    have hb : ∀ x : H, |∫ γ, φ γ ∂w x| ≤ ‖c‖ := fun x ↦ by
      have h3 := norm_integral_le_of_norm_le_const (μ := w x) (f := φ) (C := ‖c‖)
        (Eventually.of_forall hφ)
      rwa [probReal_univ, mul_one] at h3
    have hray : ∀ b : B, Continuous (R.ray b) := fun b ↦
      R.continuous_ray.comp (continuous_const.prodMk continuous_id)
    let u : ℝ → ℝ := fun t ↦ ∫ γ, φ γ ∂w (g • R.ray y.2 t)
    let v : ℝ → ℝ := fun t ↦ ∫ γ, φ γ ∂w (R.ray (g • y.2) t)
    have hu : Continuous u := hLw.continuous.comp ((continuous_const_smul g).comp (hray y.2))
    have hv : Continuous v := hLw.continuous.comp (hray (g • y.2))
    have h4 : ∀ n : ℕ, ∫ z, c z ∂κ n (S y) = ∫ r, v ((n + 1) * r) ∂unif := fun n ↦
      (hκint c c.continuous n (S y)).trans (hleq n φ ‖c‖ hφ (g • y.2))
    have h5 : ∀ n : ℕ, ∫ z, c (h • z) ∂κ n y = ∫ r, u ((n + 1) * r) ∂unif := fun n ↦ by
      calc ∫ z, c (h • z) ∂κ n y = ∫ γ, c (h • ζ (γ⁻¹ • y.1)) ∂l n y.2 :=
            hκint (fun z ↦ c (h • z)) (c.continuous.comp (continuous_const_smul h)) n y
        _ = ∫ γ, φ (g * γ) ∂l n y.2 :=
            integral_congr_ae (Eventually.of_forall fun γ ↦ (hφ' γ).symm)
        _ = ∫ r, ∫ γ, φ (g * γ) ∂w (R.ray y.2 ((n + 1) * r)) ∂unif :=
            hleq n (fun γ ↦ φ (g * γ)) ‖c‖ (fun γ ↦ hφ (g * γ)) y.2
        _ = ∫ r, u ((n + 1) * r) ∂unif :=
            integral_congr_ae (Eventually.of_forall fun r ↦ (hwinv φ ‖c‖ hφ g _).symm)
    obtain ⟨s, hs⟩ := R.asymptotic g y.2
    have h6 : Tendsto (fun t ↦ u t - v (t + s)) atTop (𝓝 0) := by
      have h7 := hs.const_mul (L * ‖c‖)
      rw [mul_zero] at h7
      exact squeeze_zero_norm (fun t ↦ hLip φ ‖c‖ hφ _ _) h7
    have h8 := (tendsto_average_sub hu hv (fun t ↦ hb _) (fun t ↦ hb _) h6).neg
    rw [neg_zero] at h8
    refine h8.congr fun n ↦ ?_
    rw [h4 n, h5 n, neg_sub]
  have h1 := ae_map_eq_of_limit hPlim S hSac (continuous_const_smul h) hconv
  rw [hηae] at h1
  exact h1

end QuaternionicCayleyMERigidity.Lib.Taut.Ergodic
