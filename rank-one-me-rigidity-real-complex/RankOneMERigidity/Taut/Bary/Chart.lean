/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Taut.Bary.Top
public import RankOneMERigidity.Taut.Bary.Minors
public import RankOneMERigidity.Taut.Bary.Mix
public import RankOneMERigidity.Taut.Deform.Statement
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

set_option autoImplicit false

/-!
# Barycentres in the chart of the whole Euclidean space

The map `y ↦ y / √(1 + |y|²)` is a chart of the ball. Here the theorems about barycentres in the
ball are carried to this chart and to orthonormal frames, in the form in which the deformation
uses them (`barycentre`, a term of `Deform.Barycentre`). The mathematics is in the files that are
imported.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace RankOneMERigidity.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The chart -/

/-- The chart: all of `V` is mapped onto the unit ball. -/
noncomputable def toBall (y : V) : V := (√(1 + ‖y‖ ^ 2))⁻¹ • y

/-- The inverse of the chart. -/
noncomputable def ofBall (y : V) : V := (√(1 - ‖y‖ ^ 2))⁻¹ • y

theorem toBall_mem (y : V) : toBall y ∈ ball (0 : V) 1 :=
  OpenPartialHomeomorph.univUnitBall.map_source (mem_univ y)

theorem ofBall_toBall (y : V) : ofBall (toBall y) = y :=
  OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ y)

theorem toBall_ofBall {y : V} (hy : y ∈ ball (0 : V) 1) : toBall (ofBall y) = y :=
  OpenPartialHomeomorph.univUnitBall.right_inv hy

theorem toBall_zero : toBall (0 : V) = 0 := smul_zero _

theorem contDiff_toBall : ContDiff ℝ 1 (toBall : V → V) :=
  OpenPartialHomeomorph.contDiff_univUnitBall

theorem contDiffOn_ofBall : ContDiffOn ℝ 1 (ofBall : V → V) (ball 0 1) :=
  OpenPartialHomeomorph.contDiffOn_univUnitBall_symm

theorem hasFDerivAt_toBall (y : V) : HasFDerivAt toBall (fderiv ℝ (toBall : V → V) y) y :=
  (contDiff_toBall.differentiable one_ne_zero y).hasFDerivAt

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem measurable_ofBall : Measurable (ofBall : V → V) :=
  (measurable_const.sub (measurable_norm.pow_const 2)).sqrt.inv.smul measurable_id

namespace Lines

/-- The trace of the mean of the Hessians. -/
theorem trace_hess (L : Lines V) {δ : ℝ}
    (htr : ∀ ξ : Boundary V, LinearMap.trace ℝ V (L.proj ξ : V →ₗ[ℝ] V) = δ)
    (μ : Measure (Boundary V)) [IsProbabilityMeasure μ] :
    LinearMap.trace ℝ V (L.hess μ : V →ₗ[ℝ] V) = Module.finrank ℝ V + δ - 2 := by
  set l : (V →L[ℝ] V) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ V) ∘ₗ ContinuousLinearMap.coeLM ℝ with hl
  have h1 : ∀ ξ : Boundary V, l (L.hessAt ξ 0) = Module.finrank ℝ V + δ - 2 := fun ξ => by
    have h2 : l (rankOne ℝ (ξ : V) (ξ : V)) = 1 := by
      have h3 := trace_rankOne (𝕜 := ℝ) (ξ : V) (ξ : V)
      rw [real_inner_self_eq_norm_sq, norm_bd, one_pow] at h3
      exact h3
    have h4 : l (ContinuousLinearMap.id ℝ V) = Module.finrank ℝ V := LinearMap.trace_id ℝ V
    have h5 : l (L.proj ξ) = δ := htr ξ
    rw [hessAt_zero, map_add, map_sub, map_smul, h2, h4, h5, smul_eq_mul]
    ring
  have h2 := linear_integral l (L.integrable_hessAt μ)
  simp only [h1, integral_const, probReal_univ, one_smul] at h2
  rw [← hess_eq] at h2
  exact h2

end Lines

/-! ### The space in the chart -/

variable {B : Type*} [MeasurableSpace B]

/-- `𝓗` is the space given by the lines `L`, read in the chart. Its boundary `B` is identified with
the unit sphere by `e`, and the frame at `y` is the derivative of the chart followed by the motion
`k y`, which takes the point `y` to the centre. -/
structure IsModel (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ) (e : B ≃ᵐ Boundary V)
    (k : V → L.Motion) (𝓗 : Deform.Space V B) : Prop where
  h_eq : 𝓗.h = h
  k_zero : ∀ y, (k y).toFun (toBall y) = 0
  L_eq : ∀ y, (𝓗.L y : V →L[ℝ] V) = fderiv ℝ (fun z => (k y).toFun (toBall z)) y
  β_eq : ∀ b y, 𝓗.β b y = L.busemann (e b) (toBall y)
  ν_eq : ∀ y, (𝓗.ν y).map e = L.visual ν h (toBall y)

namespace IsModel

variable {L : Lines V} {ν : Measure (Boundary V)} {h : ℝ} {e : B ≃ᵐ Boundary V}
  {k : V → L.Motion} {𝓗 : Deform.Space V B}

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem hasFDerivAt_frame (M : IsModel L ν h e k 𝓗) (y : V) :
    HasFDerivAt (fun z => (k y).toFun (toBall z)) (𝓗.L y : V →L[ℝ] V) y := by
  rw [M.L_eq]
  have h1 : DifferentiableAt ℝ (k y).toFun (toBall y) :=
    ((k y).smooth.contDiffAt (isOpen_ball.mem_nhds (toBall_mem y))).differentiableAt (by simp)
  exact (h1.hasFDerivAt.comp y (hasFDerivAt_toBall y)).differentiableAt.hasFDerivAt

omit [BorelSpace V] [FiniteDimensional ℝ V] in
/-- The derivative of a Busemann function in the chart. -/
theorem inner_u (M : IsModel L ν h e k 𝓗) (b : B) (y v : V) :
    ⟪𝓗.u b y, 𝓗.L y v⟫ = ⟪L.grad (e b) (toBall y), fderiv ℝ (toBall : V → V) y v⟫ := by
  have h1 := 𝓗.deriv_β b y
  have h2 : HasFDerivAt (L.busemann (e b) ∘ toBall)
      (innerSL ℝ (L.grad (e b) (toBall y)) ∘L fderiv ℝ (toBall : V → V) y) y :=
    (L.hasFDerivAt_busemann (e b) (toBall_mem y)).comp y (hasFDerivAt_toBall y)
  have h3 : 𝓗.β b = L.busemann (e b) ∘ toBall := funext fun z => M.β_eq b z
  rw [h3] at h1
  exact congrArg (fun A : V →L[ℝ] ℝ => A v) (h1.unique h2)

omit [BorelSpace V] [FiniteDimensional ℝ V] in
/-- The gradient of a Busemann function in the frame. -/
theorem u_eq (M : IsModel L ν h e k 𝓗) (b : B) (y : V) :
    𝓗.u b y = -((k y).bd (e b) : V) := by
  have h1 := 𝓗.deriv_β b y
  have h2 : HasFDerivAt (L.busemann ((k y).bd (e b))) (innerSL ℝ (L.grad ((k y).bd (e b)) 0))
      ((k y).toFun (toBall y)) := by
    rw [M.k_zero]
    exact L.hasFDerivAt_busemann _ zero_mem_ball
  have h3 : HasFDerivAt (fun z => L.busemann ((k y).bd (e b)) ((k y).toFun (toBall z)))
      (innerSL ℝ (L.grad ((k y).bd (e b)) 0) ∘L (𝓗.L y : V →L[ℝ] V)) y :=
    HasFDerivAt.comp (f := fun z => (k y).toFun (toBall z)) y h2 (M.hasFDerivAt_frame y)
  have h4 : (fun z => L.busemann ((k y).bd (e b)) ((k y).toFun (toBall z))) =
      fun z => 𝓗.β b z + L.busemann ((k y).bd (e b)) ((k y).toFun 0) := funext fun z => by
    rw [M.β_eq, (k y).busemann_bd (e b) (toBall_mem z)]
  rw [h4] at h3
  have h5 := h1.unique ((hasFDerivAt_add_const_iff _).1 h3)
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨v, rfl⟩ := (𝓗.L y).surjective w
  have h6 : ⟪𝓗.u b y, 𝓗.L y v⟫ = ⟪L.grad ((k y).bd (e b)) 0, 𝓗.L y v⟫ :=
    congrArg (fun A : V →L[ℝ] ℝ => A v) h5
  rw [h6, Lines.grad_zero]

/-! ### Measures on the boundary -/

/-- The image of a measure under the identification `e` and the motion at `q`. -/
noncomputable def push (e : B ≃ᵐ Boundary V) (k : V → L.Motion) (μ : Measure B) (q : V) :
    Measure (Boundary V) := (μ.map e).map (k q).bd

omit [FiniteDimensional ℝ V] in
theorem isProbabilityMeasure_push (e : B ≃ᵐ Boundary V) (k : V → L.Motion) (μ : Measure B)
    [IsProbabilityMeasure μ] (q : V) : IsProbabilityMeasure (push e k μ q) := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ) e.measurable.aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (k q).bd.measurable.aemeasurable).2 inferInstance

omit [FiniteDimensional ℝ V] in
theorem integral_push (e : B ≃ᵐ Boundary V) (k : V → L.Motion) (μ : Measure B) (q : V)
    (f : Boundary V → ℝ) : ∫ ξ, f ξ ∂(push e k μ q) = ∫ b, f ((k q).bd (e b)) ∂μ := by
  rw [← integral_map_equiv e fun ξ => f ((k q).bd ξ)]
  exact integral_map_equiv (k q).bd.toMeasurableEquiv f

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem preimage_singleton (e : B ≃ᵐ Boundary V) (ξ : Boundary V) :
    e ⁻¹' {ξ} = {e.symm ξ} := by
  ext b
  constructor
  · intro hb
    have hb' : e b = ξ := hb
    rw [mem_singleton_iff, ← hb', e.symm_apply_apply]
  · rintro rfl
    exact e.apply_symm_apply ξ

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem smallAtoms_map (e : B ≃ᵐ Boundary V) (μ : Measure B) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : SmallAtoms (μ.map e) := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ) e.measurable.aemeasurable).2 inferInstance
  refine SmallAtoms.of_noAtoms (IsProbabilityMeasure.ne_zero _) fun ξ => ?_
  rw [e.map_apply, preimage_singleton, measure_singleton]

omit [FiniteDimensional ℝ V] in
theorem smallAtoms_push (e : B ≃ᵐ Boundary V) (k : V → L.Motion) (μ : Measure B)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (q : V) : SmallAtoms (push e k μ q) :=
  (smallAtoms_map e μ).map (k q).bd

/-- A map of the boundary, on the unit sphere. -/
def conj (e : B ≃ᵐ Boundary V) (Ψ : B → B) : Boundary V → Boundary V := e ∘ Ψ ∘ e.symm

omit [FiniteDimensional ℝ V] in
theorem admissible_conj (M : IsModel L ν h e k 𝓗) {Ψ : B → B} (hΨ : Measurable Ψ)
    (hΨ' : ∀ y, NullSingletonClass ((𝓗.ν y).map Ψ)) : Lines.Admissible ν (conj e Ψ) where
  measurable := e.measurable.comp (hΨ.comp e.symm.measurable)
  noAtoms ξ := by
    have h1 : ν = (𝓗.ν 0).map e := by rw [M.ν_eq, toBall_zero, Lines.visual_zero]
    have h2 : e ⁻¹' (conj e Ψ ⁻¹' {ξ}) = Ψ ⁻¹' {e.symm ξ} := by
      rw [← preimage_singleton]
      ext b
      simp only [conj, mem_preimage, Function.comp_apply, e.symm_apply_apply]
    have h3 : MeasurableSet ({e.symm ξ} : Set B) := by
      rw [← preimage_singleton]
      exact e.measurable (measurableSet_singleton ξ)
    haveI := hΨ' 0
    rw [h1, e.map_apply, h2, ← Measure.map_apply hΨ h3]
    exact measure_singleton _

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem map_ν (M : IsModel L ν h e k 𝓗) {Ψ : B → B} (hΨ : Measurable Ψ) (y : V) :
    ((𝓗.ν y).map Ψ).map e = (L.visual ν h (toBall y)).map (conj e Ψ) := by
  have h1 : conj e Ψ ∘ e = e ∘ Ψ := by
    funext b
    simp only [conj, Function.comp_apply, e.symm_apply_apply]
  have h2 : Measurable (conj e Ψ) := e.measurable.comp (hΨ.comp e.symm.measurable)
  rw [← M.ν_eq, Measure.map_map e.measurable hΨ, Measure.map_map h2 e.measurable, h1]

/-- The parameters of a mixture in the ball. -/
noncomputable def toMix (p : ℝ × V × V) : ℝ × V × V := (p.1, toBall p.2.1, toBall p.2.2)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem toMix_mem (p : ℝ × V × V) : toMix p ∈ Lines.mixDomain V :=
  ⟨mem_univ _, toBall_mem _, toBall_mem _⟩

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem contDiff_toMix : ContDiff ℝ 1 (toMix : ℝ × V × V → ℝ × V × V) :=
  contDiff_fst.prodMk ((contDiff_toBall.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_toBall.comp (contDiff_snd.comp contDiff_snd)))

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem map_mix (M : IsModel L ν h e k 𝓗) {Ψ : B → B} (hΨ : Measurable Ψ) (p : ℝ × V × V) :
    (Deform.mix 𝓗 Ψ p).map e = L.mixed ν h (conj e Ψ) (toMix p) := by
  have h1 : L.mixed ν h (conj e Ψ) (toMix p) =
      ENNReal.ofReal (Real.cos p.1 ^ 2) • L.visual ν h (toBall p.2.1) +
        ENNReal.ofReal (Real.sin p.1 ^ 2) • (L.visual ν h (toBall p.2.2)).map (conj e Ψ) := rfl
  rw [h1, ← M.map_ν hΨ, ← M.ν_eq, Deform.mix, Measure.map_add _ _ e.measurable,
    Measure.map_smul, Measure.map_smul]
  all_goals exact e.measurable.aemeasurable

/-! ### The barycentre in the chart -/

variable (L) in
/-- The barycentre in the chart. -/
noncomputable def cbar (e : B ≃ᵐ Boundary V) (μ : Measure B) : V := ofBall (L.bar (μ.map e))

theorem measurable_cbar (hL : L.Homogeneous) (e : B ≃ᵐ Boundary V) : Measurable (cbar L e) :=
  measurable_ofBall.comp ((Lines.barMeasurable hL).comp (Measure.measurable_map _ e.measurable))

theorem toBall_cbar (e : B ≃ᵐ Boundary V) {μ : Measure B} [IsProbabilityMeasure μ]
    (hμ : SmallAtoms (μ.map e)) : toBall (cbar L e μ) = L.bar (μ.map e) := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ) e.measurable.aemeasurable).2 inferInstance
  exact toBall_ofBall (L.bar_mem hμ)

theorem cbar_ν (hL : L.Homogeneous) (hν : L.IsVisual ν h) (M : IsModel L ν h e k 𝓗) (y : V) :
    cbar L e (𝓗.ν y) = y := by
  rw [cbar, M.ν_eq, Lines.naturalId hL ν h hν _ (toBall_mem y), ofBall_toBall]

/-- Motions carry barycentres to barycentres. -/
theorem cbar_map (hL : L.Homogeneous) (e : B ≃ᵐ Boundary V) {γ : B → B} (hγ : Measurable γ)
    (g : L.Motion) (hγ' : ∀ b, e (γ b) = g.bd (e b)) {μ : Measure B} [IsProbabilityMeasure μ]
    (hμ : SmallAtoms (μ.map e)) :
    cbar L e (μ.map γ) = ofBall (g.toFun (toBall (cbar L e μ))) := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ) e.measurable.aemeasurable).2 inferInstance
  have h1 : e ∘ γ = g.bd ∘ e := funext hγ'
  rw [toBall_cbar e hμ, cbar, Measure.map_map e.measurable hγ, h1,
    ← Measure.map_map g.bd.measurable e.measurable,
    Lines.barEquivariant hL _ inferInstance hμ g]

theorem inner_second_push (M : IsModel L ν h e k 𝓗) (μ : Measure B) [IsProbabilityMeasure μ]
    (q v w : V) : ⟪second (push e k μ q) v, w⟫ = ∫ b, ⟪𝓗.u b q, v⟫ * ⟪𝓗.u b q, w⟫ ∂μ := by
  haveI := isProbabilityMeasure_push e k μ q
  rw [inner_second, integral_push e k μ q fun ξ => ⟪(ξ : V), v⟫ * ⟪(ξ : V), w⟫]
  simp only [M.u_eq, inner_neg_left, neg_mul_neg]

section Mixtures

variable (hL : L.Homogeneous) (hν : L.IsVisual ν h) (M : IsModel L ν h e k 𝓗) {Ψ : B → B}
  (hΨ : Measurable Ψ) (hΨ' : ∀ y, NullSingletonClass ((𝓗.ν y).map Ψ))

include hL hν M hΨ hΨ'

theorem toBall_cbar_mix (p : ℝ × V × V) :
    toBall (cbar L e (Deform.mix 𝓗 Ψ p)) = L.bar (L.mixed ν h (conj e Ψ) (toMix p)) := by
  have hadm := M.admissible_conj hΨ hΨ'
  haveI := hν.isProbabilityMeasure_mixed hL hadm.measurable (toMix_mem p)
  rw [cbar, M.map_mix hΨ]
  exact toBall_ofBall (L.bar_mem (hν.smallAtoms_mixed hL hadm (toMix_mem p)))

theorem contDiff_cbar_mix : ContDiff ℝ 1 fun p => cbar L e (Deform.mix 𝓗 Ψ p) := by
  have hadm := M.admissible_conj hΨ hΨ'
  have h1 := (Lines.mixed_smooth hL hν hadm).1
  have h2 : MapsTo (fun p => L.bar (L.mixed ν h (conj e Ψ) p)) (Lines.mixDomain V) (ball 0 1) :=
    fun p hp => by
      haveI := hν.isProbabilityMeasure_mixed hL hadm.measurable hp
      exact L.bar_mem (hν.smallAtoms_mixed hL hadm hp)
  have h3 := (contDiffOn_ofBall.comp h1 h2).comp contDiff_toMix.contDiffOn
    fun p (_ : p ∈ univ) => toMix_mem p
  have h4 : (fun p => cbar L e (Deform.mix 𝓗 Ψ p)) =
      (ofBall ∘ fun p => L.bar (L.mixed ν h (conj e Ψ) p)) ∘ toMix := by
    funext p
    exact congrArg (fun μ => ofBall (L.bar μ)) (M.map_mix hΨ p)
  rw [h4]
  exact contDiffOn_univ.1 h3

/-- The derivative of the barycentre of a mixture, in the frames. -/
theorem deriv_cbar_mix (p : ℝ × V × V) (v v' w : V) :
    ⟪L.hess (push e k (Deform.mix 𝓗 Ψ p) (cbar L e (Deform.mix 𝓗 Ψ p)))
        (𝓗.L (cbar L e (Deform.mix 𝓗 Ψ p))
          (fderiv ℝ (fun p => cbar L e (Deform.mix 𝓗 Ψ p)) p (0, v, v'))), w⟫ =
      Real.cos p.1 ^ 2 * (h * ∫ b, ⟪𝓗.u b (cbar L e (Deform.mix 𝓗 Ψ p)), w⟫ *
        ⟪𝓗.u b p.2.1, 𝓗.L p.2.1 v⟫ ∂(𝓗.ν p.2.1)) +
      Real.sin p.1 ^ 2 * (h * ∫ b, ⟪𝓗.u (Ψ b) (cbar L e (Deform.mix 𝓗 Ψ p)), w⟫ *
        ⟪𝓗.u b p.2.2, 𝓗.L p.2.2 v'⟫ ∂(𝓗.ν p.2.2)) := by
  have hadm := M.admissible_conj hΨ hΨ'
  obtain ⟨hs, hd⟩ := Lines.mixed_smooth hL hν hadm
  have hFd := ((contDiff_cbar_mix hL hν M hΨ hΨ').differentiable one_ne_zero p).hasFDerivAt
  have hball := toBall_cbar_mix hL hν M hΨ hΨ'
  set F : ℝ × V × V → V := fun p => cbar L e (Deform.mix 𝓗 Ψ p) with hF
  set G : ℝ × V × V → V := fun r => (k (F p)).toFun (L.bar (L.mixed ν h (conj e Ψ) r)) with hG
  have hzero : (k (F p)).toFun (L.bar (L.mixed ν h (conj e Ψ) (toMix p))) = 0 := by
    rw [← hball p]
    exact M.k_zero (F p)
  -- the same map, differentiated in two ways
  have h1 : HasFDerivAt (fun q => (k (F p)).toFun (toBall (F q)))
      ((𝓗.L (F p) : V →L[ℝ] V) ∘L fderiv ℝ F p) p :=
    HasFDerivAt.comp (f := F) p (M.hasFDerivAt_frame (F p)) hFd
  have hGd : DifferentiableAt ℝ G (toMix p) := by
    have h2 : DifferentiableAt ℝ (fun r => L.bar (L.mixed ν h (conj e Ψ) r)) (toMix p) :=
      (hs.contDiffAt (Lines.isOpen_mixDomain.mem_nhds (toMix_mem p))).differentiableAt one_ne_zero
    have h3 : DifferentiableAt ℝ (k (F p)).toFun (L.bar (L.mixed ν h (conj e Ψ) (toMix p))) := by
      rw [← hball p]
      exact ((k (F p)).smooth.contDiffAt
        (isOpen_ball.mem_nhds (toBall_mem _))).differentiableAt (by simp)
    exact DifferentiableAt.comp (f := fun r => L.bar (L.mixed ν h (conj e Ψ) r)) (toMix p) h3 h2
  have hc : HasFDerivAt (toMix : ℝ × V × V → ℝ × V × V)
      ((ContinuousLinearMap.fst ℝ ℝ (V × V)).prod
        ((fderiv ℝ (toBall : V → V) p.2.1 ∘L
            (ContinuousLinearMap.fst ℝ V V ∘L ContinuousLinearMap.snd ℝ ℝ (V × V))).prod
          (fderiv ℝ (toBall : V → V) p.2.2 ∘L
            (ContinuousLinearMap.snd ℝ V V ∘L ContinuousLinearMap.snd ℝ ℝ (V × V))))) p := by
    have a1 : HasFDerivAt (fun p : ℝ × V × V => p.2.1)
        (ContinuousLinearMap.fst ℝ V V ∘L ContinuousLinearMap.snd ℝ ℝ (V × V)) p :=
      hasFDerivAt_snd.fst
    have a2 : HasFDerivAt (fun p : ℝ × V × V => p.2.2)
        (ContinuousLinearMap.snd ℝ V V ∘L ContinuousLinearMap.snd ℝ ℝ (V × V)) p :=
      hasFDerivAt_snd.snd
    exact hasFDerivAt_fst.prodMk
      ((HasFDerivAt.comp (f := fun p : ℝ × V × V => p.2.1) p (hasFDerivAt_toBall p.2.1) a1).prodMk
        (HasFDerivAt.comp (f := fun p : ℝ × V × V => p.2.2) p (hasFDerivAt_toBall p.2.2) a2))
  have h2 := hGd.hasFDerivAt.comp p hc
  have h3 : G ∘ toMix = fun q => (k (F p)).toFun (toBall (F q)) := by
    funext q
    rw [hball q]
    rfl
  rw [h3] at h2
  have h4 : 𝓗.L (F p) (fderiv ℝ F p (0, v, v')) =
      fderiv ℝ G (toMix p)
        (0, fderiv ℝ (toBall : V → V) p.2.1 v, fderiv ℝ (toBall : V → V) p.2.2 v') :=
    congrArg (fun A : (ℝ × V × V) →L[ℝ] V => A (0, v, v')) (h1.unique h2)
  have h5 : push e k (Deform.mix 𝓗 Ψ p) (F p) =
      (L.mixed ν h (conj e Ψ) (toMix p)).map (k (F p)).bd := by
    rw [push, M.map_mix hΨ]
  rw [h4, h5]
  refine (hd (toMix p) (toMix_mem p) (k (F p)) hzero _ _ w).trans ?_
  have t1 : (toMix p).1 = p.1 := rfl
  have t2 : (toMix p).2.1 = toBall p.2.1 := rfl
  have t3 : (toMix p).2.2 = toBall p.2.2 := rfl
  have e1 : ∀ b, (conj e Ψ) (e b) = e (Ψ b) := fun b => by
    simp only [conj, Function.comp_apply, e.symm_apply_apply]
  have u1 : ∀ b, 𝓗.u b (cbar L e (Deform.mix 𝓗 Ψ p)) = -((k (F p)).bd (e b) : V) := fun b =>
    M.u_eq b (F p)
  rw [t1, t2, t3, ← M.ν_eq, ← M.ν_eq, integral_map_equiv, integral_map_equiv]
  simp only [← integral_const_mul]
  refine congrArg₂ (· + ·) (integral_congr_ae (ae_of_all _ fun b => ?_))
    (integral_congr_ae (ae_of_all _ fun b => ?_))
  · simp only [M.inner_u b p.2.1 v, u1, inner_neg_left]
    ring
  · simp only [M.inner_u b p.2.2 v', u1, inner_neg_left, e1]
    ring

/-- The derivative of a natural map in the frames. -/
theorem frameDeriv_eq (y : V) :
    Deform.frameDeriv 𝓗.L (fun y => cbar L e ((𝓗.ν y).map Ψ)) y =
      L.naturalDeriv ν h (conj e Ψ) (k y) (k (cbar L e ((𝓗.ν y).map Ψ))) := by
  have hadm := M.admissible_conj hΨ hΨ'
  obtain ⟨hmaps, hsm⟩ := Lines.naturalSmooth hL ν h (conj e Ψ) hν hadm
  set F : V → V := fun y => cbar L e ((𝓗.ν y).map Ψ) with hF
  have hFeq : ∀ z, F z = ofBall (L.natural ν h (conj e Ψ) (toBall z)) := fun z => by
    simp only [hF, cbar, M.map_ν hΨ]
    rfl
  have hball : ∀ z, toBall (F z) = L.natural ν h (conj e Ψ) (toBall z) := fun z => by
    rw [hFeq]
    exact toBall_ofBall (hmaps (toBall_mem z))
  have hFd : DifferentiableAt ℝ F y := by
    have h1 : F = (ofBall ∘ L.natural ν h (conj e Ψ)) ∘ toBall := funext hFeq
    have h2 : ContDiffAt ℝ 1 (ofBall ∘ L.natural ν h (conj e Ψ)) (toBall y) :=
      (contDiffOn_ofBall.comp hsm hmaps).contDiffAt (isOpen_ball.mem_nhds (toBall_mem y))
    rw [h1]
    exact (h2.differentiableAt one_ne_zero).comp y (hasFDerivAt_toBall y).differentiableAt
  -- the natural map between the two centres
  set N : V → V := (k (F y)).toFun ∘ L.natural ν h (conj e Ψ) ∘ (k y).invFun with hN
  have hinv : (k y).invFun 0 = toBall y := by
    rw [← M.k_zero y]
    exact (k y).left_inv (toBall_mem y)
  have hNd : DifferentiableAt ℝ N 0 := by
    have h1 : DifferentiableAt ℝ (k y).invFun 0 :=
      ((k y).smooth_inv.contDiffAt (ball_mem_nhds _ one_pos)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (L.natural ν h (conj e Ψ)) ((k y).invFun 0) := by
      rw [hinv]
      exact (hsm.contDiffAt (isOpen_ball.mem_nhds (toBall_mem y))).differentiableAt one_ne_zero
    have h3 : DifferentiableAt ℝ (k (F y)).toFun
        ((L.natural ν h (conj e Ψ) ∘ (k y).invFun) 0) := by
      have h4 : (L.natural ν h (conj e Ψ) ∘ (k y).invFun) 0 = toBall (F y) := by
        rw [Function.comp_apply, hinv, hball]
      rw [h4]
      exact ((k (F y)).smooth.contDiffAt
        (isOpen_ball.mem_nhds (toBall_mem _))).differentiableAt (by simp)
    exact h3.comp 0 (h2.comp 0 h1)
  have h1 : HasFDerivAt (fun z => (k (F y)).toFun (toBall (F z)))
      ((𝓗.L (F y) : V →L[ℝ] V) ∘L fderiv ℝ F y) y :=
    HasFDerivAt.comp (f := F) y (M.hasFDerivAt_frame (F y)) hFd.hasFDerivAt
  have h2 : HasFDerivAt (fun z => N ((k y).toFun (toBall z)))
      (fderiv ℝ N 0 ∘L (𝓗.L y : V →L[ℝ] V)) y := by
    have h3 : HasFDerivAt N (fderiv ℝ N 0) ((k y).toFun (toBall y)) := by
      rw [M.k_zero]
      exact hNd.hasFDerivAt
    exact HasFDerivAt.comp (f := fun z => (k y).toFun (toBall z)) y h3 (M.hasFDerivAt_frame y)
  have h3 : (fun z => N ((k y).toFun (toBall z))) = fun z => (k (F y)).toFun (toBall (F z)) := by
    funext z
    simp only [hN, Function.comp_apply]
    rw [(k y).left_inv (toBall_mem z), hball]
  rw [h3] at h2
  have h4 := h1.unique h2
  ext w
  have h5 := congrArg (fun A : V →L[ℝ] V => A ((𝓗.L y).symm w)) h4
  have h6 : 𝓗.L (F y) (fderiv ℝ F y ((𝓗.L y).symm w)) =
      fderiv ℝ N 0 (𝓗.L y ((𝓗.L y).symm w)) := h5
  rw [(𝓗.L y).apply_symm_apply] at h6
  exact h6

end Mixtures

/-- The natural map in the chart is smooth. -/
theorem contDiff_cbar_natural (hL : L.Homogeneous) (hν : L.IsVisual ν h)
    (M : IsModel L ν h e k 𝓗) {Ψ : B → B} (hΨ : Measurable Ψ)
    (hΨ' : ∀ y, NullSingletonClass ((𝓗.ν y).map Ψ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => cbar L e ((𝓗.ν y).map Ψ) := by
  have hadm := M.admissible_conj hΨ hΨ'
  have h1 := Lines.contDiffOn_natural_top hL hν hadm
  have h2 : MapsTo (L.natural ν h (conj e Ψ)) (ball 0 1) (ball 0 1) :=
    (Lines.naturalSmooth hL ν h (conj e Ψ) hν hadm).1
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (toBall : V → V) :=
    OpenPartialHomeomorph.contDiff_univUnitBall
  have h4 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ofBall : V → V) (ball 0 1) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  have h5 := (h4.comp h1 h2).comp h3.contDiffOn fun p (_ : p ∈ univ) => toBall_mem p
  have h6 : (fun y => cbar L e ((𝓗.ν y).map Ψ)) =
      (ofBall ∘ L.natural ν h (conj e Ψ)) ∘ toBall := by
    funext y
    rw [cbar, M.map_ν hΨ]
    rfl
  rw [h6]
  exact contDiffOn_univ.1 h5

/-! ### The result -/

/-- The barycentre in the chart, with all that the deformation uses of it. -/
noncomputable def barycentre (hdet : Det.JacobianBound.{0}) (hL : L.Homogeneous)
    (hν : L.IsVisual ν h) (M : IsModel L ν h e k 𝓗) {n : Type} [Fintype n] [DecidableEq n]
    {b : OrthonormalBasis n ℝ V} {δ : ℝ} {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ}
    (hlin : L.IsLinear δ b T) (hh : h = Fintype.card n + δ - 2)
    (htr : ∀ ξ : Boundary V, LinearMap.trace ℝ V (L.proj ξ : V →ₗ[ℝ] V) = δ) :
    Deform.Barycentre 𝓗 where
  bar := cbar L e
  measurable_bar := (measurable_cbar hL e).comp measurable_subtype_coe
  bar_ν := cbar_ν hL hν M
  H μ q := second (push e k μ q)
  K μ q := L.hess (push e k μ q)
  H_apply μ _ := M.inner_second_push μ
  pair μ _ _ q := by
    haveI := isProbabilityMeasure_push e k μ q
    exact L.barycentrePair (smallAtoms_push e k μ q)
  K_trace μ _ q := by
    haveI := isProbabilityMeasure_push e k μ q
    rw [L.trace_hess htr, M.h_eq, hh, Module.finrank_eq_card_basis b.toBasis]
  smooth _ hΨ hΨ' := contDiff_cbar_mix hL hν M hΨ hΨ'
  smooth_top _ hΨ hΨ' := contDiff_cbar_natural hL hν M hΨ hΨ'
  deriv _ hΨ hΨ' p v v' w := by
    rw [M.h_eq]
    exact deriv_cbar_mix hL hν M hΨ hΨ' p v v' w
  jac Ψ hΨ hΨ' y := by
    have hadm := M.admissible_conj hΨ hΨ'
    have hj : L.JacobianBound h := by
      rw [hh]
      exact Lines.jacobianBound hdet hL hlin
    rw [frameDeriv_eq hL hν M hΨ hΨ' y]
    refine hj ν (conj e Ψ) hν hadm (toBall y) (toBall_mem y) (k y) _ (M.k_zero y) ?_
    have h1 : toBall (cbar L e ((𝓗.ν y).map Ψ)) = L.natural ν h (conj e Ψ) (toBall y) := by
      have h2 := (Lines.naturalSmooth hL ν h (conj e Ψ) hν hadm).1 (toBall_mem y)
      rw [cbar, M.map_ν hΨ]
      exact toBall_ofBall h2
    rw [← h1]
    exact M.k_zero _

theorem barycentre_bar (hdet : Det.JacobianBound.{0}) (hL : L.Homogeneous)
    (hν : L.IsVisual ν h) (M : IsModel L ν h e k 𝓗) {n : Type} [Fintype n] [DecidableEq n]
    {b : OrthonormalBasis n ℝ V} {δ : ℝ} {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ}
    (hlin : L.IsLinear δ b T) (hh : h = Fintype.card n + δ - 2)
    (htr : ∀ ξ : Boundary V, LinearMap.trace ℝ V (L.proj ξ : V →ₗ[ℝ] V) = δ) :
    (barycentre hdet hL hν M hlin hh htr).bar = cbar L e := rfl

end IsModel

end RankOneMERigidity.Lib.Taut.Bary
