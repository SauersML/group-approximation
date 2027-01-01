/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Energy
public import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false

/-!
# The barycentre: existence, uniqueness, equivariance, strict convexity

A motion carries the mean of the Busemann functions of a measure to the mean for the image of the
measure, up to a constant (`Motion.energy_map`). So every question about a critical point is a
question about the centre.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Lines

/-! ### Motions -/

namespace Motion

variable {L : Lines V}

/-- The inverse motion. -/
def symm (g : L.Motion) : L.Motion where
  toFun := g.invFun
  invFun := g.toFun
  bd := g.bd.symm
  mapsTo := g.mapsTo_inv
  mapsTo_inv := g.mapsTo
  left_inv := g.right_inv
  right_inv := g.left_inv
  smooth := g.smooth_inv
  smooth_inv := g.smooth
  busemann_sub ξ x hx y hy := by
    have h := g.busemann_sub (g.bd.symm ξ) (g.invFun x) (g.mapsTo_inv hx) (g.invFun y)
      (g.mapsTo_inv hy)
    rw [g.bd.apply_symm_apply, g.right_inv hx, g.right_inv hy] at h
    exact h.symm

/-- First `g`, then `k`. -/
def comp (k g : L.Motion) : L.Motion where
  toFun := k.toFun ∘ g.toFun
  invFun := g.invFun ∘ k.invFun
  bd := g.bd.trans k.bd
  mapsTo := k.mapsTo.comp g.mapsTo
  mapsTo_inv := g.mapsTo_inv.comp k.mapsTo_inv
  left_inv y hy := by
    simp only [Function.comp_apply]
    rw [k.left_inv (g.mapsTo hy), g.left_inv hy]
  right_inv y hy := by
    simp only [Function.comp_apply]
    rw [g.right_inv (k.mapsTo_inv hy), k.right_inv hy]
  smooth := k.smooth.comp g.smooth g.mapsTo
  smooth_inv := g.smooth_inv.comp k.smooth_inv k.mapsTo_inv
  busemann_sub ξ x hx y hy :=
    (k.busemann_sub (g.bd ξ) (g.toFun x) (g.mapsTo hx) (g.toFun y) (g.mapsTo hy)).trans
      (g.busemann_sub ξ x hx y hy)

variable (L) in
/-- The motion that moves nothing. -/
def refl : L.Motion where
  toFun := id
  invFun := id
  bd := Homeomorph.refl _
  mapsTo := mapsTo_id _
  mapsTo_inv := mapsTo_id _
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  smooth := contDiffOn_id
  smooth_inv := contDiffOn_id
  busemann_sub _ _ _ _ _ := rfl

theorem busemann_bd (g : L.Motion) (ξ : Boundary V) {y : V} (hy : y ∈ ball (0 : V) 1) :
    L.busemann (g.bd ξ) (g.toFun y) =
      L.busemann ξ y + L.busemann (g.bd ξ) (g.toFun 0) := by
  have h := g.busemann_sub ξ 0 zero_mem_ball y hy
  rw [busemann_zero] at h
  linarith

variable [MeasurableSpace V] [BorelSpace V]

theorem map_symm (g : L.Motion) (μ : Measure (Boundary V)) :
    (μ.map g.bd).map g.symm.bd = μ := by
  rw [Measure.map_map g.symm.bd.measurable g.bd.measurable]
  have h : g.symm.bd ∘ g.bd = id := funext fun ξ => g.bd.symm_apply_apply ξ
  rw [h, Measure.map_id]

theorem symm_map (g : L.Motion) (μ : Measure (Boundary V)) :
    (μ.map g.symm.bd).map g.bd = μ := by
  rw [Measure.map_map g.bd.measurable g.symm.bd.measurable]
  have h : g.bd ∘ g.symm.bd = id := funext fun ξ => g.bd.apply_symm_apply ξ
  rw [h, Measure.map_id]

variable [FiniteDimensional ℝ V]

theorem energy_map (g : L.Motion) (μ : Measure (Boundary V)) [IsFiniteMeasure μ] {y : V}
    (hy : y ∈ ball (0 : V) 1) :
    L.energy (μ.map g.bd) (g.toFun y) = L.energy μ y + L.energy (μ.map g.bd) (g.toFun 0) := by
  have h : ∀ z, L.energy (μ.map g.bd) z = ∫ ξ, L.busemann (g.bd ξ) z ∂μ := fun z =>
    integral_map_equiv g.bd.toMeasurableEquiv fun ξ => L.busemann ξ z
  have hi : Integrable (fun ξ => L.busemann (g.bd ξ) (g.toFun 0)) μ :=
    (L.smoothFamily_busemann μ g.bd.measurable).integrable (g.mapsTo zero_mem_ball)
  rw [h, h, energy, ← integral_add (L.integrable_busemann μ hy) hi]
  exact integral_congr_ae (ae_of_all _ fun ξ => g.busemann_bd ξ hy)

end Motion

end Lines

/-! ### Small atoms and motions -/

section Atoms

variable [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] in
theorem map_homeomorph_singleton (e : Boundary V ≃ₜ Boundary V) (μ : Measure (Boundary V))
    (ξ : Boundary V) : μ.map e {ξ} = μ {e.symm ξ} := by
  rw [Measure.map_apply e.measurable (measurableSet_singleton _)]
  congr 1
  ext η
  simp only [mem_preimage, mem_singleton_iff]
  exact e.toEquiv.apply_eq_iff_eq_symm_apply

omit [InnerProductSpace ℝ V] in
theorem SmallAtoms.map {μ : Measure (Boundary V)} (hμ : SmallAtoms μ)
    (e : Boundary V ≃ₜ Boundary V) : SmallAtoms (μ.map e) := by
  refine ⟨(Measure.map_ne_zero_iff e.measurable.aemeasurable).2 hμ.1, fun ξ => ?_⟩
  rw [map_homeomorph_singleton, Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ]
  exact hμ.2 _

end Atoms

namespace Lines

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {L : Lines V}

theorem IsBar.map {μ : Measure (Boundary V)} [IsFiniteMeasure μ] {q : V} (hq : L.IsBar μ q)
    (g : L.Motion) : L.IsBar (μ.map g.bd) (g.toFun q) := by
  refine ⟨g.mapsTo hq.1, fun y hy => ?_⟩
  have h := hq.2 (g.invFun y) (g.mapsTo_inv hy)
  have e1 := g.energy_map μ hq.1
  have e2 := g.energy_map μ (g.mapsTo_inv hy)
  rw [g.right_inv hy] at e2
  linarith

/-! ### Uniqueness -/

theorem isBar_unique (hL : L.Homogeneous) {μ : Measure (Boundary V)} [IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) {q q' : V} (h : L.IsBar μ q) (h' : L.IsBar μ q') : q' = q := by
  obtain ⟨g, hg⟩ := hL q h.1
  have h1 := h.map g
  rw [hg] at h1
  have h2 := h'.map g
  have h3 : g.toFun q' = 0 := by
    by_contra h0
    have h4 := L.energy_pos_of_meanGrad_eq_zero (hμ.map g.bd) h1.meanGrad_eq_zero h2.1 h0
    have h5 := h2.2 0 zero_mem_ball
    rw [energy_zero] at h5
    linarith
  calc q' = g.invFun (g.toFun q') := (g.left_inv h'.1).symm
    _ = g.invFun (g.toFun q) := by rw [h3, hg]
    _ = q := g.left_inv h.1

theorem isBar_bar (L : Lines V) {μ : Measure (Boundary V)} [hfin : IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) : L.IsBar μ (L.bar μ) := by
  have h : IsFiniteMeasure μ ∧ SmallAtoms μ ∧ ∃ q, L.IsBar μ q := ⟨hfin, hμ, L.exists_isBar hμ⟩
  rw [bar, dif_pos h]
  exact h.2.2.choose_spec

theorem bar_mem (L : Lines V) {μ : Measure (Boundary V)} [IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) : L.bar μ ∈ ball (0 : V) 1 := (L.isBar_bar hμ).1

theorem bar_eq (hL : L.Homogeneous) {μ : Measure (Boundary V)} [IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) {q : V} (hq : L.IsBar μ q) : L.bar μ = q :=
  isBar_unique hL hμ hq (L.isBar_bar hμ)

theorem barUnique (hL : L.Homogeneous) : L.BarUnique := fun _ _ hμ =>
  ⟨L.isBar_bar hμ, fun _ hq => (bar_eq hL hμ hq).symm⟩

theorem barEquivariant (hL : L.Homogeneous) : L.BarEquivariant := fun _ _ hμ g =>
  bar_eq hL (hμ.map g.bd) ((L.isBar_bar hμ).map g)

/-! ### Critical points -/

theorem Motion.critical_map (g : L.Motion) {μ : Measure (Boundary V)} [IsFiniteMeasure μ] {q : V}
    (hq : q ∈ ball (0 : V) 1) (h : HasFDerivAt (L.energy μ) (0 : V →L[ℝ] ℝ) q) :
    HasFDerivAt (L.energy (μ.map g.bd)) (0 : V →L[ℝ] ℝ) (g.toFun q) := by
  have hy := g.mapsTo hq
  have hi : DifferentiableAt ℝ g.invFun (g.toFun q) :=
    (g.smooth_inv.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (L.energy μ) (0 : V →L[ℝ] ℝ) (g.invFun (g.toFun q)) := by
    rwa [g.left_inv hq]
  have h2 := h1.comp (g.toFun q) hi.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h2
  refine ((hasFDerivAt_add_const_iff (L.energy (μ.map g.bd) (g.toFun 0))).2
    h2).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hy] with y hy'
  have e := g.energy_map μ (g.mapsTo_inv hy')
  rw [g.right_inv hy'] at e
  exact e

theorem isBar_of_meanGrad (hL : L.Homogeneous) {μ : Measure (Boundary V)} [IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) {q : V} (hq : q ∈ ball (0 : V) 1) (h : L.meanGrad μ q = 0) :
    L.IsBar μ q := by
  obtain ⟨g, hg⟩ := hL q hq
  have h1 := g.critical_map hq ((L.meanGrad_eq_zero_iff μ hq).2 h)
  rw [hg] at h1
  have h2 := (L.isBar_zero (hμ.map g.bd)
    ((L.meanGrad_eq_zero_iff _ zero_mem_ball).1 h1)).map g.symm
  rw [g.map_symm] at h2
  have h3 : g.symm.toFun 0 = q := by
    rw [← hg]
    exact g.left_inv hq
  rwa [h3] at h2

theorem barCritical (hL : L.Homogeneous) : L.BarCritical := by
  intro μ hfin hμ q hq
  constructor
  · intro h
    exact (bar_eq hL hμ (isBar_of_meanGrad hL hμ hq ((L.meanGrad_eq_zero_iff μ hq).1 h))).symm
  · intro h
    refine (L.meanGrad_eq_zero_iff μ hq).2 ?_
    rw [h]
    exact (L.isBar_bar hμ).meanGrad_eq_zero

/-! ### Strict convexity -/

theorem strictConvexOn_line (L : Lines V) {μ : Measure (Boundary V)} [IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) {v : V} (hv : ‖v‖ = 1) :
    StrictConvexOn ℝ univ fun t : ℝ => L.energy μ (Real.tanh t • v) := by
  have hv' : ‖-v‖ = 1 := by rw [norm_neg, hv]
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set t := a * x + b * y with ht
  have hxt : x ≠ t := by
    intro h
    have h1 : b * (x - y) = 0 := by
      have h2 : a = 1 - b := by linarith
      rw [ht, h2] at h
      linarith
    exact (mul_ne_zero hb.ne' (sub_ne_zero.2 hxy)) h1
  have hsum : a * (x - t) + b * (y - t) = 0 := by
    have h2 : a = 1 - b := by linarith
    rw [ht, h2]
    ring
  have hi : ∀ s : ℝ, Integrable (fun ξ => L.busemann ξ (Real.tanh s • v)) μ := fun s =>
    L.integrable_busemann μ (tanh_smul_mem hv s)
  have hpt : ∀ ξ : Boundary V,
      0 ≤ a * L.busemann ξ (Real.tanh x • v) + b * L.busemann ξ (Real.tanh y • v) -
        L.busemann ξ (Real.tanh t • v) ∧
      ((ξ : V) ≠ v → (ξ : V) ≠ -v →
        0 < a * L.busemann ξ (Real.tanh x • v) + b * L.busemann ξ (Real.tanh y • v) -
          L.busemann ξ (Real.tanh t • v)) := by
    intro ξ
    obtain ⟨m, -, h1, h2⟩ := L.busemann_line ξ hv t
    have e1 := mul_le_mul_of_nonneg_left (h1 x) ha.le
    have e2 := mul_le_mul_of_nonneg_left (h1 y) hb.le
    have e3 : a * (L.busemann ξ (Real.tanh t • v) + m * (x - t)) +
        b * (L.busemann ξ (Real.tanh t • v) + m * (y - t)) = L.busemann ξ (Real.tanh t • v) := by
      linear_combination (L.busemann ξ (Real.tanh t • v)) * hab + m * hsum
    refine ⟨by linarith, fun ha' hb' => ?_⟩
    have e4 := mul_lt_mul_of_pos_left (h2 ha' hb' x hxt) ha
    linarith
  have hi1 : Integrable (fun ξ => a * L.busemann ξ (Real.tanh x • v) +
      b * L.busemann ξ (Real.tanh y • v)) μ := ((hi x).const_mul a).add ((hi y).const_mul b)
  have hpos := integral_pos_of_two hμ ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
    ⟨-v, mem_sphere_zero_iff_norm.2 hv'⟩ (hi1.sub (hi t)) (fun ξ => (hpt ξ).1)
    fun ξ h h' => (hpt ξ).2 (fun e => h (Subtype.ext e)) fun e => h' (Subtype.ext e)
  have e : ∫ ξ, (a * L.busemann ξ (Real.tanh x • v) + b * L.busemann ξ (Real.tanh y • v) -
      L.busemann ξ (Real.tanh t • v)) ∂μ =
      a * L.energy μ (Real.tanh x • v) + b * L.energy μ (Real.tanh y • v) -
        L.energy μ (Real.tanh t • v) := by
    rw [integral_sub hi1 (hi t), integral_add ((hi x).const_mul a) ((hi y).const_mul b),
      integral_const_mul, integral_const_mul]
    rfl
  have hpos' : 0 < a * L.energy μ (Real.tanh x • v) + b * L.energy μ (Real.tanh y • v) -
      L.energy μ (Real.tanh t • v) := by
    rw [← e]
    exact hpos
  linarith

theorem energyStrictlyConvex (L : Lines V) : L.EnergyStrictlyConvex := by
  intro μ hfin hμ g v hv
  have h := (L.strictConvexOn_line (hμ.map g.symm.bd) hv).add_const
    (L.energy μ (g.toFun 0))
  have e : (fun t : ℝ => L.energy μ (g.toFun (Real.tanh t • v))) = fun t : ℝ =>
      L.energy (μ.map g.symm.bd) (Real.tanh t • v) + L.energy μ (g.toFun 0) := by
    funext t
    have h1 := g.energy_map (μ.map g.symm.bd) (tanh_smul_mem hv t)
    rwa [g.symm_map] at h1
  rw [e]
  exact h

end Lines

end QuaternionicCayleyMERigidity.Lib.Taut.Bary
