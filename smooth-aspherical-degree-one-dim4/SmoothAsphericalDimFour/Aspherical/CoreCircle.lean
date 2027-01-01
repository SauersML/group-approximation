/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.CliqueRetract
public import SmoothAsphericalDimFour.Aspherical.Conical
public import SmoothAsphericalDimFour.Aspherical.FanChart
public import SmoothAsphericalDimFour.Aspherical.Twist

/-!
# The conical neighbourhood in the product of a circle and a sphere

Let `S.CoreNbhd V₁ φ` be the conical space of `FanCone.lean`.  Its core is the complex of cliques of
the graph on `V₁`.  Assume that a second linear function, independent of `φ`, also has opposite values
on the two rays of each pair in `V₁`.  Let `c` be any continuous map from this complex to the circle.

`Sphere.exists_conical_circle`: the conical space is an open piece of `Circle × S`, where `S` is a
sphere, and its core is the graph of `c`: the set of all `(c ξ, j ξ)`, for an embedding `j` of the
complex in `S`.

The proof.  Write the kernel of `φ` as `E × ℝ`, where the last coordinate is the second function.
So the core lies in `E`.  A point `(v, r)` with `v ≠ 0` gives the direction `v / ‖v‖` in the unit
sphere `S` of `E`, and the number `r / ‖v‖`.  This is a homeomorphism from an open subset of the
conical space to an open subset of `ℝ × S` (`Sphere.polarChart`).  On the core the number is zero.
The map `c` extends to a neighbourhood of the complex in `S`, and there the number is used as an
angle, measured from `c` (`twist`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace SmoothAsphericalDimFour.Aspherical

open Set Topology

noncomputable section

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) {V₁ : Set V} {φ : (I → ℝ) →ₗ[ℝ] ℝ}

/-! ## 1. From the kernel of `φ` to the conical space -/

section Kernel

variable [Fintype V]

theorem section_mem (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
    {z : I → ℝ} (h1 : φ z = 0) (h2 : 0 < S.coreSum V₁ z) :
    (S.coreSum V₁ z)⁻¹ • S.coords z ∈ CliqueCone S.H ∧
      φ (S.toFan ((S.coreSum V₁ z)⁻¹ • S.coords z)) = 0 ∧
        φ (S.toFan (S.corePart V₁ ((S.coreSum V₁ z)⁻¹ • S.coords z))) = 0 ∧
          ∑ u, S.corePart V₁ ((S.coreSum V₁ z)⁻¹ • S.coords z) u = 1 := by
  have h3 : 0 ≤ (S.coreSum V₁ z)⁻¹ := inv_nonneg.2 h2.le
  refine ⟨S.cone_smul_mem (S.coords_mem _) h3, ?_, S.apply_toFan_corePart hφ _, ?_⟩
  · rw [S.fan_smul, S.toFan_coords, map_smul, h1, smul_zero]
  · rw [S.sum_corePart_smul V₁ h3]
    exact inv_mul_cancel₀ h2.ne'

open scoped Classical in
/-- The point of the conical space on the ray of `z`.  If there is none, it is a given point `x₀`. -/
def ofKernel (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
    (x₀ : S.CoreNbhd V₁ φ) (z : I → ℝ) : S.CoreNbhd V₁ φ :=
  if h : φ z = 0 ∧ 0 < S.coreSum V₁ z then
    ⟨(S.coreSum V₁ z)⁻¹ • S.coords z, S.section_mem hφ h.1 h.2⟩
  else x₀

variable (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
  (x₀ : S.CoreNbhd V₁ φ)

theorem ofKernel_val {z : I → ℝ} (h1 : φ z = 0) (h2 : 0 < S.coreSum V₁ z) :
    (S.ofKernel hφ x₀ z).1 = (S.coreSum V₁ z)⁻¹ • S.coords z := by
  unfold ofKernel
  rw [dif_pos ⟨h1, h2⟩]

theorem toFan_ofKernel {z : I → ℝ} (h1 : φ z = 0) (h2 : 0 < S.coreSum V₁ z) :
    S.toFan (S.ofKernel hφ x₀ z).1 = (S.coreSum V₁ z)⁻¹ • z := by
  rw [S.ofKernel_val hφ x₀ h1 h2, S.fan_smul, S.toFan_coords]

theorem continuousOn_ofKernel :
    ContinuousOn (S.ofKernel hφ x₀) {z | φ z = 0 ∧ 0 < S.coreSum V₁ z} := by
  have h0 : IsInducing (Subtype.val : S.CoreNbhd V₁ φ → S.U → ℝ) :=
    IsEmbedding.subtypeVal.isInducing
  refine h0.continuousOn_iff.2 ?_
  have h1 : ContinuousOn (fun z ↦ (S.coreSum V₁ z)⁻¹ • S.coords z)
      {z | φ z = 0 ∧ 0 < S.coreSum V₁ z} :=
    ((S.continuous_coreSum V₁).continuousOn.inv₀
      fun z (hz : z ∈ {z | φ z = 0 ∧ 0 < S.coreSum V₁ z}) ↦ hz.2.ne').smul
      S.continuous_coords.continuousOn
  exact h1.congr fun z hz ↦ S.ofKernel_val hφ x₀ hz.1 hz.2

theorem ofKernel_smul (x : S.CoreNbhd V₁ φ) {a : ℝ} (ha : 0 < a) :
    S.ofKernel hφ x₀ (a • S.toFan x.1) = x := by
  have h1 : φ (a • S.toFan x.1) = 0 := by rw [map_smul, x.2.2.1, smul_zero]
  have h2 : S.coreSum V₁ (a • S.toFan x.1) = a := by
    rw [S.coreSum_smul V₁ ha.le, S.coreSum_toFan V₁ φ x, mul_one]
  refine Subtype.ext ?_
  rw [S.ofKernel_val hφ x₀ h1 (ha.trans_eq h2.symm), h2, S.coords_smul ha.le,
    S.coords_toFan x.2.1, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

end Kernel

/-! ## 2. Directions and numbers -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : (I → ℝ) ≃L[ℝ] (E × ℝ) × ℝ)

/-- The part of a point in `E`. -/
def dirPart (x : S.CoreNbhd V₁ φ) : E := (A (S.toFan x.1)).1.1

/-- The other coordinate of a point in the kernel of `φ`. -/
def anglePart (x : S.CoreNbhd V₁ φ) : ℝ := (A (S.toFan x.1)).1.2

theorem continuous_dirPart : Continuous (S.dirPart A (V₁ := V₁) (φ := φ)) :=
  continuous_fst.comp (continuous_fst.comp
    (A.continuous.comp (S.continuous_fan.comp continuous_subtypeVal)))

theorem continuous_anglePart : Continuous (S.anglePart A (V₁ := V₁) (φ := φ)) :=
  continuous_snd.comp (continuous_fst.comp
    (A.continuous.comp (S.continuous_fan.comp continuous_subtypeVal)))

variable {A} (hA : ∀ z, (A z).2 = φ z)
include hA

theorem apply_toFan_eq (x : S.CoreNbhd V₁ φ) :
    A (S.toFan x.1) = ((S.dirPart A x, S.anglePart A x), 0) :=
  Prod.ext rfl ((hA _).trans x.2.2.1)

theorem symm_polar (x : S.CoreNbhd V₁ φ) (a : ℝ) :
    A.symm ((a • S.dirPart A x, a * S.anglePart A x), 0) = a • S.toFan x.1 := by
  refine A.symm_apply_eq.2 ?_
  rw [map_smul, S.apply_toFan_eq hA x]
  exact Prod.ext rfl (smul_zero a).symm

theorem apply_symm_polar (v : E) (t : ℝ) : φ (A.symm ((v, t), 0)) = 0 :=
  (hA _).symm.trans (congrArg Prod.snd (A.apply_symm_apply ((v, t), 0)))

variable [Fintype V]
  (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
  (x₀ : S.CoreNbhd V₁ φ)

theorem apply_ofKernel (v : E) (t : ℝ) (h : 0 < S.coreSum V₁ (A.symm ((v, t), 0))) :
    A (S.toFan (S.ofKernel hφ x₀ (A.symm ((v, t), 0))).1) =
      (((S.coreSum V₁ (A.symm ((v, t), 0)))⁻¹ • v,
        (S.coreSum V₁ (A.symm ((v, t), 0)))⁻¹ * t), 0) := by
  rw [S.toFan_ofKernel hφ x₀ (apply_symm_polar hA v t) h, map_smul, A.apply_symm_apply]
  exact Prod.ext rfl (smul_zero _)

/-- **Polar coordinates** on the conical space: the direction, and the other coordinate divided by the
length. -/
def polarChart (s₀ : Metric.sphere (0 : E) 1) :
    OpenPartialHomeomorph (S.CoreNbhd V₁ φ) (ℝ × Metric.sphere (0 : E) 1) where
  toFun x := (‖S.dirPart A x‖⁻¹ * S.anglePart A x, direction s₀ (S.dirPart A x))
  invFun p := S.ofKernel hφ x₀ (A.symm (((p.2 : E), p.1), 0))
  source := {x | S.dirPart A x ≠ 0}
  target := {p | 0 < S.coreSum V₁ (A.symm (((p.2 : E), p.1), 0))}
  map_source' x hx := by
    change 0 < S.coreSum V₁ (A.symm (((direction s₀ (S.dirPart A x) : E),
      ‖S.dirPart A x‖⁻¹ * S.anglePart A x), 0))
    rw [direction_val s₀ hx, S.symm_polar hA, S.coreSum_smul V₁ (inv_nonneg.2 (norm_nonneg _)),
      S.coreSum_toFan V₁ φ x, mul_one]
    exact inv_pos.2 (norm_pos_iff.2 hx)
  map_target' p hp := by
    have h1 : S.dirPart A (S.ofKernel hφ x₀ (A.symm (((p.2 : E), p.1), 0))) =
        (S.coreSum V₁ (A.symm (((p.2 : E), p.1), 0)))⁻¹ • (p.2 : E) :=
      congrArg (fun q : (E × ℝ) × ℝ ↦ q.1.1) (S.apply_ofKernel hA hφ x₀ _ _ hp)
    change S.dirPart A (S.ofKernel hφ x₀ (A.symm (((p.2 : E), p.1), 0))) ≠ 0
    rw [h1]
    exact smul_ne_zero (inv_pos.2 hp).ne' (ne_zero_of_mem_unit_sphere p.2)
  left_inv' x hx := by
    change S.ofKernel hφ x₀ (A.symm (((direction s₀ (S.dirPart A x) : E),
      ‖S.dirPart A x‖⁻¹ * S.anglePart A x), 0)) = x
    rw [direction_val s₀ hx, S.symm_polar hA]
    exact S.ofKernel_smul hφ x₀ x (inv_pos.2 (norm_pos_iff.2 hx))
  right_inv' p hp := by
    have h1 : S.dirPart A (S.ofKernel hφ x₀ (A.symm (((p.2 : E), p.1), 0))) =
        (S.coreSum V₁ (A.symm (((p.2 : E), p.1), 0)))⁻¹ • (p.2 : E) :=
      congrArg (fun q : (E × ℝ) × ℝ ↦ q.1.1) (S.apply_ofKernel hA hφ x₀ _ _ hp)
    have h2 : S.anglePart A (S.ofKernel hφ x₀ (A.symm (((p.2 : E), p.1), 0))) =
        (S.coreSum V₁ (A.symm (((p.2 : E), p.1), 0)))⁻¹ * p.1 :=
      congrArg (fun q : (E × ℝ) × ℝ ↦ q.1.2) (S.apply_ofKernel hA hφ x₀ _ _ hp)
    have h3 : 0 < (S.coreSum V₁ (A.symm (((p.2 : E), p.1), 0)))⁻¹ := inv_pos.2 hp
    obtain ⟨x, hx⟩ : ∃ x, x = S.ofKernel hφ x₀ (A.symm (((p.2 : E), p.1), 0)) := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, a = (S.coreSum V₁ (A.symm (((p.2 : E), p.1), 0)))⁻¹ := ⟨_, rfl⟩
    rw [← hx, ← ha] at h1 h2
    rw [← ha] at h3
    have h4 : ‖a • (p.2 : E)‖ = a := by
      rw [norm_smul, norm_eq_of_mem_sphere p.2, mul_one, Real.norm_of_nonneg h3.le]
    change (‖S.dirPart A (S.ofKernel hφ x₀ (A.symm (((p.2 : E), p.1), 0)))‖⁻¹ *
      S.anglePart A (S.ofKernel hφ x₀ (A.symm (((p.2 : E), p.1), 0))),
        direction s₀ (S.dirPart A (S.ofKernel hφ x₀ (A.symm (((p.2 : E), p.1), 0))))) = p
    rw [← hx, h1, h2, h4]
    refine Prod.ext (inv_mul_cancel_left₀ h3.ne' _) (Subtype.ext ?_)
    change (direction s₀ (a • (p.2 : E)) : E) = p.2
    rw [direction_val s₀ (smul_ne_zero h3.ne' (ne_zero_of_mem_unit_sphere p.2)), h4, smul_smul,
      inv_mul_cancel₀ h3.ne', one_smul]
  open_source := isOpen_ne_fun (S.continuous_dirPart A) continuous_const
  open_target := isOpen_lt continuous_const ((S.continuous_coreSum V₁).comp
    (A.symm.continuous.comp (((continuous_subtypeVal.comp continuous_snd).prodMk
      continuous_fst).prodMk continuous_const)))
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun x : S.CoreNbhd V₁ φ ↦ ‖S.dirPart A x‖⁻¹)
        {x | S.dirPart A x ≠ 0} :=
      (S.continuous_dirPart A).norm.continuousOn.inv₀ fun x hx ↦ norm_ne_zero_iff.2 hx
    exact (h1.mul (S.continuous_anglePart A).continuousOn).prodMk
      ((continuousOn_direction s₀).comp (S.continuous_dirPart A).continuousOn fun _ hx ↦ hx)
  continuousOn_invFun := by
    have h1 : Continuous fun p : ℝ × Metric.sphere (0 : E) 1 ↦
        A.symm (((p.2 : E), p.1), (0 : ℝ)) :=
      A.symm.continuous.comp (((continuous_subtypeVal.comp continuous_snd).prodMk
        continuous_fst).prodMk continuous_const)
    exact (S.continuousOn_ofKernel hφ x₀).comp h1.continuousOn fun p hp ↦
      ⟨apply_symm_polar hA _ _, hp⟩

/-! ## 3. The theorem -/

/-- **The conical space in the product of the circle and a sphere.**  `A` writes the space of the fan
as `(E × ℝ) × ℝ`.  The last coordinate is `φ`, and the one before it is zero on the core, as it has
opposite values on the two rays of each pair in `V₁` (`hη`).  Then the core is the graph of the given
map `c` to the circle, over an embedding `j` of the complex in the sphere.  The last part says where
`j ξ` lies: in the direction of the point `ξ` of the core. -/
theorem exists_conical_circle [Fintype I] (hne : V₁.Nonempty)
    (hη : ∀ y ∈ V₁, (A (S.w (S.ι (y, true)))).1.2 + (A (S.w (S.ι (y, false)))).1.2 = 0)
    {c : Realization (G.induce V₁) → Circle} (hc : Continuous c) :
    ∃ (j : Realization (G.induce V₁) → Metric.sphere (0 : E) 1)
      (i : S.CoreNbhd V₁ φ → Circle × Metric.sphere (0 : E) 1),
      IsEmbedding j ∧ IsOpenEmbedding i ∧ (∀ ξ, i (S.coreMap hφ ξ) = (c ξ, j ξ)) ∧
        ∀ ξ, ∃ a : ℝ, 0 < a ∧
          (((j ξ : E), (0 : ℝ)), (0 : ℝ)) = a • A (S.toFan (S.doubled V₁ ξ.1)) := by
  have hcon := S.isConical_radius V₁ φ
  -- on the core the other coordinate is zero, and the direction is not
  have a0 : ∀ ξ, S.anglePart A (S.coreMap hφ ξ) = 0 := fun ξ ↦ by
    have h2 := S.apply_toFan_corePart (φ := (LinearMap.snd ℝ E ℝ) ∘ₗ
      (LinearMap.fst ℝ (E × ℝ) ℝ) ∘ₗ A.toLinearEquiv.toLinearMap) hη (S.doubled V₁ ξ.1)
    rw [S.corePart_doubled V₁] at h2
    exact h2
  have d0 : ∀ ξ, S.dirPart A (S.coreMap hφ ξ) ≠ 0 := fun ξ h ↦ by
    have h2 := S.apply_toFan_eq hA (S.coreMap hφ ξ)
    rw [h, a0 ξ] at h2
    have h3 : A (S.toFan (S.coreMap hφ ξ).1) = 0 := h2
    exact S.toFan_ne_zero V₁ φ _ (A.map_eq_zero_iff.1 h3)
  haveI : Nonempty V₁ := hne.to_subtype
  letI : Fintype V₁ := (Set.toFinite V₁).fintype
  obtain ⟨ξ₀⟩ : Nonempty (Realization (G.induce V₁)) := nonempty_realization _
  have x₀ : S.CoreNbhd V₁ φ := S.coreMap hφ ξ₀
  have s₀ : Metric.sphere (0 : E) 1 := ⟨_, normalized_mem (d0 ξ₀)⟩
  -- the embedding in the sphere
  let j : Realization (G.induce V₁) → Metric.sphere (0 : E) 1 := fun ξ ↦
    direction s₀ (S.dirPart A (S.coreMap hφ ξ))
  have j1 : ∀ ξ, (((j ξ : E), (0 : ℝ)), (0 : ℝ)) =
      ‖S.dirPart A (S.coreMap hφ ξ)‖⁻¹ • A (S.toFan (S.coreMap hφ ξ).1) := fun ξ ↦ by
    rw [S.apply_toFan_eq hA, a0 ξ]
    exact Prod.ext (Prod.ext (direction_val s₀ (d0 ξ)) (smul_zero _).symm) (smul_zero _).symm
  have pos : ∀ ξ, 0 < ‖S.dirPart A (S.coreMap hφ ξ)‖⁻¹ := fun ξ ↦
    inv_pos.2 (norm_pos_iff.2 (d0 ξ))
  have jc : Continuous j := (continuousOn_direction s₀).comp_continuous
    ((S.continuous_dirPart A).comp (S.continuous_coreMap hφ)) d0
  have ji : Function.Injective j := fun ξ ξ' e ↦ by
    have h2 : A (‖S.dirPart A (S.coreMap hφ ξ)‖⁻¹ • S.toFan (S.coreMap hφ ξ).1) =
        A (‖S.dirPart A (S.coreMap hφ ξ')‖⁻¹ • S.toFan (S.coreMap hφ ξ').1) := by
      rw [map_smul A, map_smul A, ← j1 ξ, ← j1 ξ', e]
    have h3 := congrArg (S.ofKernel hφ x₀) (A.injective h2)
    rw [S.ofKernel_smul hφ x₀ _ (pos ξ), S.ofKernel_smul hφ x₀ _ (pos ξ')] at h3
    exact (S.isEmbedding_coreMap hφ).injective h3
  haveI hK : CompactSpace (Realization (G.induce V₁)) := by
    refine isCompact_univ_iff.1 ((S.isEmbedding_coreMap hφ).isInducing.isCompact_iff.2 ?_)
    rw [image_univ, S.range_coreMap hφ]
    exact hcon.isCompact_core
  have je : IsClosedEmbedding j := jc.isClosedEmbedding ji
  -- the map to the circle, near the complex
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' je
    (⟨fun ξ ↦ (c ξ : ℂ), continuous_circle_coe.comp hc⟩ : C(Realization (G.induce V₁), ℂ))
  have hF' : ∀ ξ, F (j ξ) = (c ξ : ℂ) := fun ξ ↦ congrFun hF ξ
  have hU : IsOpen {s | F s ≠ 0} := isOpen_ne_fun F.continuous continuous_const
  have hC : ContinuousOn (fun s ↦ Circle.exp (Complex.arg (F s))) {s | F s ≠ 0} :=
    continuousOn_exp_arg.comp F.continuous.continuousOn fun _ h ↦ h
  let e₁ := S.polarChart hA hφ x₀ s₀
  let e₂ := twist hU hC
  have hs : ∀ ξ, S.coreMap hφ ξ ∈ (e₁.trans e₂).source ∧
      (e₁.trans e₂) (S.coreMap hφ ξ) = (c ξ, j ξ) := fun ξ ↦ by
    have v₁ : e₁ (S.coreMap hφ ξ) = (0, j ξ) := by
      refine Prod.ext ?_ rfl
      change ‖S.dirPart A (S.coreMap hφ ξ)‖⁻¹ * S.anglePart A (S.coreMap hφ ξ) = 0
      rw [a0 ξ, mul_zero]
    constructor
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨d0 ξ, ?_⟩
      change e₁ (S.coreMap hφ ξ) ∈ e₂.source
      rw [v₁]
      refine ⟨⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩, ?_⟩
      change F (j ξ) ≠ 0
      rw [hF' ξ]
      exact Circle.coe_ne_zero _
    · change e₂ (e₁ (S.coreMap hφ ξ)) = (c ξ, j ξ)
      rw [v₁]
      refine Prod.ext ?_ rfl
      change Circle.exp (Complex.arg (F (j ξ))) * Circle.exp 0 = c ξ
      rw [hF' ξ, Circle.exp_arg, Circle.exp_zero, mul_one]
  obtain ⟨i, hi, hi'⟩ := hcon.exists_openEmbedding (e₁.trans e₂) fun x hx ↦ by
    have h2 : x ∈ range (S.coreMap hφ) := by
      rw [S.range_coreMap hφ]
      exact hx
    obtain ⟨ξ, rfl⟩ := h2
    exact (hs ξ).1
  exact ⟨j, i, je.isEmbedding, hi, fun ξ ↦ (hi' _ (S.radius_coreMap hφ ξ)).trans (hs ξ).2,
    fun ξ ↦ ⟨_, pos ξ, j1 ξ⟩⟩

end Sphere

end

end SmoothAsphericalDimFour.Aspherical
