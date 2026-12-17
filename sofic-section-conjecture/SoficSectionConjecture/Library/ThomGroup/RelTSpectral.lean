/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.IntegralColumnPlaneSpectralShear

/-!
# Relative property (T): the spectral layer for an abstract abelian plane

After M. Kassabov, *Universal lattices and unbounded rank expanders*.
-/

@[expose] public section

namespace GroupApproximation.Full.A2ThomT

open WeakDual MeasureTheory
open RepresentedRootPlaneSpectralMeasure

noncomputable section

universe u w v

/-- An abelian plane in a group: an additive map from an additive group into the group. -/
structure RelTPlane (G : Type u) [Group G] (V : Type w) [AddCommGroup V] where
  /-- The plane element attached to a vector. -/
  vec : V → G
  vec_add : ∀ x y : V, vec (x + y) = vec x * vec y

namespace RelTPlane

variable {G : Type u} [Group G] {V : Type w} [AddCommGroup V] (Q : RelTPlane G V)

theorem vec_commute (x y : V) : Commute (Q.vec x) (Q.vec y) := by
  show Q.vec x * Q.vec y = Q.vec y * Q.vec x
  rw [← Q.vec_add, ← Q.vec_add, add_comm]

/-- The elements of the group conjugating the plane into itself. -/
def Normalizes (g : G) : Prop :=
  ∀ x : V, ∃ y : V, g * Q.vec x * g⁻¹ = Q.vec y

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The represented abelian plane in the complexification of an orthogonal representation. -/
def represented (rho : G →* (E ≃ₗᵢ[ℝ] E)) :
    RepresentedAbelianPlane G V (Complexification E) where
  rho := RealToComplexUnitaryRepresentation.complexifiedUnitaryRepresentation rho
  root := Q.vec
  root_commute := Q.vec_commute

noncomputable local instance relTPlaneCharacterMeasurableSpace (rho : G →* (E ≃ₗᵢ[ℝ] E)) :
    MeasurableSpace (characterSpace ℂ (Q.represented rho).algebra) :=
  borel _

local instance relTPlaneCharacterBorelSpace (rho : G →* (E ≃ₗᵢ[ℝ] E)) :
    BorelSpace (characterSpace ℂ (Q.represented rho).algebra) :=
  ⟨rfl⟩

/-- The spectral measure of the plane at a unit real vector. -/
def specMeasure (rho : G →* (E ≃ₗᵢ[ℝ] E)) (z : E) (hz : ‖z‖ = 1) :
    Measure (characterSpace ℂ (Q.represented rho).algebra) :=
  CommutativeStateSpectralMeasure.stateSpectralMeasure
    ((Q.represented rho).vectorState (Complexification.mk z 0)
      (IntegralColumnPlaneSpectralMeasure.norm_mk_zero_eq_one hz))

noncomputable local instance relTPlaneSpecMeasureIsFinite (rho : G →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) : IsFiniteMeasure (Q.specMeasure rho z hz) := by
  unfold RelTPlane.specMeasure
  infer_instance

variable (rho : G →* (E ≃ₗᵢ[ℝ] E))

/-! ### Coordinates and characters -/

theorem coordinate_add (x y : V) :
    (Q.represented rho).coordinate (x + y) =
      (Q.represented rho).coordinate x * (Q.represented rho).coordinate y := by
  apply Subtype.ext
  have hu : (Q.represented rho).rho (Q.vec (x + y)) =
      (Q.represented rho).rho (Q.vec x) * (Q.represented rho).rho (Q.vec y) := by
    rw [Q.vec_add, map_mul]
  exact congrArg (fun u : unitary (Complexification E →L[ℂ] Complexification E) ↦
    (u : Complexification E →L[ℂ] Complexification E)) hu

theorem chi_coordinate_add (chi : characterSpace ℂ (Q.represented rho).algebra) (x y : V) :
    chi ((Q.represented rho).coordinate (x + y)) =
      chi ((Q.represented rho).coordinate x) * chi ((Q.represented rho).coordinate y) := by
  rw [Q.coordinate_add rho, map_mul]

theorem norm_chi_coordinate (chi : characterSpace ℂ (Q.represented rho).algebra) (x : V) :
    ‖chi ((Q.represented rho).coordinate x)‖ = 1 := by
  have hunit : star ((Q.represented rho).coordinate x) * (Q.represented rho).coordinate x = 1 := by
    apply Subtype.ext
    change star (((Q.represented rho).rho (Q.vec x) :
        unitary (Complexification E →L[ℂ] Complexification E)) :
          Complexification E →L[ℂ] Complexification E) *
        ((Q.represented rho).rho (Q.vec x) :
          unitary (Complexification E →L[ℂ] Complexification E)) = 1
    exact ((Q.represented rho).rho (Q.vec x)).property.1
  have hmapped := congrArg (fun a : (Q.represented rho).algebra ↦ chi a) hunit
  rw [map_mul, map_star, map_one] at hmapped
  have hnorm := congrArg norm hmapped
  rw [norm_mul, norm_star, norm_one] at hnorm
  nlinarith [norm_nonneg (chi ((Q.represented rho).coordinate x))]

theorem continuous_chi_coordinate (x : V) :
    Continuous (fun chi : characterSpace ℂ (Q.represented rho).algebra ↦
      chi ((Q.represented rho).coordinate x)) :=
  ((gelfandStarTransform (Q.represented rho).algebra)
    ((Q.represented rho).coordinate x)).continuous

/-! ### The dual action of a normalizing element -/

theorem forward (g : G) (hg : Q.Normalizes g) :
    ∀ x : (Q.represented rho).algebra,
      Unitary.conjStarAlgAut ℂ (Complexification E →L[ℂ] Complexification E)
        ((Q.represented rho).rho g) x.1 ∈ (Q.represented rho).algebra := by
  apply IntegralColumnPlaneSpectralShear.conj_mem_algebra_of_generators_mem
  intro i
  obtain ⟨j, hj⟩ := hg i
  change Unitary.conjStarAlgAut ℂ (Complexification E →L[ℂ] Complexification E)
      ((Q.represented rho).rho g)
      ((Q.represented rho).rho (Q.vec i) :
        Complexification E →L[ℂ] Complexification E) ∈ (Q.represented rho).algebra
  rw [CommutativeCStarCovariance.conjStarAlgAut_representation_apply, hj]
  exact ((Q.represented rho).coordinate j).property

theorem star_rho (g : G) :
    star ((Q.represented rho).rho g) = (Q.represented rho).rho g⁻¹ := by
  rw [Unitary.star_eq_inv, ← map_inv]

theorem backward (g : G) (hg : Q.Normalizes g⁻¹) :
    ∀ x : (Q.represented rho).algebra,
      (Unitary.conjStarAlgAut ℂ (Complexification E →L[ℂ] Complexification E)
        ((Q.represented rho).rho g)).symm x.1 ∈ (Q.represented rho).algebra := by
  rw [Unitary.conjStarAlgAut_symm, Q.star_rho rho g]
  exact Q.forward rho g⁻¹ hg

/-- The dual action of a normalizing element on the characters of the plane algebra. -/
def dual (g : G) (hg : Q.Normalizes g) (hg' : Q.Normalizes g⁻¹) :
    characterSpace ℂ (Q.represented rho).algebra ≃ᵐ
      characterSpace ℂ (Q.represented rho).algebra :=
  (CommutativeCStarCovariance.characterHomeomorph (Q.represented rho).algebra
    ((Q.represented rho).rho g) (Q.forward rho g hg) (Q.backward rho g hg')).toMeasurableEquiv

/-- If `g · vec x · g⁻¹ = vec y`, the dual action evaluates at `vec x` as the original character
evaluates at `vec y`. -/
theorem dual_coordinate (g : G) (hg : Q.Normalizes g) (hg' : Q.Normalizes g⁻¹) (x y : V)
    (hxy : g * Q.vec x * g⁻¹ = Q.vec y)
    (chi : characterSpace ℂ (Q.represented rho).algebra) :
    Q.dual rho g hg hg' chi ((Q.represented rho).coordinate x) =
      chi ((Q.represented rho).coordinate y) := by
  show chi (CommutativeCStarCovariance.restrictConjStarAlgEquiv (Q.represented rho).algebra
      ((Q.represented rho).rho g) (Q.forward rho g hg) (Q.backward rho g hg')
      ((Q.represented rho).coordinate x)) = chi ((Q.represented rho).coordinate y)
  refine congrArg (fun t : (Q.represented rho).algebra ↦ chi t) ?_
  apply Subtype.ext
  rw [CommutativeCStarCovariance.restrictConjStarAlgEquiv_coe]
  change Unitary.conjStarAlgAut ℂ (Complexification E →L[ℂ] Complexification E)
      ((Q.represented rho).rho g)
      ((Q.represented rho).rho (Q.vec x) : Complexification E →L[ℂ] Complexification E) =
    ((Q.represented rho).rho (Q.vec y) : Complexification E →L[ℂ] Complexification E)
  rw [CommutativeCStarCovariance.conjStarAlgAut_representation_apply, hxy]

/-- Kassabov's quadratic quasi-invariance of the spectral measure under the dual action. -/
theorem dual_quasiInvariant (z : E) (hz : ‖z‖ = 1) (g : G) (hg : Q.Normalizes g)
    (hg' : Q.Normalizes g⁻¹) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hmove : ‖rho g z - z‖ ≤ delta) :
    KassabovBorelMeasureInequalities.MeasurableQuasiInvariantAtScale
      (Q.specMeasure rho z hz) delta (Q.dual rho g hg hg') := by
  apply RepresentedRootPlaneSpectralQuasiInvariant.measurableQuasiInvariantAtScale_characterHomeomorph
    (Q.represented rho) (Complexification.mk z 0)
    (IntegralColumnPlaneSpectralMeasure.norm_mk_zero_eq_one hz)
    ((Q.represented rho).rho g) (Q.forward rho g hg) (Q.backward rho g hg') hdelta
  change ‖RealToComplexUnitaryRepresentation.complexifiedOperatorRepresentation
      rho g (Complexification.mk z 0) - Complexification.mk z 0‖ ≤ delta
  rw [RealToComplexUnitaryRepresentation.norm_complexified_displacement_mk_zero]
  exact hmove

/-! ### Displacement and mass -/

/-- The spectral identity: squared character displacement integrates to squared displacement. -/
theorem integral_displacement_sq (z : E) (hz : ‖z‖ = 1) (x : V) :
    ∫ chi, ‖chi ((Q.represented rho).coordinate x) - 1‖ ^ 2 ∂(Q.specMeasure rho z hz) =
      ‖rho (Q.vec x) z - z‖ ^ 2 := by
  have hspectral :=
    RepresentedRootPlaneSpectralMeasure.integral_coordinate_displacement_sq
      (Q.represented rho) (Complexification.mk z 0)
      (IntegralColumnPlaneSpectralMeasure.norm_mk_zero_eq_one hz) x
  unfold RelTPlane.specMeasure
  rw [hspectral]
  exact congrArg (fun t : ℝ ↦ t ^ 2)
    (RealToComplexUnitaryRepresentation.norm_complexified_displacement_mk_zero rho (Q.vec x) z)

/-- The squared displacement by `vec x` is at most four times the mass of a measurable set
containing every character that is nontrivial at `vec x`. -/
theorem displacement_sq_le (z : E) (hz : ‖z‖ = 1) (x : V)
    (S : Set (characterSpace ℂ (Q.represented rho).algebra)) (hS : MeasurableSet S)
    (hsub : ∀ chi : characterSpace ℂ (Q.represented rho).algebra,
      chi ((Q.represented rho).coordinate x) ≠ 1 → chi ∈ S) :
    ‖rho (Q.vec x) z - z‖ ^ 2 ≤ 4 * (Q.specMeasure rho z hz).real S := by
  have hcont : Continuous (fun chi : characterSpace ℂ (Q.represented rho).algebra ↦
      ‖chi ((Q.represented rho).coordinate x) - 1‖ ^ 2) :=
    (((Q.continuous_chi_coordinate rho x).sub continuous_const).norm).pow 2
  have hint1 : Integrable (fun chi : characterSpace ℂ (Q.represented rho).algebra ↦
      ‖chi ((Q.represented rho).coordinate x) - 1‖ ^ 2) (Q.specMeasure rho z hz) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (S.indicator fun _ ↦ (4 : ℝ)) (Q.specMeasure rho z hz) :=
    (integrable_const (4 : ℝ)).indicator hS
  have hpoint : ∀ chi : characterSpace ℂ (Q.represented rho).algebra,
      ‖chi ((Q.represented rho).coordinate x) - 1‖ ^ 2 ≤ S.indicator (fun _ ↦ (4 : ℝ)) chi := by
    intro chi
    by_cases hchi : chi ∈ S
    · rw [Set.indicator_of_mem hchi]
      have hnorm := Q.norm_chi_coordinate rho chi x
      have hle : ‖chi ((Q.represented rho).coordinate x) - 1‖ ≤ 2 := by
        calc ‖chi ((Q.represented rho).coordinate x) - 1‖ ≤
            ‖chi ((Q.represented rho).coordinate x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hnorm, norm_one]; norm_num
      nlinarith [norm_nonneg (chi ((Q.represented rho).coordinate x) - 1)]
    · rw [Set.indicator_of_notMem hchi]
      have hone : chi ((Q.represented rho).coordinate x) = 1 := by
        by_contra hne
        exact hchi (hsub chi hne)
      rw [hone, sub_self, norm_zero]
      norm_num
  have hmono := integral_mono hint1 hint2 hpoint
  rw [integral_indicator_const (4 : ℝ) hS, smul_eq_mul, mul_comm] at hmono
  rw [← Q.integral_displacement_sq rho z hz x]
  exact hmono

end RelTPlane

end

end GroupApproximation.Full.A2ThomT
