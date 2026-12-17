/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.IntegralColumnPlaneClosure
public import SoficSectionConjecture.Library.PropertyT.IntegralColumnPlaneSpectralMassBound
public import SoficSectionConjecture.Library.SL3.SL3ElementaryGeneration
public import SoficSectionConjecture.Library.ThomGroup.Blocks
public import SoficSectionConjecture.Library.ThomGroup.RelTLaurent

/-!
# Property (T) of the integral matrices with blocks `1, 3, 1`

`thomG0 ℤ` is the group of integral matrices

```
1 u d
0 A v        A ∈ SL_3(ℤ), u, v ∈ ℤ³, d ∈ ℤ.
0 0 1
```

It has property (T): `hasKazhdanPropertyT_thomG0_int`. For a similar group of matrices, with four
blocks and over `ℤ[1/p]`, this is Proposition 2.7 of Y. de Cornulier, *Finitely presentable,
non-Hopfian groups with Kazhdan's Property (T) and infinite outer automorphism group*
(arXiv:math/0502140v4). The proof here is another one. It uses property (T) of the elementary groups of rank at least `3` over finitely generated rings, here
used for `ℤ` only (`hasKazhdanPropertyT_sl3_int`; the group is `SL_3(ℤ)`), the transfer from the
pair `(ℤ³ ⋊ SL_3(ℤ), ℤ³)` to the kernel of the block map (`hasRelativePropertyT_thomG0_ker`), and
the spectral measure of an abelian plane.

What is added here is relative property (T) of the pair `(ℤ³ ⋊ SL_3(ℤ), ℤ³)`
(`isRelativeKazhdanPair_int`), by the argument of M. Burger and Y. Shalom on one coordinate plane
`ℤ²`: the spectral measure of the plane lives on the torus; the two unit shears and their inverses
move it little; hence it has little mass outside `0`, by Kassabov's estimate
`total_mass_le_of_four_shear_quasiInvariant`.
-/

@[expose] public section

namespace SoficSectionConjecture

open GroupApproximation GroupApproximation.Full.A2ThomT GroupApproximation.Full.A2Endpoint
open WeakDual MeasureTheory Set
open KassabovRankZeroTorusGeometry

noncomputable section

universe u v

attribute [local instance] RelTPlane.relTPlaneCharacterMeasurableSpace
  RelTPlane.relTPlaneCharacterBorelSpace RelTPlane.relTPlaneSpecMeasureIsFinite

/-! ### The angles of a character -/

section Angles

variable {G : Type u} [Group G] (Q : RelTPlane G (ℤ × ℤ)) {E : Type v} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] (rho : G →* (E ≃ₗᵢ[ℝ] E))

/-- The value of a character of the plane at a vector, as a point of the unit circle. -/
def charCircle (x : ℤ × ℤ) (chi : characterSpace ℂ (Q.represented rho).algebra) : Circle :=
  ⟨chi ((Q.represented rho).coordinate x),
    mem_sphere_zero_iff_norm.mpr (Q.norm_chi_coordinate rho chi x)⟩

theorem charCircle_coe (x : ℤ × ℤ) (chi : characterSpace ℂ (Q.represented rho).algebra) :
    (charCircle Q rho x chi : ℂ) = chi ((Q.represented rho).coordinate x) := rfl

/-- The angle of a character of the plane at a vector. -/
def charAngle (x : ℤ × ℤ) (chi : characterSpace ℂ (Q.represented rho).algebra) :
    AddCircle (1 : ℝ) :=
  (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm (charCircle Q rho x chi)

theorem charAngle_toCircle (x : ℤ × ℤ) (chi : characterSpace ℂ (Q.represented rho).algebra) :
    (charAngle Q rho x chi).toCircle = charCircle Q rho x chi := by
  rw [← AddCircle.homeomorphCircle_apply]
  exact (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).apply_symm_apply _

theorem continuous_charAngle (x : ℤ × ℤ) : Continuous (charAngle Q rho x) := by
  refine (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm.continuous.comp ?_
  exact (Q.continuous_chi_coordinate rho x).subtype_mk _

theorem charAngle_eq_of_coordinate_eq {x y : ℤ × ℤ}
    {chi chi' : characterSpace ℂ (Q.represented rho).algebra}
    (h : chi' ((Q.represented rho).coordinate x) = chi ((Q.represented rho).coordinate y)) :
    charAngle Q rho x chi' = charAngle Q rho y chi := by
  apply AddCircle.injective_toCircle (by norm_num)
  rw [charAngle_toCircle, charAngle_toCircle]
  exact Circle.ext h

theorem charAngle_add (x y : ℤ × ℤ) (chi : characterSpace ℂ (Q.represented rho).algebra) :
    charAngle Q rho (x + y) chi = charAngle Q rho x chi + charAngle Q rho y chi := by
  apply AddCircle.injective_toCircle (by norm_num)
  rw [charAngle_toCircle, AddCircle.toCircle_add, charAngle_toCircle, charAngle_toCircle]
  apply Circle.ext
  rw [Circle.coe_mul]
  exact Q.chi_coordinate_add rho chi x y

/-- The angles of a character depend additively on the vector. -/
def charAngleHom (chi : characterSpace ℂ (Q.represented rho).algebra) :
    ℤ × ℤ →+ AddCircle (1 : ℝ) :=
  AddMonoidHom.mk' (fun x ↦ charAngle Q rho x chi) fun x y ↦ charAngle_add Q rho x y chi

theorem charAngle_neg (x : ℤ × ℤ) (chi : characterSpace ℂ (Q.represented rho).algebra) :
    charAngle Q rho (-x) chi = -charAngle Q rho x chi :=
  map_neg (charAngleHom Q rho chi) x

/-- The angles at the two unit vectors: a point of the torus. -/
def torusPoint (chi : characterSpace ℂ (Q.represented rho).algebra) : Torus :=
  (charAngle Q rho (1, 0) chi, charAngle Q rho (0, 1) chi)

theorem continuous_torusPoint : Continuous (torusPoint Q rho) :=
  (continuous_charAngle Q rho (1, 0)).prodMk (continuous_charAngle Q rho (0, 1))

/-- A character with trivial angles is trivial. -/
theorem coordinate_eq_one_of_torusPoint (chi : characterSpace ℂ (Q.represented rho).algebra)
    (h : torusPoint Q rho chi = (0, 0)) (x : ℤ × ℤ) :
    chi ((Q.represented rho).coordinate x) = 1 := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hx : x = x.1 • ((1, 0) : ℤ × ℤ) + x.2 • ((0, 1) : ℤ × ℤ) := by
    ext <;> simp
  have h3 : charAngle Q rho x chi = 0 := by
    change charAngleHom Q rho chi x = 0
    rw [hx, map_add, map_zsmul, map_zsmul]
    change x.1 • charAngle Q rho (1, 0) chi + x.2 • charAngle Q rho (0, 1) chi = 0
    rw [h1, h2, smul_zero, smul_zero, add_zero]
  have h4 := charAngle_toCircle Q rho x chi
  rw [h3, AddCircle.toCircle_zero] at h4
  exact (congrArg (fun w : Circle ↦ (w : ℂ)) h4).symm

end Angles

/-! ### The spectral measure on the torus -/

section Shears

variable {G : Type u} [Group G] (Q : RelTPlane G (ℤ × ℤ)) {E : Type v} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] (rho : G →* (E ≃ₗᵢ[ℝ] E))

/-- An element which acts on the plane as `A`, and moves the unit vector `z` by at most `δ`, moves
the measure on the torus little under the corresponding map of the torus. -/
theorem torus_quasiInvariant (z : E) (hz : ‖z‖ = 1) (g : G) (A A' : ℤ × ℤ → ℤ × ℤ)
    (hA : ∀ x, g * Q.vec x * g⁻¹ = Q.vec (A x)) (hA' : ∀ x, g⁻¹ * Q.vec x * g⁻¹⁻¹ = Q.vec (A' x))
    (T : Torus ≃ᵐ Torus)
    (hT : ∀ chi, (charAngle Q rho (A (1, 0)) chi, charAngle Q rho (A (0, 1)) chi) =
      T (torusPoint Q rho chi)) {δ : ℝ} (hδ : 0 ≤ δ) (hmove : ‖rho g z - z‖ ≤ δ) :
    KassabovBorelMeasureInequalities.MeasurableQuasiInvariantAtScale
      (Measure.map (torusPoint Q rho) (Q.specMeasure rho z hz)) δ T := by
  have hg : Q.Normalizes g := fun x ↦ ⟨_, hA x⟩
  have hg' : Q.Normalizes g⁻¹ := fun x ↦ ⟨_, hA' x⟩
  refine IntegralColumnPlaneSpectralTorus.measurableQuasiInvariantAtScale_map_of_semiconj
    (Q.specMeasure rho z hz) δ (torusPoint Q rho) (continuous_torusPoint Q rho).measurable
    (Q.dual rho g hg hg') T ?_ (Q.dual_quasiInvariant rho z hz g hg hg' hδ hmove)
  intro chi
  rw [← hT chi]
  exact Prod.ext
    (charAngle_eq_of_coordinate_eq Q rho (Q.dual_coordinate rho g hg hg' _ _ (hA _) chi))
    (charAngle_eq_of_coordinate_eq Q rho (Q.dual_coordinate rho g hg hg' _ _ (hA _) chi))

/-- A vector which moves `z` little gives little mass to the characters far from `0` in its
direction. -/
theorem two_mul_measureReal_le (z : E) (hz : ‖z‖ = 1) (x : ℤ × ℤ) (S : Set Torus)
    (hS : MeasurableSet S) (hsub : ∀ chi, torusPoint Q rho chi ∈ S →
      (1 / 4 : ℝ) ≤ |centeredRepresentative (charAngle Q rho x chi)|) {δ : ℝ}
    (hmove : ‖rho (Q.vec x) z - z‖ ≤ δ) :
    (Measure.map (torusPoint Q rho) (Q.specMeasure rho z hz)).real S ≤ δ ^ 2 / 2 := by
  have hS' : MeasurableSet (torusPoint Q rho ⁻¹' S) :=
    hS.preimage (continuous_torusPoint Q rho).measurable
  have hint1 : Integrable (fun chi : characterSpace ℂ (Q.represented rho).algebra ↦
      ‖chi ((Q.represented rho).coordinate x) - 1‖ ^ 2) (Q.specMeasure rho z hz) :=
    ((((Q.continuous_chi_coordinate rho x).sub continuous_const).norm).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable ((torusPoint Q rho ⁻¹' S).indicator fun _ ↦ (2 : ℝ))
      (Q.specMeasure rho z hz) := (integrable_const (2 : ℝ)).indicator hS'
  have hpoint : ∀ chi : characterSpace ℂ (Q.represented rho).algebra,
      (torusPoint Q rho ⁻¹' S).indicator (fun _ ↦ (2 : ℝ)) chi ≤
        ‖chi ((Q.represented rho).coordinate x) - 1‖ ^ 2 := by
    intro chi
    by_cases hchi : chi ∈ torusPoint Q rho ⁻¹' S
    · rw [indicator_of_mem hchi]
      have h1 := IntegralColumnPlaneSpectralMassBound.two_le_norm_toCircle_sub_one_sq_of_one_fourth_le_abs_centered
        _ (hsub chi hchi)
      rw [charAngle_toCircle, charCircle_coe] at h1
      exact h1
    · rw [indicator_of_notMem hchi]
      exact sq_nonneg _
  have hmono := integral_mono hint2 hint1 hpoint
  rw [integral_indicator_const (2 : ℝ) hS', smul_eq_mul, Q.integral_displacement_sq rho z hz x]
    at hmono
  have h1 : (Measure.map (torusPoint Q rho) (Q.specMeasure rho z hz)).real S =
      (Q.specMeasure rho z hz).real (torusPoint Q rho ⁻¹' S) :=
    map_measureReal_apply (continuous_torusPoint Q rho).measurable hS
  have h2 : ‖rho (Q.vec x) z - z‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmove 2
  rw [h1]
  linarith

/-- **One plane.** If the unit shears of the plane `ℤ²` and its two unit vectors move a unit vector
by at most `δ`, then every vector of the plane moves it by at most `11 δ`. -/
theorem norm_vec_displacement_le (up low : G)
    (hup : ∀ a b : ℤ, up * Q.vec (a, b) * up⁻¹ = Q.vec (a + b, b))
    (hlow : ∀ a b : ℤ, low * Q.vec (a, b) * low⁻¹ = Q.vec (a, b + a))
    (z : E) (hz : ‖z‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : ‖rho up z - z‖ ≤ δ)
    (h2 : ‖rho low z - z‖ ≤ δ) (h3 : ‖rho (Q.vec (1, 0)) z - z‖ ≤ δ)
    (h4 : ‖rho (Q.vec (0, 1)) z - z‖ ≤ δ) (x : ℤ × ℤ) :
    ‖rho (Q.vec x) z - z‖ ≤ 11 * δ := by
  have hup' : ∀ x : ℤ × ℤ, up⁻¹ * Q.vec x * up⁻¹⁻¹ = Q.vec (x.1 - x.2, x.2) := by
    rintro ⟨a, b⟩
    have h := hup (a - b) b
    rw [sub_add_cancel] at h
    change up⁻¹ * Q.vec (a, b) * up⁻¹⁻¹ = Q.vec (a - b, b)
    rw [← h]
    group
  have hlow' : ∀ x : ℤ × ℤ, low⁻¹ * Q.vec x * low⁻¹⁻¹ = Q.vec (x.1, x.2 - x.1) := by
    rintro ⟨a, b⟩
    have h := hlow a (b - a)
    rw [sub_add_cancel] at h
    change low⁻¹ * Q.vec (a, b) * low⁻¹⁻¹ = Q.vec (a, b - a)
    rw [← h]
    group
  have hinv : ∀ g : G, ‖rho g z - z‖ ≤ δ → ‖rho g⁻¹ z - z‖ ≤ δ := fun g hg ↦ by
    rw [IntegralCharacterMass.norm_inv_displacement]
    exact hg
  have hinvinv : ∀ g : G, (∀ (A : ℤ × ℤ → ℤ × ℤ), (∀ x, g * Q.vec x * g⁻¹ = Q.vec (A x)) →
      ∀ x, g⁻¹⁻¹ * Q.vec x * g⁻¹⁻¹⁻¹ = Q.vec (A x)) := by
    intro g A hA x
    simpa only [inv_inv] using hA x
  have hneg : ∀ chi, charAngle Q rho (1, -1) chi =
      charAngle Q rho (1, 0) chi - charAngle Q rho (0, 1) chi := by
    intro chi
    have h : ((1, -1) : ℤ × ℤ) = (1, 0) + -(0, 1) := by ext <;> simp
    rw [h, charAngle_add, charAngle_neg, sub_eq_add_neg]
  have hneg' : ∀ chi, charAngle Q rho (-1, 1) chi =
      charAngle Q rho (0, 1) chi - charAngle Q rho (1, 0) chi := by
    intro chi
    have h : ((-1, 1) : ℤ × ℤ) = (0, 1) + -(1, 0) := by ext <;> simp
    rw [h, charAngle_add, charAngle_neg, sub_eq_add_neg]
  have hsum : ∀ chi, charAngle Q rho (1, 1) chi =
      charAngle Q rho (1, 0) chi + charAngle Q rho (0, 1) chi := by
    intro chi
    have h : ((1, 1) : ℤ × ℤ) = (1, 0) + (0, 1) := by ext <;> simp
    rw [h, charAngle_add]
  set mu : Measure Torus := Measure.map (torusPoint Q rho) (Q.specMeasure rho z hz) with hmu
  haveI : IsFiniteMeasure mu := Measure.isFiniteMeasure_map _ _
  have q21Plus : KassabovBorelMeasureInequalities.MeasurableQuasiInvariantAtScale mu δ g21Plus := by
    refine torus_quasiInvariant Q rho z hz up (fun x ↦ (x.1 + x.2, x.2)) _
      (fun x ↦ hup x.1 x.2) hup' measurableEquivG21Plus ?_ hδ h1
    intro chi
    change (charAngle Q rho (1 + 0, 0) chi, charAngle Q rho (0 + 1, 1) chi) =
      (charAngle Q rho (1, 0) chi, charAngle Q rho (1, 0) chi + charAngle Q rho (0, 1) chi)
    rw [add_zero, zero_add, hsum]
  have q21Minus : KassabovBorelMeasureInequalities.MeasurableQuasiInvariantAtScale mu δ
      g21Minus := by
    refine torus_quasiInvariant Q rho z hz up⁻¹ (fun x ↦ (x.1 - x.2, x.2)) _
      hup' (hinvinv up (fun x ↦ (x.1 + x.2, x.2)) fun x ↦ hup x.1 x.2)
      measurableEquivG21Minus ?_ hδ (hinv up h1)
    intro chi
    change (charAngle Q rho (1 - 0, 0) chi, charAngle Q rho (0 - 1, 1) chi) =
      (charAngle Q rho (1, 0) chi, charAngle Q rho (0, 1) chi - charAngle Q rho (1, 0) chi)
    rw [sub_zero, zero_sub, hneg']
  have q12Plus : KassabovBorelMeasureInequalities.MeasurableQuasiInvariantAtScale mu δ g12Plus := by
    refine torus_quasiInvariant Q rho z hz low (fun x ↦ (x.1, x.2 + x.1)) _
      (fun x ↦ hlow x.1 x.2) hlow' measurableEquivG12Plus ?_ hδ h2
    intro chi
    change (charAngle Q rho (1, 0 + 1) chi, charAngle Q rho (0, 1 + 0) chi) =
      (charAngle Q rho (1, 0) chi + charAngle Q rho (0, 1) chi, charAngle Q rho (0, 1) chi)
    rw [add_zero, zero_add, hsum]
  have q12Minus : KassabovBorelMeasureInequalities.MeasurableQuasiInvariantAtScale mu δ
      g12Minus := by
    refine torus_quasiInvariant Q rho z hz low⁻¹ (fun x ↦ (x.1, x.2 - x.1)) _
      hlow' (hinvinv low (fun x ↦ (x.1, x.2 + x.1)) fun x ↦ hlow x.1 x.2)
      measurableEquivG12Minus ?_ hδ (hinv low h2)
    intro chi
    change (charAngle Q rho (1, 0 - 1) chi, charAngle Q rho (0, 1 - 0) chi) =
      (charAngle Q rho (1, 0) chi - charAngle Q rho (0, 1) chi, charAngle Q rho (0, 1) chi)
    rw [sub_zero, zero_sub, hneg]
  have hmass := IntegralColumnPlaneSpectralCoreBound.total_mass_le_of_four_shear_quasiInvariant mu hδ
    (two_mul_measureReal_le Q rho z hz (1, 0) verticalOuter measurableSet_verticalOuter
      (fun chi hchi ↦ hchi) h3)
    (two_mul_measureReal_le Q rho z hz (0, 1) horizontalOuter measurableSet_horizontalOuter
      (fun chi hchi ↦ hchi) h4)
    q12Plus q12Minus q21Plus q21Minus
  have hS : MeasurableSet (univ \ {((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))}) :=
    MeasurableSet.univ.diff (measurableSet_singleton _)
  have hdisp := Q.displacement_sq_le rho z hz x
    (torusPoint Q rho ⁻¹' (univ \ {(0, 0)}))
    (hS.preimage (continuous_torusPoint Q rho).measurable) (fun chi hchi ↦
      ⟨mem_univ _, fun h ↦ hchi (coordinate_eq_one_of_torusPoint Q rho chi h x)⟩)
  rw [hmu, map_measureReal_apply (continuous_torusPoint Q rho).measurable hS] at hmass
  have hsqrt : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsqrt0 : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg _
  have hsqrt1 : Real.sqrt 10 ≤ 4 := by nlinarith
  have hconst : (2 + Real.sqrt 10) ^ 2 ≤ 30 := by nlinarith
  have hfinal : ‖rho (Q.vec x) z - z‖ ^ 2 ≤ (11 * δ) ^ 2 := by
    have h5 : (2 + Real.sqrt 10) ^ 2 * δ ^ 2 ≤ 30 * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hconst (sq_nonneg δ)
    nlinarith [sq_nonneg δ]
  exact le_of_sq_le_sq hfinal (by positivity)

end Shears

/-! ### Relative property (T) of `(ℤ³ ⋊ SL_3(ℤ), ℤ³)` -/

/-- The coordinate plane `(a, b) ↦ a eᵢ + b eⱼ` of `ℤ³`. -/
def intPlane (i j : Fin 3) : RelTPlane (RelTSemi ℤ) (ℤ × ℤ) where
  vec x := planeVec i j x.1 x.2
  vec_add x y := planeVec_add i j x.1 x.2 y.1 y.2

/-- The generators: the two unit shears and the two unit vectors of the planes `(eᵢ, eᵢ₊₁)`. -/
def intGen (i : Fin 3) (b₁ b₂ : Bool) : RelTSemi ℤ :=
  bif b₁ then
    (bif b₂ then planeShear i (i + 1) (fin3_ne_succ i) 1
    else planeShear (i + 1) i (fin3_ne_succ i).symm 1)
  else
    (bif b₂ then planeVec i (i + 1) 1 0 else planeVec i (i + 1) 0 1)

/-- **Relative property (T) of the pair `(ℤ³ ⋊ SL_3(ℤ), ℤ³)`.** -/
theorem isRelativeKazhdanPair_int :
    ∃ (Q : Finset (RelTSemi ℤ)) (ε : ℝ), IsRelativeKazhdanPair.{0, v} (RelTSemi ℤ)
      (SemidirectProductKazhdan.normalCopy (relTActionHom ℤ)) Q ε := by
  have hfin := Set.finite_range fun t : Fin 3 × Bool × Bool ↦ intGen t.1 t.2.1 t.2.2
  refine ⟨hfin.toFinset, 1 / 132,
    isRelativeKazhdanPair_of_displacement _ _ (by norm_num) ?_⟩
  intro E _ _ _ ρ x hx hnear
  have hgen : ∀ (i : Fin 3) (b₁ b₂ : Bool), ‖ρ (intGen i b₁ b₂) x - x‖ ≤ 1 / 132 := by
    intro i b₁ b₂
    have h := hnear (intGen i b₁ b₂) (hfin.mem_toFinset.mpr ⟨(i, b₁, b₂), rfl⟩)
    exact h.le
  have hplane : ∀ (i : Fin 3) (a : ℤ),
      ‖ρ (SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i a))) x - x‖ ≤
        11 * (1 / 132) := by
    intro i a
    have h1 := norm_vec_displacement_le (intPlane i (i + 1)) ρ
      (planeShear i (i + 1) (fin3_ne_succ i) 1) (planeShear (i + 1) i (fin3_ne_succ i).symm 1)
      (fun a b ↦ by
        have h := planeShear_conj (fin3_ne_succ i) (1 : ℤ) a b
        rw [one_mul] at h
        exact h)
      (fun a b ↦ by
        have h := planeShear_conj_low (fin3_ne_succ i) (1 : ℤ) a b
        rw [one_mul] at h
        exact h)
      x hx (by norm_num : (0 : ℝ) ≤ 1 / 132) (hgen i true true) (hgen i true false)
      (hgen i false true) (hgen i false false) (a, 0)
    have h2 : (intPlane i (i + 1)).vec (a, 0) =
        SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i a)) :=
      planeVec_zero_right i (i + 1) a
    rw [h2] at h1
    exact h1
  intro g hg
  rw [← SemidirectProductKazhdan.inl_left_eq_of_mem_normalCopy hg, ← ofAdd_toAdd g.left]
  rw [inl_ofAdd_eq_prod (RingHom.id ℤ) (RingHom.id ℤ) (Multiplicative.toAdd g.left)
    (Multiplicative.toAdd g.left) (fun _ ↦ 0) (fun k ↦ by simp)]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (hplane 0 (Multiplicative.toAdd g.left 0)) (hplane 0 0))
    (hplane 1 (Multiplicative.toAdd g.left 1))) (hplane 1 0))
    (hplane 2 (Multiplicative.toAdd g.left 2))) (hplane 2 0)
  refine (relT_norm_map_mul6_sub_le ρ x _ _ _ _ _ _).trans (hsum.trans ?_)
  norm_num

/-! ### Property (T) of `SL_3(ℤ)` -/

theorem det_eq_one_of_mem_elementaryGroup {u : (Matrix (Fin 3) (Fin 3) ℤ)ˣ}
    (hu : u ∈ elementaryGroup (Fin 3) ℤ) : (u : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := by
  have hle : elementaryGroup (Fin 3) ℤ ≤
      (Units.map (Matrix.detMonoidHom : Matrix (Fin 3) (Fin 3) ℤ →* ℤ)).ker := by
    rw [elementaryGroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, a, rfl⟩
    exact MonoidHom.mem_ker.mpr (Units.ext (Matrix.det_transvection_of_ne i j hij a))
  exact congrArg Units.val (MonoidHom.mem_ker.mp (hle hu))

/-- Products of elementary matrices, as elements of `SL_3(ℤ)`. -/
def elementaryToSL3 : elementaryGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ where
  toFun u := ⟨u.1.1, det_eq_one_of_mem_elementaryGroup u.2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Integral matrices of determinant `1` are products of elementary matrices. -/
theorem elementaryToSL3_surjective : Function.Surjective elementaryToSL3 := by
  refine MonoidHom.range_eq_top.mp (top_le_iff.mp ?_)
  rw [← SL3ElementaryGeneration.closure_range_elem_eq_top, Subgroup.closure_le]
  rintro _ ⟨k, rfl⟩
  have h : ∃ (i j : Fin 3) (_ : i ≠ j),
      (LiteralP13MatrixModel.elem k : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection i j 1 := by
    fin_cases k
    exacts [⟨0, 1, by decide, by decide⟩, ⟨0, 2, by decide, by decide⟩,
      ⟨1, 0, by decide, by decide⟩, ⟨1, 2, by decide, by decide⟩,
      ⟨2, 0, by decide, by decide⟩, ⟨2, 1, by decide, by decide⟩]
  obtain ⟨i, j, hij, h⟩ := h
  exact ⟨⟨elementaryUnit i j hij 1, elementaryUnit_mem i j hij 1⟩, Subtype.ext h.symm⟩

/-- **Kazhdan's theorem: `SL_3(ℤ)` has property (T).** The proof goes through the theorem of
M. Ershov and A. Jaikin-Zapirain on elementary groups (Invent. Math. 179 (2010), 303-347). -/
theorem hasKazhdanPropertyT_sl3_int :
    HasKazhdanPropertyT.{0, 0} (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
  HasKazhdanPropertyT.of_surjective elementaryToSL3 elementaryToSL3_surjective
    (IntegralColumnPlaneClosure.finitelyGeneratedRingGeneralRankElementaryPropertyT ℤ
      ((isFinitelyGeneratedRing_iff_finiteType_int ℤ).mpr inferInstance) 3 le_rfl)

/-- **The group of integral matrices with blocks `1, 3, 1` has property (T).** -/
theorem hasKazhdanPropertyT_thomG0_int : HasKazhdanPropertyT.{0, 0} (thomG0 ℤ) := by
  have hrel : HasRelativePropertyT.{0, 0} (RelTSemi ℤ)
      (SemidirectProductKazhdan.normalCopy (relTActionHom ℤ)) := by
    obtain ⟨Q, ε, hQ⟩ := isRelativeKazhdanPair_int.{0}
    exact ⟨Q, ε, hQ⟩
  exact hasKazhdanPropertyT_of_relative_of_surjective (thomBlockHom ℤ) thomBlockHom_surjective
    (hasRelativePropertyT_thomG0_ker (relTActionHom ℤ) (fun _ _ ↦ rfl) hrel)
    hasKazhdanPropertyT_sl3_int

end

end SoficSectionConjecture
