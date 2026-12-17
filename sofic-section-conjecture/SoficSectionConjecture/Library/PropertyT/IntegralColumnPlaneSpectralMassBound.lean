/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.IntegralColumnPlaneSpectralCoreBound

/-!
# Scalar spectral mass bound for the integral column plane

After M. Kassabov, *Universal lattices and unbounded rank expanders*.
-/

@[expose] public section

namespace GroupApproximation
namespace IntegralColumnPlaneSpectralMassBound

open MeasureTheory Set WeakDual
open IntegralCharacterMass IntegralColumnPlaneSpectralMeasure
open IntegralColumnPlaneSpectralShear
open IntegralColumnPlaneSpectralTorus IntegralColumnPlaneSpectralCoreBound
open KassabovRankZeroTorusGeometry
open RepresentedRootPlaneSpectralMeasure

noncomputable section

universe u v

/-- A point at least one quarter of the way around the additive circle has
squared chordal displacement from `1` at least `2`. -/
theorem two_le_norm_toCircle_sub_one_sq_of_one_fourth_le_abs_centered
    (x : AddCircle (1 : ℝ))
    (hx : (1 / 4 : ℝ) ≤ |centeredRepresentative x|) :
    2 ≤ ‖(x.toCircle : ℂ) - 1‖ ^ 2 := by
  let r := centeredRepresentative x
  have hrange :=
    (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ)) x).property
  change -(1 / 2 : ℝ) < r ∧ r ≤ -(1 / 2 : ℝ) + 1 at hrange
  have habsle : |r| ≤ (1 / 2 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hangleLower : Real.pi / 2 ≤ |2 * Real.pi * r| := by
    have htwoPi : 0 ≤ 2 * Real.pi :=
      mul_nonneg (by norm_num) Real.pi_pos.le
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos Real.pi_pos]
    have hx' : (1 / 4 : ℝ) ≤ |r| := hx
    have hmul := mul_le_mul_of_nonneg_left hx' htwoPi
    nlinarith
  have hangleUpper :
      |2 * Real.pi * r| ≤ Real.pi + Real.pi / 2 := by
    have htwoPi : 0 ≤ 2 * Real.pi :=
      mul_nonneg (by norm_num) Real.pi_pos.le
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos Real.pi_pos]
    have hmul := mul_le_mul_of_nonneg_left habsle htwoPi
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (2 * Real.pi * r) ≤ 0 := by
    rw [← Real.cos_abs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hangleLower hangleUpper
  have hre : ((x.toCircle : Circle) : ℂ).re =
      Real.cos (2 * Real.pi * r) := by
    rw [← coe_centeredRepresentative x]
    change ((AddCircle.toCircle (r : AddCircle (1 : ℝ)) : Circle) : ℂ).re = _
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_re _
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (by
    exact x.toCircle.norm_coe), hre]
  linarith

def firstChordSq (p : Torus) : ℝ :=
  ‖(p.1.toCircle : ℂ) - 1‖ ^ 2

def secondChordSq (p : Torus) : ℝ :=
  ‖(p.2.toCircle : ℂ) - 1‖ ^ 2

theorem continuous_firstChordSq : Continuous firstChordSq := by
  unfold firstChordSq
  fun_prop

theorem continuous_secondChordSq : Continuous secondChordSq := by
  unfold secondChordSq
  fun_prop

theorem two_mul_measureReal_verticalOuter_le_integral_firstChordSq
    (mu : Measure Torus) [IsFiniteMeasure mu] :
    2 * mu.real verticalOuter ≤ ∫ p, firstChordSq p ∂mu := by
  have hconst : Integrable (fun _ : Torus ↦ (2 : ℝ)) mu := integrable_const 2
  have hleft := hconst.indicator measurableSet_verticalOuter
  have hright : Integrable firstChordSq mu :=
    continuous_firstChordSq.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace firstChordSq)
  have hmono :
      ∫ p, verticalOuter.indicator (fun _ ↦ (2 : ℝ)) p ∂mu ≤
        ∫ p, firstChordSq p ∂mu := by
    apply integral_mono hleft hright
    intro p
    by_cases hp : p ∈ verticalOuter
    · rw [indicator_of_mem hp]
      exact two_le_norm_toCircle_sub_one_sq_of_one_fourth_le_abs_centered
        p.1 hp
    · rw [Set.indicator_of_notMem hp]
      exact sq_nonneg _
  rw [integral_indicator_const (2 : ℝ) measurableSet_verticalOuter] at hmono
  simpa [smul_eq_mul, mul_comm] using hmono

theorem two_mul_measureReal_horizontalOuter_le_integral_secondChordSq
    (mu : Measure Torus) [IsFiniteMeasure mu] :
    2 * mu.real horizontalOuter ≤ ∫ p, secondChordSq p ∂mu := by
  have hconst : Integrable (fun _ : Torus ↦ (2 : ℝ)) mu := integrable_const 2
  have hleft := hconst.indicator measurableSet_horizontalOuter
  have hright : Integrable secondChordSq mu :=
    continuous_secondChordSq.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace secondChordSq)
  have hmono :
      ∫ p, horizontalOuter.indicator (fun _ ↦ (2 : ℝ)) p ∂mu ≤
        ∫ p, secondChordSq p ∂mu := by
    apply integral_mono hleft hright
    intro p
    by_cases hp : p ∈ horizontalOuter
    · rw [indicator_of_mem hp]
      exact two_le_norm_toCircle_sub_one_sq_of_one_fourth_le_abs_centered
        p.2 hp
    · rw [Set.indicator_of_notMem hp]
      exact sq_nonneg _
  rw [integral_indicator_const (2 : ℝ) measurableSet_horizontalOuter] at hmono
  simpa [smul_eq_mul, mul_comm] using hmono

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {X : Type u} [Fintype X]

abbrev R := FreeAlgebra ℤ X
abbrev P
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E)) :=
  representedColumnPlane rho

abbrev Spectrum
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E)) :=
  characterSpace ℂ (P rho).algebra

noncomputable local instance representedColumnPlaneSpectrumMeasurableSpace
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E)) :
    MeasurableSpace (Spectrum rho) :=
  borel _

local instance representedColumnPlaneSpectrumBorelSpace
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E)) :
    BorelSpace (Spectrum rho) :=
  ⟨rfl⟩

/-- The full Gelfand spectral measure of the represented column plane at a
unit real vector. -/
noncomputable def columnPlaneSpectralMeasure
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) : Measure (Spectrum rho) :=
  CommutativeStateSpectralMeasure.stateSpectralMeasure
    ((P rho).vectorState (Complexification.mk z 0)
      (norm_mk_zero_eq_one hz))

noncomputable local instance columnPlaneSpectralMeasureIsFinite
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) :
    IsFiniteMeasure (columnPlaneSpectralMeasure rho z hz) := by
  unfold columnPlaneSpectralMeasure
  infer_instance

omit [Fintype X] in
/-- The integral free algebra on a countable alphabet is countable.  We
expose this locally so countable unions over all coefficient coordinates can
be used without adding a hypothesis to the finite-alphabet theorems. -/
noncomputable local instance integralFreeAlgebraCountable [Countable X] :
    Countable (R (X := X)) := by
  letI : Countable (FreeMonoid X) :=
    Function.Injective.countable (f := FreeMonoid.toList (α := X))
      fun _ _ h ↦ congrArg FreeMonoid.ofList h
  letI : Countable (MonoidAlgebra ℤ (FreeMonoid X)) :=
    Countable.of_equiv ((FreeMonoid X) →₀ ℤ)
      (MonoidAlgebra.coeffEquiv (R := ℤ) (M := FreeMonoid X)).symm
  exact Countable.of_equiv (MonoidAlgebra ℤ (FreeMonoid X))
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (R := ℤ) (X := X)).symm.toEquiv

noncomputable local instance scalarTorusMeasureIsFinite
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) :
    IsFiniteMeasure (scalarTorusMeasure rho z hz) := by
  unfold scalarTorusMeasure
  exact Measure.isFiniteMeasure_map _ _

/-! ### The scalar zero fiber versus the full plane support -/

omit [Fintype X] in
/-- A scalar torus coordinate is zero exactly when the character is trivial
on the two unit-coefficient column roots. -/
theorem scalarTorusCoordinate_eq_zero_iff
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (chi : Spectrum rho) :
    scalarTorusCoordinate rho chi = (0, 0) ↔
      chi ((P rho).coordinate (0, 1)) = 1 ∧
        chi ((P rho).coordinate (1, 1)) = 1 := by
  constructor
  · intro hzero
    have hzero0 := congrArg Prod.fst hzero
    have hzero1 := congrArg Prod.snd hzero
    change coordinateAngle rho (0, 1) chi = 0 at hzero0
    change coordinateAngle rho (1, 1) chi = 0 at hzero1
    have hcircle0 := congrArg
      (fun a : AddCircle (1 : ℝ) ↦ (a.toCircle : ℂ)) hzero0
    have hcircle1 := congrArg
      (fun a : AddCircle (1 : ℝ) ↦ (a.toCircle : ℂ)) hzero1
    rw [coordinateAngle_toCircle, coordinateCircle_coe,
      AddCircle.toCircle_zero] at hcircle0 hcircle1
    exact ⟨hcircle0, hcircle1⟩
  · rintro ⟨hzero0, hzero1⟩
    apply Prod.ext
    · change coordinateAngle rho (0, 1) chi = 0
      apply AddCircle.injective_toCircle (by norm_num)
      rw [coordinateAngle_toCircle, AddCircle.toCircle_zero]
      apply Circle.ext
      exact hzero0
    · change coordinateAngle rho (1, 1) chi = 0
      apply AddCircle.injective_toCircle (by norm_num)
      rw [coordinateAngle_toCircle, AddCircle.toCircle_zero]
      apply Circle.ext
      exact hzero1

/-- Characters detected as nontrivial by the two unit-coefficient column
roots. -/
def unitRootNontrivialSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E)) :
    Set (Spectrum rho) :=
  {chi | chi ((P rho).coordinate (0, 1)) ≠ 1 ∨
    chi ((P rho).coordinate (1, 1)) ≠ 1}

omit [Fintype X] in
/-- One arbitrary coefficient coordinate is zero precisely when the
corresponding character evaluation is trivial. -/
theorem coordinateAngle_eq_zero_iff
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (q : Fin 2 × R (X := X)) (chi : Spectrum rho) :
    coordinateAngle rho q chi = 0 ↔
      chi ((P rho).coordinate q) = 1 := by
  constructor
  · intro hzero
    have hcircle := congrArg
      (fun a : AddCircle (1 : ℝ) ↦ (a.toCircle : ℂ)) hzero
    rw [coordinateAngle_toCircle, coordinateCircle_coe,
      AddCircle.toCircle_zero] at hcircle
    exact hcircle
  · intro hzero
    apply AddCircle.injective_toCircle (by norm_num)
    rw [coordinateAngle_toCircle, AddCircle.toCircle_zero]
    apply Circle.ext
    exact hzero

/-- The part of the character spectrum detected by a finite family of
coefficient coordinates. -/
def finitePlaneNontrivialSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (s : Finset (Fin 2 × R (X := X))) : Set (Spectrum rho) :=
  {chi | ∃ q ∈ s, chi ((P rho).coordinate q) ≠ 1}

/-- The degree-bounded word coordinates in one of the two root subgroups. -/
noncomputable def rootWordCoordinateSet (b : Fin 2) (n : ℕ) :
    Finset (Fin 2 × R (X := X)) := by
  classical
  exact (FreeAlgebraDegree.freeWordsLE X n).image fun w ↦
    (b, FreeAlgebraDegree.wordMonomial X ℤ w)

theorem mem_rootWordCoordinateSet_iff
    (b c : Fin 2) (a : R (X := X)) (n : ℕ) :
    (c, a) ∈ rootWordCoordinateSet (X := X) b n ↔
      c = b ∧ ∃ w : FreeMonoid X,
        FreeAlgebraDegree.freeWordLength X w ≤ n ∧
        FreeAlgebraDegree.wordMonomial X ℤ w = a := by
  classical
  constructor
  · intro h
    rw [rootWordCoordinateSet] at h
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp h
    exact ⟨(congrArg Prod.fst heq).symm, w,
      (FreeAlgebraDegree.mem_freeWordsLE X w n).mp hw,
      congrArg Prod.snd heq⟩
  · rintro ⟨rfl, w, hw, ha⟩
    rw [rootWordCoordinateSet]
    exact Finset.mem_image.mpr
      ⟨w, (FreeAlgebraDegree.mem_freeWordsLE X w n).mpr hw,
        Prod.ext rfl ha⟩

theorem rootWordCoordinateSet_mono (b : Fin 2) {m n : ℕ} (hmn : m ≤ n) :
    rootWordCoordinateSet (X := X) b m ⊆
      rootWordCoordinateSet (X := X) b n := by
  rintro ⟨c, a⟩ h
  obtain ⟨hcb, w, hw, ha⟩ :=
    (mem_rootWordCoordinateSet_iff b c a m).mp h
  exact (mem_rootWordCoordinateSet_iff b c a n).mpr
    ⟨hcb, w, hw.trans hmn, ha⟩

omit [Fintype X] in
theorem finitePlaneNontrivialSet_mono
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    {s t : Finset (Fin 2 × R (X := X))} (hst : s ⊆ t) :
    finitePlaneNontrivialSet rho s ⊆ finitePlaneNontrivialSet rho t := by
  rintro chi ⟨q, hqs, hq⟩
  exact ⟨q, hst hqs, hq⟩

omit [Fintype X] in
theorem measurableSet_finitePlaneNontrivialSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (s : Finset (Fin 2 × R (X := X))) :
    MeasurableSet (finitePlaneNontrivialSet rho s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [finitePlaneNontrivialSet]
  | @insert q s hqs ih =>
      have hsingle : MeasurableSet
          {chi : Spectrum rho | chi ((P rho).coordinate q) ≠ 1} := by
        have hset :
            {chi : Spectrum rho | chi ((P rho).coordinate q) ≠ 1} =
              coordinateAngle rho q ⁻¹' ({0}ᶜ : Set (AddCircle (1 : ℝ))) := by
          ext chi
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
            Set.mem_singleton_iff]
          exact (not_congr (coordinateAngle_eq_zero_iff rho q chi)).symm
        rw [hset]
        exact (measurableSet_singleton (0 : AddCircle (1 : ℝ))).compl.preimage
          (continuous_coordinateAngle rho q).measurable
      have hunion : finitePlaneNontrivialSet rho (insert q s) =
          {chi : Spectrum rho | chi ((P rho).coordinate q) ≠ 1} ∪
            finitePlaneNontrivialSet rho s := by
        ext chi
        constructor
        · rintro ⟨r, hr, hne⟩
          rcases Finset.mem_insert.1 hr with h | h
          · rw [h] at hne
            exact Set.mem_union_left _ hne
          · exact Set.mem_union_right _ ⟨r, h, hne⟩
        · rintro (hne | ⟨r, hr, hne⟩)
          · exact ⟨q, Finset.mem_insert_self q s, hne⟩
          · exact ⟨r, Finset.mem_insert_of_mem hr, hne⟩
      rw [hunion]
      exact hsingle.union ih

/-! ### Least detected word degree -/

/-- Characters detected on a word monomial of degree at most `n` in one
fixed root subgroup. -/
def rootWordVisibleSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) : Set (Spectrum rho) :=
  finitePlaneNontrivialSet rho (rootWordCoordinateSet (X := X) b n)

theorem mem_rootWordVisibleSet_iff
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi : Spectrum rho) :
    chi ∈ rootWordVisibleSet rho b n ↔
      ∃ w : FreeMonoid X,
        FreeAlgebraDegree.freeWordLength X w ≤ n ∧
        coordinateAngle rho
          (b, FreeAlgebraDegree.wordMonomial X ℤ w) chi ≠ 0 := by
  classical
  constructor
  · rintro ⟨⟨c, a⟩, hmem, hnontrivial⟩
    obtain ⟨hcb, w, hw, ha⟩ :=
      (mem_rootWordCoordinateSet_iff b c a n).mp hmem
    subst c
    subst a
    refine ⟨w, hw, ?_⟩
    intro hzero
    exact hnontrivial
      ((coordinateAngle_eq_zero_iff rho
        (b, FreeAlgebraDegree.wordMonomial X ℤ w) chi).mp hzero)
  · rintro ⟨w, hw, hnonzero⟩
    refine ⟨(b, FreeAlgebraDegree.wordMonomial X ℤ w), ?_, ?_⟩
    · exact (mem_rootWordCoordinateSet_iff b b _ n).mpr
        ⟨rfl, w, hw, rfl⟩
    · intro hone
      exact hnonzero
        ((coordinateAngle_eq_zero_iff rho
          (b, FreeAlgebraDegree.wordMonomial X ℤ w) chi).mpr hone)

theorem rootWordVisibleSet_mono
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) {m n : ℕ} (hmn : m ≤ n) :
    rootWordVisibleSet rho b m ⊆ rootWordVisibleSet rho b n :=
  finitePlaneNontrivialSet_mono rho (rootWordCoordinateSet_mono b hmn)

theorem measurableSet_rootWordVisibleSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) :
    MeasurableSet (rootWordVisibleSet rho b n) :=
  measurableSet_finitePlaneNontrivialSet rho _

/-- The cumulative detection set strictly before degree `d`.  Monotonicity
of the degree filtration makes this just the preceding visible set. -/
def rootWordVisibleBefore
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) : ℕ → Set (Spectrum rho)
  | 0 => ∅
  | d + 1 => rootWordVisibleSet rho b d

theorem measurableSet_rootWordVisibleBefore
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (d : ℕ) :
    MeasurableSet (rootWordVisibleBefore rho b d) := by
  cases d with
  | zero => exact MeasurableSet.empty
  | succ d => exact measurableSet_rootWordVisibleSet rho b d

/-- The Borel cell on which `d` is the least word degree detected in one
fixed root subgroup. -/
def leastRootWordDetectionSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (d : ℕ) : Set (Spectrum rho) :=
  rootWordVisibleSet rho b d \ rootWordVisibleBefore rho b d

theorem measurableSet_leastRootWordDetectionSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (d : ℕ) :
    MeasurableSet (leastRootWordDetectionSet rho b d) :=
  (measurableSet_rootWordVisibleSet rho b d).diff
    (measurableSet_rootWordVisibleBefore rho b d)

/-- Distinct least-degree cells for one root subgroup are disjoint. -/
theorem disjoint_leastRootWordDetectionSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) {d e : ℕ} (hde : d ≠ e) :
    Disjoint (leastRootWordDetectionSet rho b d)
      (leastRootWordDetectionSet rho b e) := by
  apply Set.disjoint_left.mpr
  intro chi hd he
  change chi ∈ rootWordVisibleSet rho b d ∧
      chi ∉ rootWordVisibleBefore rho b d at hd
  change chi ∈ rootWordVisibleSet rho b e ∧
      chi ∉ rootWordVisibleBefore rho b e at he
  rcases lt_or_gt_of_ne hde with hlt | hgt
  · cases e with
    | zero => omega
    | succ k =>
        apply he.2
        exact rootWordVisibleSet_mono rho b (by omega) hd.1
  · cases d with
    | zero => omega
    | succ k =>
        apply hd.2
        exact rootWordVisibleSet_mono rho b (by omega) he.1

/-- The least detected word degree up to stage `n`; `n+1` is the sentinel
when the character is trivial on the entire degree-`n` root family. -/
noncomputable def leastRootWordDegreeWithin
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi : Spectrum rho) : ℕ := by
  classical
  exact if h : ∃ d, d ≤ n ∧ chi ∈ rootWordVisibleSet rho b d then
    Nat.find h
  else n + 1

theorem leastRootWordDegreeWithin_le
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi : Spectrum rho)
    (hchi : chi ∈ rootWordVisibleSet rho b n) :
    leastRootWordDegreeWithin rho b n chi ≤ n := by
  classical
  let h : ∃ d, d ≤ n ∧ chi ∈ rootWordVisibleSet rho b d :=
    ⟨n, le_rfl, hchi⟩
  rw [leastRootWordDegreeWithin, dif_pos h]
  exact Nat.find_min' h ⟨le_rfl, hchi⟩

theorem leastRootWordDegreeWithin_mem
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi : Spectrum rho)
    (hchi : chi ∈ rootWordVisibleSet rho b n) :
    chi ∈ rootWordVisibleSet rho b
      (leastRootWordDegreeWithin rho b n chi) := by
  classical
  let h : ∃ d, d ≤ n ∧ chi ∈ rootWordVisibleSet rho b d :=
    ⟨n, le_rfl, hchi⟩
  rw [leastRootWordDegreeWithin, dif_pos h]
  exact (Nat.find_spec h).2

theorem not_mem_rootWordVisibleSet_of_lt_leastRootWordDegreeWithin
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi : Spectrum rho)
    (hchi : chi ∈ rootWordVisibleSet rho b n) {d : ℕ}
    (hd : d < leastRootWordDegreeWithin rho b n chi) :
    chi ∉ rootWordVisibleSet rho b d := by
  classical
  intro hdmem
  let h : ∃ e, e ≤ n ∧ chi ∈ rootWordVisibleSet rho b e :=
    ⟨n, le_rfl, hchi⟩
  have hfindle : Nat.find h ≤ n := Nat.find_min' h ⟨le_rfl, hchi⟩
  have hdle : d ≤ n := by
    rw [leastRootWordDegreeWithin, dif_pos h] at hd
    omega
  have hminimal := Nat.find_min' h ⟨hdle, hdmem⟩
  rw [leastRootWordDegreeWithin, dif_pos h] at hd
  omega

/-- A character visible by degree `n` belongs to the least-degree cell
selected by `leastRootWordDegreeWithin`. -/
theorem mem_leastRootWordDetectionSet_leastRootWordDegreeWithin
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi : Spectrum rho)
    (hchi : chi ∈ rootWordVisibleSet rho b n) :
    chi ∈ leastRootWordDetectionSet rho b
      (leastRootWordDegreeWithin rho b n chi) := by
  refine ⟨leastRootWordDegreeWithin_mem rho b n chi hchi, ?_⟩
  generalize hdegree : leastRootWordDegreeWithin rho b n chi = d
  cases d with
  | zero => simp [rootWordVisibleBefore]
  | succ k =>
      change chi ∉ rootWordVisibleSet rho b k
      apply not_mem_rootWordVisibleSet_of_lt_leastRootWordDegreeWithin
        rho b n chi hchi
      omega

theorem leastRootWordDegreeWithin_eq_succ_of_not_mem
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi : Spectrum rho)
    (hchi : chi ∉ rootWordVisibleSet rho b n) :
    leastRootWordDegreeWithin rho b n chi = n + 1 := by
  classical
  rw [leastRootWordDegreeWithin, dif_neg]
  rintro ⟨d, hd, hvisible⟩
  exact hchi (rootWordVisibleSet_mono rho b hd hvisible)

theorem leastRootWordDegreeWithin_le_succ
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi : Spectrum rho) :
    leastRootWordDegreeWithin rho b n chi ≤ n + 1 := by
  by_cases hchi : chi ∈ rootWordVisibleSet rho b n
  · exact (leastRootWordDegreeWithin_le rho b n chi hchi).trans
      (Nat.le_succ n)
  · rw [leastRootWordDegreeWithin_eq_succ_of_not_mem rho b n chi hchi]

/-- No degree below the finite-stage selector is visible, including when the
selector is the sentinel `n+1`. -/
theorem not_mem_rootWordVisibleSet_of_lt_degreeWithin
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi : Spectrum rho) {d : ℕ}
    (hd : d < leastRootWordDegreeWithin rho b n chi) :
    chi ∉ rootWordVisibleSet rho b d := by
  by_cases hchi : chi ∈ rootWordVisibleSet rho b n
  · exact not_mem_rootWordVisibleSet_of_lt_leastRootWordDegreeWithin
      rho b n chi hchi hd
  · intro hdvisible
    apply hchi
    have hdle : d ≤ n := by
      have hselector := leastRootWordDegreeWithin_le_succ rho b n chi
      omega
    exact rootWordVisibleSet_mono rho b hdle hdvisible

/-- One selector fiber.  For values at most `n` this is a least-degree cell;
the `n+1` fiber is the invisible set, and larger fibers are empty. -/
def rootWordDegreeFiber
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n d : ℕ) : Set (Spectrum rho) :=
  {chi | leastRootWordDegreeWithin rho b n chi = d}

theorem rootWordDegreeFiber_eq_leastRootWordDetectionSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n d : ℕ) (hd : d ≤ n) :
    rootWordDegreeFiber rho b n d = leastRootWordDetectionSet rho b d := by
  ext chi
  constructor
  · intro hfiber
    have hvisible : chi ∈ rootWordVisibleSet rho b n := by
      by_contra hnot
      have hsentinel :=
        leastRootWordDegreeWithin_eq_succ_of_not_mem rho b n chi hnot
      change leastRootWordDegreeWithin rho b n chi = d at hfiber
      omega
    have hleast :=
      mem_leastRootWordDetectionSet_leastRootWordDegreeWithin
        rho b n chi hvisible
    rwa [hfiber] at hleast
  · intro hleast
    have hvisibleD : chi ∈ rootWordVisibleSet rho b d := hleast.1
    have hvisibleN := rootWordVisibleSet_mono rho b hd hvisibleD
    have hselected :=
      mem_leastRootWordDetectionSet_leastRootWordDegreeWithin
        rho b n chi hvisibleN
    by_contra hne
    exact Set.disjoint_left.mp
      (disjoint_leastRootWordDetectionSet rho b hne) hselected hleast

theorem rootWordDegreeFiber_eq_sentinel
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) :
    rootWordDegreeFiber rho b n (n + 1) =
      (rootWordVisibleSet rho b n)ᶜ := by
  ext chi
  constructor
  · intro hfiber hvisible
    have hle := leastRootWordDegreeWithin_le rho b n chi hvisible
    change leastRootWordDegreeWithin rho b n chi = n + 1 at hfiber
    omega
  · intro hnot
    exact leastRootWordDegreeWithin_eq_succ_of_not_mem rho b n chi hnot

theorem rootWordDegreeFiber_eq_empty_of_succ_lt
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n d : ℕ) (hd : n + 1 < d) :
    rootWordDegreeFiber rho b n d = ∅ := by
  ext chi
  constructor
  · intro hfiber
    have hle := leastRootWordDegreeWithin_le_succ rho b n chi
    change leastRootWordDegreeWithin rho b n chi = d at hfiber
    omega
  · exact False.elim

theorem measurableSet_rootWordDegreeFiber
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n d : ℕ) :
    MeasurableSet (rootWordDegreeFiber rho b n d) := by
  by_cases hd : d ≤ n
  · rw [rootWordDegreeFiber_eq_leastRootWordDetectionSet rho b n d hd]
    exact measurableSet_leastRootWordDetectionSet rho b d
  · have hge : n + 1 ≤ d := by omega
    rcases Nat.eq_or_lt_of_le hge with heq | hlt
    · rw [← heq, rootWordDegreeFiber_eq_sentinel]
      exact (measurableSet_rootWordVisibleSet rho b n).compl
    · rw [rootWordDegreeFiber_eq_empty_of_succ_lt rho b n d hlt]
      exact MeasurableSet.empty

/-! ### Two-root valuation regions -/

/-- The four nonzero comparison regions, together with the region of
characters invisible in both root coordinates through the current stage. -/
inductive WordPairRegion
  | zero | A | B | C | D
  deriving DecidableEq, Fintype

/-- Numerical A/B/C/D classification of two sentinel-valued least degrees.
The equal positive-degree case is kept as the separate region `B`; no claim
is made here that a shear cannot cancel the two corresponding circle phases. -/
def wordPairRegionOfDegrees (n a b : ℕ) : WordPairRegion :=
  if a = n + 1 ∧ b = n + 1 then .zero
  else if a = 0 ∨ b = 0 then .D
  else if b < a then .A
  else if a = b then .B
  else .C

/-- The A/B/C/D region of a spectral character at degree stage `n`. -/
noncomputable def wordPairRegion
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (n : ℕ) (chi : Spectrum rho) : WordPairRegion :=
  wordPairRegionOfDegrees n
    (leastRootWordDegreeWithin rho 0 n chi)
    (leastRootWordDegreeWithin rho 1 n chi)

/-- One region fiber of the two-root least-degree classifier. -/
def wordPairRegionSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (n : ℕ) (region : WordPairRegion) : Set (Spectrum rho) :=
  {chi | wordPairRegion rho n chi = region}

theorem wordPairRegionSet_eq_iUnion_degreeFibers
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (n : ℕ) (region : WordPairRegion) :
    wordPairRegionSet rho n region =
      ⋃ a : ℕ, ⋃ b : ℕ,
        if a ≤ n + 1 ∧ b ≤ n + 1 ∧
            wordPairRegionOfDegrees n a b = region then
          rootWordDegreeFiber rho 0 n a ∩ rootWordDegreeFiber rho 1 n b
        else ∅ := by
  ext chi
  constructor
  · intro hregion
    let a := leastRootWordDegreeWithin rho 0 n chi
    let b := leastRootWordDegreeWithin rho 1 n chi
    have ha : a ≤ n + 1 := leastRootWordDegreeWithin_le_succ rho 0 n chi
    have hb : b ≤ n + 1 := leastRootWordDegreeWithin_le_succ rho 1 n chi
    change wordPairRegionOfDegrees n a b = region at hregion
    apply Set.mem_iUnion.mpr
    refine ⟨a, Set.mem_iUnion.mpr ⟨b, ?_⟩⟩
    rw [if_pos ⟨ha, hb, hregion⟩]
    exact ⟨rfl, rfl⟩
  · intro hchi
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hchi
    obtain ⟨b, hab⟩ := Set.mem_iUnion.mp ha
    by_cases hcase : a ≤ n + 1 ∧ b ≤ n + 1 ∧
        wordPairRegionOfDegrees n a b = region
    · rw [if_pos hcase] at hab
      change leastRootWordDegreeWithin rho 0 n chi = a ∧
          leastRootWordDegreeWithin rho 1 n chi = b at hab
      change wordPairRegionOfDegrees n
          (leastRootWordDegreeWithin rho 0 n chi)
          (leastRootWordDegreeWithin rho 1 n chi) = region
      rw [hab.1, hab.2]
      exact hcase.2.2
    · rw [if_neg hcase] at hab
      exact ((Set.mem_empty_iff_false chi).mp hab).elim

theorem measurableSet_wordPairRegionSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (n : ℕ) (region : WordPairRegion) :
    MeasurableSet (wordPairRegionSet rho n region) := by
  rw [wordPairRegionSet_eq_iUnion_degreeFibers]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  split_ifs
  · exact (measurableSet_rootWordDegreeFiber rho 0 n a).inter
      (measurableSet_rootWordDegreeFiber rho 1 n b)
  · exact MeasurableSet.empty

/-- Different A/B/C/D region fibers are disjoint. -/
theorem disjoint_wordPairRegionSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (n : ℕ) {r s : WordPairRegion} (hrs : r ≠ s) :
    Disjoint (wordPairRegionSet rho n r) (wordPairRegionSet rho n s) := by
  apply Set.disjoint_left.mpr
  intro chi hr hs
  exact hrs (hr.symm.trans hs)

/-! ### Exact placement under the unit shears -/

/-- The dual action of the upper shear with coefficient `1`. -/
noncomputable def upperUnitCharacterAction
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (chi : Spectrum rho) : Spectrum rho :=
  CommutativeCStarCovariance.characterAction (P rho).algebra
    ((P rho).rho (upperShear 1))
    (upperShear_forward rho 1) (upperShear_backward rho 1) chi

/-- The dual action of the lower shear with coefficient `1`. -/
noncomputable def lowerUnitCharacterAction
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (chi : Spectrum rho) : Spectrum rho :=
  CommutativeCStarCovariance.characterAction (P rho).algebra
    ((P rho).rho (lowerShear 1))
    (lowerShear_forward rho 1) (lowerShear_backward rho 1) chi

/-- The upper unit action, bundled as a measurable equivalence. -/
noncomputable def upperUnitCharacterMeasurableEquiv
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E)) :
    Spectrum rho ≃ᵐ Spectrum rho :=
  (CommutativeCStarCovariance.characterHomeomorph (P rho).algebra
    ((P rho).rho (upperShear 1))
    (upperShear_forward rho 1) (upperShear_backward rho 1)).toMeasurableEquiv

omit [Fintype X] in
@[simp] theorem upperUnitCharacterMeasurableEquiv_apply
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (chi : Spectrum rho) :
    upperUnitCharacterMeasurableEquiv rho chi =
      upperUnitCharacterAction rho chi :=
  rfl

/-- The lower unit action, bundled as a measurable equivalence. -/
noncomputable def lowerUnitCharacterMeasurableEquiv
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E)) :
    Spectrum rho ≃ᵐ Spectrum rho :=
  (CommutativeCStarCovariance.characterHomeomorph (P rho).algebra
    ((P rho).rho (lowerShear 1))
    (lowerShear_forward rho 1) (lowerShear_backward rho 1)).toMeasurableEquiv

omit [Fintype X] in
@[simp] theorem lowerUnitCharacterMeasurableEquiv_apply
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (chi : Spectrum rho) :
    lowerUnitCharacterMeasurableEquiv rho chi =
      lowerUnitCharacterAction rho chi :=
  rfl

theorem rootWordVisibleSet_upperUnit_zero_iff
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (n : ℕ) (chi : Spectrum rho) :
    upperUnitCharacterAction rho chi ∈ rootWordVisibleSet rho 0 n ↔
      chi ∈ rootWordVisibleSet rho 0 n := by
  rw [mem_rootWordVisibleSet_iff, mem_rootWordVisibleSet_iff]
  constructor
  · rintro ⟨w, hw, hnonzero⟩
    refine ⟨w, hw, ?_⟩
    rwa [upperUnitCharacterAction,
      coordinateAngle_characterAction_upper_zero] at hnonzero
  · rintro ⟨w, hw, hnonzero⟩
    refine ⟨w, hw, ?_⟩
    rwa [upperUnitCharacterAction,
      coordinateAngle_characterAction_upper_zero]

theorem rootWordVisibleSet_lowerUnit_one_iff
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (n : ℕ) (chi : Spectrum rho) :
    lowerUnitCharacterAction rho chi ∈ rootWordVisibleSet rho 1 n ↔
      chi ∈ rootWordVisibleSet rho 1 n := by
  rw [mem_rootWordVisibleSet_iff, mem_rootWordVisibleSet_iff]
  constructor
  · rintro ⟨w, hw, hnonzero⟩
    refine ⟨w, hw, ?_⟩
    rwa [lowerUnitCharacterAction,
      coordinateAngle_characterAction_lower_one] at hnonzero
  · rintro ⟨w, hw, hnonzero⟩
    refine ⟨w, hw, ?_⟩
    rwa [lowerUnitCharacterAction,
      coordinateAngle_characterAction_lower_one]

theorem leastRootWordDegreeWithin_eq_of_visible_iff
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (b : Fin 2) (n : ℕ) (chi psi : Spectrum rho)
    (hvisible : ∀ d, psi ∈ rootWordVisibleSet rho b d ↔
      chi ∈ rootWordVisibleSet rho b d) :
    leastRootWordDegreeWithin rho b n psi =
      leastRootWordDegreeWithin rho b n chi := by
  by_cases hchi : chi ∈ rootWordVisibleSet rho b n
  · have hpsi : psi ∈ rootWordVisibleSet rho b n :=
      (hvisible n).mpr hchi
    have hchiAt := leastRootWordDegreeWithin_mem rho b n chi hchi
    have hpsiAt := leastRootWordDegreeWithin_mem rho b n psi hpsi
    have hpsiLe : leastRootWordDegreeWithin rho b n psi ≤
        leastRootWordDegreeWithin rho b n chi := by
      by_contra hlt
      exact (not_mem_rootWordVisibleSet_of_lt_degreeWithin rho b n psi
        (by omega)) ((hvisible _).mpr hchiAt)
    have hchiLe : leastRootWordDegreeWithin rho b n chi ≤
        leastRootWordDegreeWithin rho b n psi := by
      by_contra hlt
      exact (not_mem_rootWordVisibleSet_of_lt_degreeWithin rho b n chi
        (by omega)) ((hvisible _).mp hpsiAt)
    exact Nat.le_antisymm hpsiLe hchiLe
  · have hpsi : psi ∉ rootWordVisibleSet rho b n :=
      fun h ↦ hchi ((hvisible n).mp h)
    rw [leastRootWordDegreeWithin_eq_succ_of_not_mem rho b n psi hpsi,
      leastRootWordDegreeWithin_eq_succ_of_not_mem rho b n chi hchi]

theorem leastRootWordDegreeWithin_upperUnit_zero
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (n : ℕ) (chi : Spectrum rho) :
    leastRootWordDegreeWithin rho 0 n (upperUnitCharacterAction rho chi) =
      leastRootWordDegreeWithin rho 0 n chi := by
  apply leastRootWordDegreeWithin_eq_of_visible_iff rho 0 n
  exact fun d ↦ rootWordVisibleSet_upperUnit_zero_iff rho d chi

theorem leastRootWordDegreeWithin_lowerUnit_one
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (n : ℕ) (chi : Spectrum rho) :
    leastRootWordDegreeWithin rho 1 n (lowerUnitCharacterAction rho chi) =
      leastRootWordDegreeWithin rho 1 n chi := by
  apply leastRootWordDegreeWithin_eq_of_visible_iff rho 1 n
  exact fun d ↦ rootWordVisibleSet_lowerUnit_one_iff rho d chi

theorem wordPairRegionOfDegrees_A_data
    (n a b : ℕ) (hregion : wordPairRegionOfDegrees n a b = .A) :
    a ≠ 0 ∧ b ≠ 0 ∧ b < a := by
  by_cases hboth : a = n + 1 ∧ b = n + 1
  · rw [wordPairRegionOfDegrees, if_pos hboth] at hregion
    cases hregion
  · by_cases hzero : a = 0 ∨ b = 0
    · rw [wordPairRegionOfDegrees, if_neg hboth, if_pos hzero] at hregion
      cases hregion
    · by_cases hlt : b < a
      · exact ⟨(not_or.mp hzero).1, (not_or.mp hzero).2, hlt⟩
      · rw [wordPairRegionOfDegrees, if_neg hboth, if_neg hzero,
          if_neg hlt] at hregion
        split at hregion <;> cases hregion

theorem wordPairRegionOfDegrees_C_data
    (n a b : ℕ) (hregion : wordPairRegionOfDegrees n a b = .C) :
    a ≠ 0 ∧ b ≠ 0 ∧ a < b := by
  by_cases hboth : a = n + 1 ∧ b = n + 1
  · rw [wordPairRegionOfDegrees, if_pos hboth] at hregion
    cases hregion
  · by_cases hzero : a = 0 ∨ b = 0
    · rw [wordPairRegionOfDegrees, if_neg hboth, if_pos hzero] at hregion
      cases hregion
    · by_cases hba : b < a
      · rw [wordPairRegionOfDegrees, if_neg hboth, if_neg hzero,
          if_pos hba] at hregion
        cases hregion
      · by_cases heq : a = b
        · rw [wordPairRegionOfDegrees, if_neg hboth, if_neg hzero,
            if_neg hba, if_pos heq] at hregion
          cases hregion
        · exact ⟨(not_or.mp hzero).1, (not_or.mp hzero).2, by omega⟩

theorem wordPairRegionOfDegrees_B_data
    (n a b : ℕ) (hregion : wordPairRegionOfDegrees n a b = .B) :
    ¬(a = n + 1 ∧ b = n + 1) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a = b := by
  by_cases hboth : a = n + 1 ∧ b = n + 1
  · rw [wordPairRegionOfDegrees, if_pos hboth] at hregion
    cases hregion
  · by_cases hzero : a = 0 ∨ b = 0
    · rw [wordPairRegionOfDegrees, if_neg hboth, if_pos hzero] at hregion
      cases hregion
    · by_cases hba : b < a
      · rw [wordPairRegionOfDegrees, if_neg hboth, if_neg hzero,
          if_pos hba] at hregion
        cases hregion
      · by_cases heq : a = b
        · exact ⟨hboth, (not_or.mp hzero).1, (not_or.mp hzero).2, heq⟩
        · rw [wordPairRegionOfDegrees, if_neg hboth, if_neg hzero,
            if_neg hba, if_neg heq] at hregion
          cases hregion

theorem wordPairRegionOfDegrees_D_data
    (n a b : ℕ) (hregion : wordPairRegionOfDegrees n a b = .D) :
    a = 0 ∨ b = 0 := by
  by_cases hboth : a = n + 1 ∧ b = n + 1
  · rw [wordPairRegionOfDegrees, if_pos hboth] at hregion
    cases hregion
  · by_cases hzero : a = 0 ∨ b = 0
    · exact hzero
    · by_cases hba : b < a
      · rw [wordPairRegionOfDegrees, if_neg hboth, if_neg hzero,
          if_pos hba] at hregion
        cases hregion
      · by_cases heq : a = b
        · rw [wordPairRegionOfDegrees, if_neg hboth, if_neg hzero,
            if_neg hba, if_pos heq] at hregion
          cases hregion
        · rw [wordPairRegionOfDegrees, if_neg hboth, if_neg hzero,
            if_neg hba, if_neg heq] at hregion
          cases hregion

theorem wordPairRegionOfDegrees_eq_D_of_left_zero
    (n a b : ℕ) (ha : a = 0) :
    wordPairRegionOfDegrees n a b = .D := by
  subst a
  simp [wordPairRegionOfDegrees]

theorem wordPairRegionOfDegrees_eq_D_of_right_zero
    (n a b : ℕ) (hb : b = 0) :
    wordPairRegionOfDegrees n a b = .D := by
  subst b
  simp [wordPairRegionOfDegrees]

theorem wordPairRegionOfDegrees_eq_A_of_pos_of_lt
    (n a b : ℕ) (hb : b ≠ 0) (hlt : b < a) :
    wordPairRegionOfDegrees n a b = .A := by
  have ha : a ≠ 0 := by omega
  have hboth : ¬(a = n + 1 ∧ b = n + 1) := by omega
  simp [wordPairRegionOfDegrees, hboth, ha, hb, hlt]

theorem wordPairRegionOfDegrees_eq_B_of_pos_of_eq_of_le
    (n a b : ℕ) (ha : a ≠ 0) (heq : a = b) (hale : a ≤ n) :
    wordPairRegionOfDegrees n a b = .B := by
  subst b
  have hsentinel : a ≠ n + 1 := by omega
  simp [wordPairRegionOfDegrees, ha, hsentinel]

theorem wordPairRegionOfDegrees_eq_C_of_pos_of_lt
    (n a b : ℕ) (ha : a ≠ 0) (hlt : a < b) :
    wordPairRegionOfDegrees n a b = .C := by
  have hb : b ≠ 0 := by omega
  have hboth : ¬(a = n + 1 ∧ b = n + 1) := by omega
  have hba : ¬ b < a := by omega
  have heq : a ≠ b := by omega
  simp [wordPairRegionOfDegrees, hboth, ha, hb, hba, heq]

omit [Fintype X] in
theorem scalarTorusCoordinate_preimage_punctured
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E)) :
    scalarTorusCoordinate rho ⁻¹' (Set.univ \ {(0, 0)}) =
      unitRootNontrivialSet rho := by
  classical
  ext chi
  constructor
  · intro hchi
    have hne : scalarTorusCoordinate rho chi ≠ (0, 0) := hchi.2
    have hnotBoth : ¬
        (chi ((P rho).coordinate (0, 1)) = 1 ∧
          chi ((P rho).coordinate (1, 1)) = 1) :=
      (not_congr (scalarTorusCoordinate_eq_zero_iff rho chi)).mp hne
    exact not_and_or.mp hnotBoth
  · intro hchi
    refine ⟨Set.mem_univ _, ?_⟩
    intro hzero
    have hboth := (scalarTorusCoordinate_eq_zero_iff rho chi).mp
      (Set.mem_singleton_iff.mp hzero)
    rcases hchi with hzero0 | hzero1
    · exact hzero0 hboth.1
    · exact hzero1 hboth.2

omit [Fintype X] in
/-- The pushed mass away from the scalar origin is exactly the original
spectral mass detected by the two unit roots. -/
theorem scalarTorusMeasure_punctured_eq_unitRootNontrivialSet
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) :
    (scalarTorusMeasure rho z hz).real (Set.univ \ {(0, 0)}) =
      (CommutativeStateSpectralMeasure.stateSpectralMeasure
        ((P rho).vectorState (Complexification.mk z 0)
          (norm_mk_zero_eq_one hz))).real (unitRootNontrivialSet rho) := by
  have hpunctured : MeasurableSet
      (Set.univ \ ({(0, 0)} : Set Torus)) :=
    MeasurableSet.univ.diff (measurableSet_singleton (0, 0))
  unfold scalarTorusMeasure
  rw [map_measureReal_apply (continuous_scalarTorusCoordinate rho).measurable
    hpunctured]
  rw [scalarTorusCoordinate_preimage_punctured]

omit [Fintype X] in
theorem integral_firstChordSq_scalarTorusMeasure
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) :
    ∫ p, firstChordSq p ∂scalarTorusMeasure rho z hz =
      ‖rho (columnRoot (0, 1)) z - z‖ ^ 2 := by
  unfold scalarTorusMeasure
  rw [integral_map_of_stronglyMeasurable
    (continuous_scalarTorusCoordinate rho).measurable
    continuous_firstChordSq.stronglyMeasurable]
  calc
    ∫ chi, firstChordSq (scalarTorusCoordinate rho chi)
        ∂CommutativeStateSpectralMeasure.stateSpectralMeasure
          ((P rho).vectorState (Complexification.mk z 0)
            (norm_mk_zero_eq_one hz)) =
      ∫ chi, ‖chi ((P rho).coordinate (0, 1)) - 1‖ ^ 2
        ∂CommutativeStateSpectralMeasure.stateSpectralMeasure
          ((P rho).vectorState (Complexification.mk z 0)
            (norm_mk_zero_eq_one hz)) := by
      apply integral_congr_ae
      filter_upwards [] with chi
      unfold firstChordSq scalarTorusCoordinate
      rw [coordinateAngle_toCircle, coordinateCircle_coe]
    _ = ‖rho (columnRoot (0, 1)) z - z‖ ^ 2 :=
      integral_columnRoot_displacement_sq rho z hz (0, 1)

omit [Fintype X] in
theorem integral_secondChordSq_scalarTorusMeasure
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) :
    ∫ p, secondChordSq p ∂scalarTorusMeasure rho z hz =
      ‖rho (columnRoot (1, 1)) z - z‖ ^ 2 := by
  unfold scalarTorusMeasure
  rw [integral_map_of_stronglyMeasurable
    (continuous_scalarTorusCoordinate rho).measurable
    continuous_secondChordSq.stronglyMeasurable]
  calc
    ∫ chi, secondChordSq (scalarTorusCoordinate rho chi)
        ∂CommutativeStateSpectralMeasure.stateSpectralMeasure
          ((P rho).vectorState (Complexification.mk z 0)
            (norm_mk_zero_eq_one hz)) =
      ∫ chi, ‖chi ((P rho).coordinate (1, 1)) - 1‖ ^ 2
        ∂CommutativeStateSpectralMeasure.stateSpectralMeasure
          ((P rho).vectorState (Complexification.mk z 0)
            (norm_mk_zero_eq_one hz)) := by
      apply integral_congr_ae
      filter_upwards [] with chi
      unfold secondChordSq scalarTorusCoordinate
      rw [coordinateAngle_toCircle, coordinateCircle_coe]
    _ = ‖rho (columnRoot (1, 1)) z - z‖ ^ 2 :=
      integral_columnRoot_displacement_sq rho z hz (1, 1)

theorem columnRoot_zero_one_mem_integralControlSet :
    columnRoot ((0 : Fin 2), (1 : R (X := X))) ∈ integralControlSet X := by
  let a : A2Root := ⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩
  have hm := integralControlElement_mem X (a, none)
  simpa [a, integralControlElement, integralControlCoefficient, columnRoot,
    columnSource] using hm

theorem columnRoot_one_one_mem_integralControlSet :
    columnRoot ((1 : Fin 2), (1 : R (X := X))) ∈ integralControlSet X := by
  let a : A2Root := ⟨((1 : Fin 3), (2 : Fin 3)), by decide⟩
  have hm := integralControlElement_mem X (a, none)
  simpa [a, integralControlElement, integralControlCoefficient, columnRoot,
    columnSource] using hm

theorem scalarTorusMeasure_verticalOuter_le
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) (delta : ℝ)
    (hdelta : 0 < delta)
    (hnear : ∀ s ∈ integralControlSet X, ‖rho s z - z‖ < delta) :
    (scalarTorusMeasure rho z hz).real verticalOuter ≤ delta ^ 2 / 2 := by
  have hroot := hnear _ columnRoot_zero_one_mem_integralControlSet
  have hintegral := two_mul_measureReal_verticalOuter_le_integral_firstChordSq
    (scalarTorusMeasure rho z hz)
  rw [integral_firstChordSq_scalarTorusMeasure rho z hz] at hintegral
  have hsq : ‖rho (columnRoot (0, 1)) z - z‖ ^ 2 < delta ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) hdelta.le).mpr hroot
  linarith

theorem scalarTorusMeasure_horizontalOuter_le
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) (delta : ℝ)
    (hdelta : 0 < delta)
    (hnear : ∀ s ∈ integralControlSet X, ‖rho s z - z‖ < delta) :
    (scalarTorusMeasure rho z hz).real horizontalOuter ≤ delta ^ 2 / 2 := by
  have hroot := hnear _ columnRoot_one_one_mem_integralControlSet
  have hintegral :=
    two_mul_measureReal_horizontalOuter_le_integral_secondChordSq
      (scalarTorusMeasure rho z hz)
  rw [integral_secondChordSq_scalarTorusMeasure rho z hz] at hintegral
  have hsq : ‖rho (columnRoot (1, 1)) z - z‖ ^ 2 < delta ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) hdelta.le).mpr hroot
  linarith

/-- The scalar torus spectral measure has uniformly small mass away from its
trivial character. -/
theorem scalarTorusMeasure_punctured_mass_le
    (rho : elementaryGroup (Fin 3) (R (X := X)) →* (E ≃ₗᵢ[ℝ] E))
    (z : E) (hz : ‖z‖ = 1) (delta : ℝ)
    (hdelta : 0 < delta)
    (hnear : ∀ s ∈ integralControlSet X, ‖rho s z - z‖ < delta) :
    (scalarTorusMeasure rho z hz).real (Set.univ \ {(0, 0)}) ≤
      (2 + Real.sqrt 10) ^ 2 * delta ^ 2 := by
  apply total_mass_le_of_four_shear_quasiInvariant
    (scalarTorusMeasure rho z hz) hdelta.le
    (scalarTorusMeasure_verticalOuter_le rho z hz delta hdelta hnear)
    (scalarTorusMeasure_horizontalOuter_le rho z hz delta hdelta hnear)
  · exact scalarTorusMeasure_measurableQuasiInvariantAtScale_g12Plus
      X rho z hz delta hdelta hnear
  · exact scalarTorusMeasure_measurableQuasiInvariantAtScale_g12Minus
      X rho z hz delta hdelta hnear
  · exact scalarTorusMeasure_measurableQuasiInvariantAtScale_g21Plus
      X rho z hz delta hdelta hnear
  · exact scalarTorusMeasure_measurableQuasiInvariantAtScale_g21Minus
      X rho z hz delta hdelta hnear

end
end IntegralColumnPlaneSpectralMassBound
end GroupApproximation

open GroupApproximation.IntegralColumnPlaneSpectralMassBound
