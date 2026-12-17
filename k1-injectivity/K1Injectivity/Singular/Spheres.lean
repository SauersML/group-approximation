/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes, which are named below.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.Degree0

/-!
# The homology of spheres

The top homology of a sphere is `ℤ`, the homology above the dimension vanishes, and a real normed
space without one point has the homotopy type of a sphere.

In large part adapted from `akopjan/HamSandwich` (Apache License 2.0, written for Lean 4.28), commit
`76202dbbb6610ffcebbccfbf7a56f833a4c2a376`. Changed first for Lean and Mathlib 4.32 and then for
4.37; shortened to what is used here, renamed and merged.
-/

@[expose] public section

set_option autoImplicit false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false
-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

section

open CategoryTheory AlgebraicTopology Limits Metric

noncomputable section
namespace K1Injectivity.Singular

open AffineBarycentricSubdivision

variable (n : ℕ)

/-- The north pole of `Sⁿ⁺¹` as a unit vector `e₀`. -/
def northVec : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1

theorem norm_northVec : ‖northVec n‖ = 1 :=
  (PiLp.norm_single 2 (fun _ ↦ ℝ) _ _).trans norm_one

theorem northVec_zero : northVec n 0 = 1 := by
  simp [northVec]

theorem northVec_succ (i : Fin (n + 1)) : northVec n i.succ = 0 := by
  simp [northVec, Fin.succ_ne_zero]

/-- The squares of the coordinates of a unit vector add up to one. -/
theorem sum_sq_of_mem_sphere {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : ∑ i, v i ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq v
  rw [mem_sphere_zero_iff_norm.mp hv, one_pow] at h
  exact h.symm

/-- A vector whose squared coordinates add up to one is a unit vector. -/
theorem mem_sphere_of_sum_sq {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (hv : ∑ i, v i ^ 2 = 1) : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
  mem_sphere_zero_iff_norm.mpr ((pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp
    ((EuclideanSpace.real_norm_sq_eq v).trans hv))

/-- The north pole of `Sⁿ⁺¹`. -/
def northPole : Sphere (n + 1) :=
  ⟨northVec n, mem_sphere_zero_iff_norm.mpr (norm_northVec n)⟩

/-- The south pole of `Sⁿ⁺¹`, the antipode of the north pole. -/
def southPole : Sphere (n + 1) :=
  ⟨-northVec n, mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans (norm_northVec n))⟩

theorem northPole_ne_southPole : northPole n ≠ southPole n := by
  intro h
  have h0 : northVec n 0 = -(northVec n 0) :=
    congrArg (fun q : Sphere (n + 1) ↦ (q.val : EuclideanSpace ℝ (Fin (n + 2))) 0) h
  rw [northVec_zero] at h0
  norm_num at h0

/-- The upper punctured sphere `Sⁿ⁺¹ \ {north}`. -/
def upperPunctured : Set (Sphere (n + 1)) := {northPole n}ᶜ

/-- The lower punctured sphere `Sⁿ⁺¹ \ {south}`. -/
def lowerPunctured : Set (Sphere (n + 1)) := {southPole n}ᶜ

theorem isOpen_upperPunctured : IsOpen (upperPunctured n) :=
  isOpen_compl_singleton

theorem isOpen_lowerPunctured : IsOpen (lowerPunctured n) :=
  isOpen_compl_singleton

theorem upper_union_lower : upperPunctured n ∪ lowerPunctured n = Set.univ := by
  rw [upperPunctured, lowerPunctured, ← Set.compl_inter]
  rw [Set.compl_univ_iff, Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx1, hx2⟩
  rw [Set.mem_singleton_iff] at hx1 hx2
  exact northPole_ne_southPole n (hx1 ▸ hx2)

/-- The equatorial band `Sⁿ⁺¹ \ {north, south}`. -/
def sphereBand : Set (Sphere (n + 1)) := upperPunctured n ∩ lowerPunctured n

/-! ## Contractibility of the punctured spheres -/

/-- A sphere without one point is contractible, by stereographic projection. -/
theorem contractible_punctured (v : EuclideanSpace ℝ (Fin (n + 2))) (hv : ‖v‖ = 1)
    (p : Sphere (n + 1)) (hp : p.val = v) :
    ContractibleSpace (({p}ᶜ : Set (Sphere (n + 1)))) := by
  have htarget : ContractibleSpace ((stereographic hv).target) := by
    rw [stereographic_target]
    exact Homeomorph.contractibleSpace (Homeomorph.Set.univ _)
  have hsource : ({p}ᶜ : Set (Sphere (n + 1))) = (stereographic hv).source :=
    (congrArg (fun q : Sphere (n + 1) ↦ ({q}ᶜ : Set (Sphere (n + 1)))) (Subtype.ext hp)).trans
      (stereographic_source hv).symm
  exact Homeomorph.contractibleSpace
    ((Homeomorph.setCongr hsource).trans (stereographic hv).toHomeomorphSourceTarget)

instance contractible_upperPunctured : ContractibleSpace (upperPunctured n) :=
  contractible_punctured n (northVec n) (norm_northVec n) (northPole n) rfl

instance contractible_lowerPunctured : ContractibleSpace (lowerPunctured n) :=
  contractible_punctured n (-northVec n) ((norm_neg _).trans (norm_northVec n)) (southPole n) rfl

/-! ### Construction of the band ≃ Sⁿ homotopy equivalence -/

/-- The squared norm of the equatorial part (coordinates `1 .. n+1`) of a point of
`Sⁿ⁺¹`. -/
def eqNormSq (x : Sphere (n + 1)) : ℝ := ∑ i : Fin (n + 1), (x.val i.succ) ^ 2

theorem eqNormSq_eq (x : Sphere (n + 1)) : eqNormSq n x = 1 - (x.val 0) ^ 2 := by
  have h := sum_sq_of_mem_sphere x.2
  rw [Fin.sum_univ_succ] at h
  exact eq_sub_of_add_eq' h

/-- If the equatorial part vanishes, then so do its coordinates. -/
theorem eq_zero_of_eqNormSq {x : Sphere (n + 1)} (h : eqNormSq n x = 0) (i : Fin (n + 1)) :
    x.val i.succ = 0 :=
  sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h i
    (Finset.mem_univ i))

/-- A point whose coordinate zero is neither `1` nor `-1` lies in the band. -/
theorem mem_sphereBand {x : Sphere (n + 1)} (h1 : x.val 0 ≠ 1) (h2 : x.val 0 ≠ -1) :
    x ∈ sphereBand n := by
  refine Set.mem_inter (Set.mem_compl_singleton_iff.mpr fun h ↦ h1 ?_)
    (Set.mem_compl_singleton_iff.mpr fun h ↦ h2 ?_)
  · rw [h]
    exact northVec_zero n
  · rw [h]
    exact congrArg (fun r : ℝ ↦ -r) (northVec_zero n)

/-- A point with an equatorial coordinate different from zero lies in the band. -/
theorem mem_sphereBand_of_succ {x : Sphere (n + 1)} (i : Fin (n + 1)) (hi : x.val i.succ ≠ 0) :
    x ∈ sphereBand n := by
  have h := eqNormSq_eq n x
  refine mem_sphereBand n (fun h0 ↦ hi (eq_zero_of_eqNormSq n ?_ i))
    (fun h0 ↦ hi (eq_zero_of_eqNormSq n ?_ i))
  · rw [h, h0]
    norm_num
  · rw [h, h0]
    norm_num

theorem eqNormSq_pos {x : Sphere (n + 1)} (hx : x ∈ sphereBand n) : 0 < eqNormSq n x := by
  have hnonneg : 0 ≤ eqNormSq n x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  have hzero := eq_zero_of_eqNormSq n h0.symm
  have hsq : (x.val 0) ^ 2 = 1 := by
    have h := eqNormSq_eq n x
    linarith
  have hband := (Set.mem_inter_iff _ _ _).mp hx
  rcases sq_eq_one_iff.mp hsq with h | h
  · refine Set.mem_compl_singleton_iff.mp hband.1 (Subtype.ext (PiLp.ext fun i ↦ ?_))
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact h.trans (northVec_zero n).symm
    · exact (hzero j).trans (northVec_succ n j).symm
  · refine Set.mem_compl_singleton_iff.mp hband.2 (Subtype.ext (PiLp.ext fun i ↦ ?_))
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact h.trans (congrArg (fun r : ℝ ↦ -r) (northVec_zero n)).symm
    · exact (hzero j).trans
        ((congrArg (fun r : ℝ ↦ -r) (northVec_succ n j)).trans neg_zero).symm

/-- A point of the band has an equatorial coordinate different from zero. -/
theorem exists_succ_ne_zero {x : Sphere (n + 1)} (hx : x ∈ sphereBand n) :
    ∃ i : Fin (n + 1), x.val i.succ ≠ 0 := by
  refine not_forall.mp fun h ↦ (eqNormSq_pos n hx).ne' (Finset.sum_eq_zero fun i _ ↦ ?_)
  exact sq_eq_zero_iff.mpr (h i)

/-- The coordinates of the points of the band are continuous. -/
theorem continuous_band_coord (i : Fin (n + 2)) :
    Continuous (fun x : ↥(sphereBand n) ↦ (x.val.val : EuclideanSpace ℝ (Fin (n + 2))) i) :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).comp
    (continuous_subtypeVal.comp continuous_subtypeVal))

/-- The equatorial-projection map underlying `band → Sⁿ`: drop coordinate `0` and
normalize. -/
def fFun (x : Sphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (fun i => x.val i.succ / Real.sqrt (eqNormSq n x))

theorem fFun_mem {x : Sphere (n + 1)} (hx : x ∈ sphereBand n) :
    fFun n x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  have hpos := eqNormSq_pos n hx
  apply mem_sphere_of_sum_sq
  have e : ∀ i : Fin (n + 1), fFun n x i ^ 2 = x.val i.succ ^ 2 / eqNormSq n x := by
    intro i
    show (x.val i.succ / Real.sqrt (eqNormSq n x)) ^ 2 = _
    rw [div_pow, Real.sq_sqrt hpos.le]
  exact (Finset.sum_congr rfl fun i _ ↦ e i).trans
    ((Finset.sum_div _ _ _).symm.trans (div_self hpos.ne'))

theorem continuous_fFun_band :
    Continuous (fun x : ↥(sphereBand n) => (⟨fFun n x.val, fFun_mem n x.2⟩ : Sphere n)) := by
  have hsum : Continuous (fun x : ↥(sphereBand n) ↦ eqNormSq n x.val) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_band_coord n i.succ).pow 2
  have hc : Continuous (fun x : ↥(sphereBand n) ↦
      (fun i ↦ x.val.val i.succ / Real.sqrt (eqNormSq n x.val) : Fin (n + 1) → ℝ)) :=
    continuous_pi fun i ↦ (continuous_band_coord n i.succ).div hsum.sqrt
      fun x ↦ (Real.sqrt_pos.mpr (eqNormSq_pos n x.2)).ne'
  exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp hc) _

/-- The continuous map `band → Sⁿ`. -/
def bandToSphere : C(↥(sphereBand n), Sphere n) :=
  ⟨fun x => ⟨fFun n x.val, fFun_mem n x.2⟩, continuous_fFun_band n⟩

/-- The inclusion map underlying `Sⁿ → band`: prepend a `0` coordinate. -/
def gFun (y : Sphere n) : EuclideanSpace ℝ (Fin (n + 2)) :=
  (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm (Fin.cons 0 (fun i => y.val i))

theorem gFun_mem_sphere (y : Sphere n) :
    gFun n y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
  apply mem_sphere_of_sum_sq
  rw [Fin.sum_univ_succ]
  show (0 : ℝ) ^ 2 + ∑ i : Fin (n + 1), y.val i ^ 2 = 1
  rw [sum_sq_of_mem_sphere y.2]
  norm_num

theorem gFun_mem_band (y : Sphere n) :
    (⟨gFun n y, gFun_mem_sphere n y⟩ : Sphere (n + 1)) ∈ sphereBand n := by
  refine mem_sphereBand n ?_ ?_
  · show (0 : ℝ) ≠ 1
    norm_num
  · show (0 : ℝ) ≠ -1
    norm_num

theorem continuous_gFun :
    Continuous (fun y : Sphere n =>
      (⟨⟨gFun n y, gFun_mem_sphere n y⟩, gFun_mem_band n y⟩ : ↥(sphereBand n))) := by
  have hc : Continuous (fun y : Sphere n ↦
      (Fin.cons 0 (fun i ↦ y.val i) : Fin (n + 2) → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · show Continuous fun _ : Sphere n ↦ (0 : ℝ)
      exact continuous_const
    · show Continuous fun y : Sphere n ↦ (y.val : EuclideanSpace ℝ (Fin (n + 1))) j
      exact (continuous_apply j).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp continuous_subtypeVal)
  exact Continuous.subtype_mk (Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).comp hc) _) _

/-- The continuous map `Sⁿ → band`. -/
def sphereToBand : C(Sphere n, ↥(sphereBand n)) :=
  ⟨fun y => ⟨⟨gFun n y, gFun_mem_sphere n y⟩, gFun_mem_band n y⟩, continuous_gFun n⟩

theorem bandToSphere_comp_sphereToBand :
    (bandToSphere n).comp (sphereToBand n) = ContinuousMap.id (Sphere n) := by
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have h : eqNormSq n ⟨gFun n y, gFun_mem_sphere n y⟩ = 1 := by
    rw [eqNormSq_eq]
    show 1 - (0 : ℝ) ^ 2 = 1
    norm_num
  show y.val i / Real.sqrt (eqNormSq n ⟨gFun n y, gFun_mem_sphere n y⟩) = y.val i
  rw [h, Real.sqrt_one, div_one]

/-- The straight-line-on-the-sphere homotopy from `sphereToBand ∘ bandToSphere` to the
identity of the band. -/
def bandHomotopyFun (p : unitInterval × ↥(sphereBand n)) : EuclideanSpace ℝ (Fin (n + 2)) :=
  (1 - (p.1 : ℝ)) • ((sphereToBand n (bandToSphere n p.2)).val.val) + (p.1 : ℝ) • p.2.val.val

/-- Along the homotopy an equatorial coordinate is multiplied by a positive number. -/
theorem bandHomotopyFun_succ_ne_zero (p : unitInterval × ↥(sphereBand n)) (i : Fin (n + 1))
    (hi : p.2.val.val i.succ ≠ 0) : bandHomotopyFun n p i.succ ≠ 0 := by
  have hs : 0 < (Real.sqrt (eqNormSq n p.2.val))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (eqNormSq_pos n p.2.2))
  have h0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
  have h1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
  have hpos : 0 < (1 - (p.1 : ℝ)) * (Real.sqrt (eqNormSq n p.2.val))⁻¹ + (p.1 : ℝ) := by
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, sub_zero, one_mul, add_zero]
      exact hs
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) hs.le) h
  have e : bandHomotopyFun n p i.succ
      = ((1 - (p.1 : ℝ)) * (Real.sqrt (eqNormSq n p.2.val))⁻¹ + (p.1 : ℝ))
        * p.2.val.val i.succ := by
    show (1 - (p.1 : ℝ)) * (p.2.val.val i.succ / Real.sqrt (eqNormSq n p.2.val))
      + (p.1 : ℝ) * p.2.val.val i.succ = _
    ring
  rw [e]
  exact mul_ne_zero hpos.ne' hi

theorem bandHomotopyFun_ne_zero (p : unitInterval × ↥(sphereBand n)) :
    bandHomotopyFun n p ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_succ_ne_zero n p.2.2
  intro h
  exact bandHomotopyFun_succ_ne_zero n p i hi
    (congrArg (fun v : EuclideanSpace ℝ (Fin (n + 2)) ↦ v i.succ) h)

theorem bandHomotopy_mem_sphere (p : unitInterval × ↥(sphereBand n)) :
    (‖bandHomotopyFun n p‖⁻¹ • bandHomotopyFun n p) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (bandHomotopyFun_ne_zero n p))

theorem bandHomotopy_mem_band (p : unitInterval × ↥(sphereBand n)) :
    (⟨‖bandHomotopyFun n p‖⁻¹ • bandHomotopyFun n p, bandHomotopy_mem_sphere n p⟩ : Sphere (n + 1))
      ∈ sphereBand n := by
  obtain ⟨i, hi⟩ := exists_succ_ne_zero n p.2.2
  refine mem_sphereBand_of_succ n i ?_
  show ‖bandHomotopyFun n p‖⁻¹ * bandHomotopyFun n p i.succ ≠ 0
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (bandHomotopyFun_ne_zero n p)))
    (bandHomotopyFun_succ_ne_zero n p i hi)

theorem continuous_bandHomotopy :
    Continuous (fun p : unitInterval × ↥(sphereBand n) =>
      (⟨⟨‖bandHomotopyFun n p‖⁻¹ • bandHomotopyFun n p, bandHomotopy_mem_sphere n p⟩,
        bandHomotopy_mem_band n p⟩ : ↥(sphereBand n))) := by
  have ht : Continuous (fun p : unitInterval × ↥(sphereBand n) => (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hcomp : Continuous (fun p : unitInterval × ↥(sphereBand n) =>
      ((sphereToBand n) ((bandToSphere n) p.2)).val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp
      ((sphereToBand n).continuous.comp ((bandToSphere n).continuous.comp continuous_snd)))
  have hp2 : Continuous (fun p : unitInterval × ↥(sphereBand n) => p.2.val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
  have hfun : Continuous (bandHomotopyFun n) := by
    unfold bandHomotopyFun
    exact ((continuous_const.sub ht).smul hcomp).add (ht.smul hp2)
  have hscale : Continuous (fun p : unitInterval × ↥(sphereBand n) =>
      ‖bandHomotopyFun n p‖⁻¹) :=
    Continuous.inv₀ hfun.norm fun p => norm_ne_zero_iff.mpr (bandHomotopyFun_ne_zero n p)
  exact Continuous.subtype_mk
    (Continuous.subtype_mk (hscale.smul hfun) _) _

theorem bandHomotopy_zero (x : ↥(sphereBand n)) :
    (⟨⟨‖bandHomotopyFun n (0, x)‖⁻¹ • bandHomotopyFun n (0, x), bandHomotopy_mem_sphere n (0, x)⟩,
        bandHomotopy_mem_band n (0, x)⟩ : ↥(sphereBand n))
      = (sphereToBand n).comp (bandToSphere n) x := by
  have h : bandHomotopyFun n (0, x) = (sphereToBand n (bandToSphere n x)).val.val := by
    show (1 - (0 : ℝ)) • ((sphereToBand n (bandToSphere n x)).val.val)
      + (0 : ℝ) • x.val.val = _
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have hn : ‖(sphereToBand n (bandToSphere n x)).val.val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (sphereToBand n (bandToSphere n x)).val.2
  apply Subtype.ext
  apply Subtype.ext
  show ‖bandHomotopyFun n (0, x)‖⁻¹ • bandHomotopyFun n (0, x)
    = (sphereToBand n (bandToSphere n x)).val.val
  rw [h, hn, inv_one, one_smul]

theorem bandHomotopy_one (x : ↥(sphereBand n)) :
    (⟨⟨‖bandHomotopyFun n (1, x)‖⁻¹ • bandHomotopyFun n (1, x), bandHomotopy_mem_sphere n (1, x)⟩,
        bandHomotopy_mem_band n (1, x)⟩ : ↥(sphereBand n))
      = ContinuousMap.id _ x := by
  have h : bandHomotopyFun n (1, x) = x.val.val := by
    show (1 - (1 : ℝ)) • ((sphereToBand n (bandToSphere n x)).val.val)
      + (1 : ℝ) • x.val.val = _
    rw [sub_self, zero_smul, one_smul, zero_add]
  have hn : ‖x.val.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.val.2
  apply Subtype.ext
  apply Subtype.ext
  show ‖bandHomotopyFun n (1, x)‖⁻¹ • bandHomotopyFun n (1, x) = x.val.val
  rw [h, hn, inv_one, one_smul]

/-- The homotopy `sphereToBand ∘ bandToSphere ≃ id`. -/
def bandHomotopy :
    ContinuousMap.Homotopy ((sphereToBand n).comp (bandToSphere n)) (ContinuousMap.id _) where
  toFun p := ⟨⟨‖bandHomotopyFun n p‖⁻¹ • bandHomotopyFun n p, bandHomotopy_mem_sphere n p⟩,
    bandHomotopy_mem_band n p⟩
  continuous_toFun := continuous_bandHomotopy n
  map_zero_left := bandHomotopy_zero n
  map_one_left := bandHomotopy_one n

/-- The equatorial band `Sⁿ⁺¹ \ {north, south}` is homotopy equivalent to `Sⁿ`. -/
def sphereBandHomotopyEquiv : ContinuousMap.HomotopyEquiv (sphereBand n) (Sphere n) where
  toFun := bandToSphere n
  invFun := sphereToBand n
  left_inv := ⟨bandHomotopy n⟩
  right_inv := Eq.subst
    (motive := fun q ↦ ContinuousMap.Homotopic q (ContinuousMap.id (Sphere n)))
    (bandToSphere_comp_sphereToBand n).symm (ContinuousMap.Homotopic.refl _)

/-! ## Assembly of the Mayer–Vietoris step -/

/-- The space `Sⁿ⁺¹` as an object of `TopCat`, from the model `Sphere (n + 1)`. -/
abbrev sphereSpace : TopCat.{0} := TopCat.of (Sphere (n + 1))

/-- The upper punctured sphere as an open set of `Sⁿ⁺¹`. -/
def upperOpens : TopologicalSpace.Opens (sphereSpace n) :=
  ⟨upperPunctured n, isOpen_upperPunctured n⟩

/-- The lower punctured sphere as an open set of `Sⁿ⁺¹`. -/
def lowerOpens : TopologicalSpace.Opens (sphereSpace n) :=
  ⟨lowerPunctured n, isOpen_lowerPunctured n⟩

instance contractible_upperOpens :
    ContractibleSpace (upperOpens n : Set (sphereSpace n)) := contractible_upperPunctured n

instance contractible_lowerOpens :
    ContractibleSpace (lowerOpens n : Set (sphereSpace n)) := contractible_lowerPunctured n

theorem upperOpens_sup_lowerOpens : upperOpens n ⊔ lowerOpens n = ⊤ := by
  apply TopologicalSpace.Opens.ext
  exact (TopologicalSpace.Opens.coe_sup _ _).trans (upper_union_lower n)

end K1Injectivity.Singular

end

end

section

open CategoryTheory AlgebraicTopology Limits TopologicalSpace

noncomputable section
namespace K1Injectivity.Singular

open AffineBarycentricSubdivision

/-! ## Setup for the circle cover (the `n = 0` specialization) -/

/-- The circle `S¹` as a `TopCat` (the `n = 0` instance of `sphereSpace`). -/
abbrev circleTop : TopCat.{0} := sphereSpace 0

/-- The upper-punctured open cover member. -/
abbrev circU : Opens circleTop := upperOpens 0

/-- The lower-punctured open cover member. -/
abbrev circV : Opens circleTop := lowerOpens 0

theorem circUV_top : circU ⊔ circV = ⊤ := upperOpens_sup_lowerOpens 0

/-- The equatorial band `S¹ \ {north, south}` as a subset. -/
abbrev circBand : Set circleTop := (circU : Set circleTop) ∩ (circV : Set circleTop)

/-! ## Reduced `H₀(S⁰) ≅ ℤ` -/

/-- A point of `S⁰`. -/
instance instNonemptySphere0 : Nonempty (Sphere 0) :=
  ⟨⟨EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr ((PiLp.norm_single 2 (fun _ ↦ ℝ) _ _).trans norm_one)⟩⟩

/-
`S⁰` has exactly two points.
-/
theorem sphere0_equiv_fin2 : Nonempty (Sphere 0 ≃ Fin 2) := by
  let p : Sphere 0 := ⟨EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr ((PiLp.norm_single 2 (fun _ ↦ ℝ) _ _).trans norm_one)⟩
  have hp0 : (p.val : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 1 := by simp [p]
  have hp : p ≠ -p := by
    intro h
    have h0 : (p.val : EuclideanSpace ℝ (Fin (0 + 1))) 0
        = -((p.val : EuclideanSpace ℝ (Fin (0 + 1))) 0) :=
      congrArg (fun q : Sphere 0 ↦ (q.val : EuclideanSpace ℝ (Fin (0 + 1))) 0) h
    rw [hp0] at h0
    norm_num at h0
  have hinj : Function.Injective (fun b : Bool ↦ cond b p (-p)) := by
    intro a b h
    cases a with
    | false =>
      cases b with
      | false => rfl
      | true => exact absurd h.symm hp
    | true =>
      cases b with
      | false => exact absurd h hp
      | true => rfl
  have hsurj : Function.Surjective (fun b : Bool ↦ cond b p (-p)) := by
    intro y
    rcases sphere_zero_eq_or_neg y p with h | h
    · exact ⟨true, h.symm⟩
    · exact ⟨false, h.symm⟩
  exact ⟨(finTwoEquiv.trans (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).symm⟩

end K1Injectivity.Singular

end

end

section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

namespace K1Injectivity.Singular

open AffineBarycentricSubdivision

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! ## General-coefficient homology homotopy invariance -/

/-
Homotopic `TopCat` maps induce equal maps on the `k`-th homology of the
singular chain complex with coefficients in an arbitrary module `Mod`.
-/
theorem homologyMap_eq_of_homotopic_module (R : Type) [CommRing R] (Mod : ModuleCat.{0} R)
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : ContinuousMap.Homotopy f.hom g.hom) (k : ℕ) :
    HomologicalComplex.homologyMap
        (((singularChainComplexFunctor (ModuleCat.{0} R)).obj Mod).map f) k
      = HomologicalComplex.homologyMap
        (((singularChainComplexFunctor (ModuleCat.{0} R)).obj Mod).map g) k :=
  ((show TopCat.Homotopy f g from H).singularChainComplexFunctorObjMap Mod).homologyMap_eq k

/-
Homology iso from a homotopy equivalence of spaces, over general coefficients
`Mod`.
-/
def homologyIsoOfHomotopyEquivModule (R : Type) [CommRing R] (Mod : ModuleCat.{0} R) (k : ℕ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj Mod).obj (TopCat.of X)).homology k ≅
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj Mod).obj (TopCat.of Y)).homology k where
  hom := HomologicalComplex.homologyMap
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj Mod).map (TopCat.ofHom e.toFun)) k
  inv := HomologicalComplex.homologyMap
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj Mod).map (TopCat.ofHom e.invFun)) k
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
      show TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun
        = TopCat.ofHom (e.invFun.comp e.toFun) from rfl,
      homologyMap_eq_of_homotopic_module R Mod
        (f := TopCat.ofHom (e.invFun.comp e.toFun)) (g := 𝟙 (TopCat.of X))
        (e.left_inv.some) k]
    simp
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
      show TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun
        = TopCat.ofHom (e.toFun.comp e.invFun) from rfl,
      homologyMap_eq_of_homotopic_module R Mod
        (f := TopCat.ofHom (e.toFun.comp e.invFun)) (g := 𝟙 (TopCat.of Y))
        (e.right_inv.some) k]
    simp

end K1Injectivity.Singular

end

end

section

noncomputable section

namespace K1Injectivity.AlgTop

/-! ## 1. A punctured normed space and its unit sphere -/

theorem contractibleSpace_Ioi_zero : ContractibleSpace ↥(Set.Ioi (0 : ℝ)) :=
  (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by norm_num⟩

/-- **In any real normed space the complement of the origin is homotopy equivalent to the
unit sphere.** Polar coordinates plus contractibility of the radial factor. -/
def puncturedHomotopyEquivSphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousMap.HomotopyEquiv ↥({0}ᶜ : Set E) ↥(Metric.sphere (0 : E) 1) := by
  have := contractibleSpace_Ioi_zero
  refine ((homeomorphUnitSphereProd E).toHomotopyEquiv).trans ?_
  refine (ContinuousMap.HomotopyEquiv.prodCongr
    (ContinuousMap.HomotopyEquiv.refl ↥(Metric.sphere (0 : E) 1))
    (ContractibleSpace.hequiv_unit ↥(Set.Ioi (0 : ℝ))).some).trans ?_
  exact (Homeomorph.prodUnique ↥(Metric.sphere (0 : E) 1) Unit).toHomotopyEquiv

end K1Injectivity.AlgTop

end

end
