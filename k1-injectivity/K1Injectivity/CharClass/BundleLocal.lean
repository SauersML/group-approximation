/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleChart

/-! # Complex vector bundles in the projection model, VII: local triviality -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section Local

set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The intertwiner -/

/-- **The intertwiner** `z(x) = p x₀ · p x + (1 - p x₀)(1 - p x)`. -/
def intert (p : Bundle X ι) (x₀ x : X) : Matrix ι ι ℂ :=
  p x₀ * p x + (1 - p x₀) * (1 - p x)

theorem intert_def (p : Bundle X ι) (x₀ x : X) :
    intert p x₀ x = p x₀ * p x + (1 - p x₀) * (1 - p x) := rfl

theorem intert_self (p : Bundle X ι) (x₀ : X) : intert p x₀ x₀ = 1 := by
  have h : p x₀ * p x₀ = p x₀ := p.mul_self x₀
  have hexp : (1 - p x₀) * (1 - p x₀) = 1 - p x₀ - p x₀ + p x₀ * p x₀ := by noncomm_ring
  rw [intert_def, hexp, h]
  abel

/-- **The intertwining identity.**  This is the whole content of local
triviality; everything else is bookkeeping about invertibility. -/
theorem intert_mul (p : Bundle X ι) (x₀ x : X) :
    intert p x₀ x * p x = p x₀ * intert p x₀ x := by
  have hp : p x * p x = p x := p.mul_self x
  have hq : p x₀ * p x₀ = p x₀ := p.mul_self x₀
  have hL : (p x₀ * p x + (1 - p x₀) * (1 - p x)) * p x
      = p x₀ * (p x * p x) + (1 - p x₀) * (p x - p x * p x) := by noncomm_ring
  have hR : p x₀ * (p x₀ * p x + (1 - p x₀) * (1 - p x))
      = (p x₀ * p x₀) * p x + (p x₀ - p x₀ * p x₀) * (1 - p x) := by noncomm_ring
  rw [intert_def, hL, hR, hp, hq]
  simp

theorem continuous_intert (p : Bundle X ι) (x₀ : X) : Continuous (intert p x₀) :=
  (continuous_const.matrix_mul p.continuous).add
    (continuous_const.matrix_mul (continuous_const.sub p.continuous))

/-! ### The trivializing neighbourhood -/

/-- The set of points whose fibre the intertwiner identifies with the fibre over
`x₀`.  It is open and contains `x₀`. -/
def trivSet (p : Bundle X ι) (x₀ : X) : Set X := {x | (intert p x₀ x).det ≠ 0}

theorem isOpen_trivSet (p : Bundle X ι) (x₀ : X) : IsOpen (trivSet p x₀) := by
  have h : trivSet p x₀ = (fun x => (intert p x₀ x).det) ⁻¹' ({(0 : ℂ)}ᶜ) := rfl
  rw [h]
  exact IsOpen.preimage ((continuous_intert p x₀).matrix_det) isOpen_compl_singleton

theorem self_mem_trivSet (p : Bundle X ι) (x₀ : X) : x₀ ∈ trivSet p x₀ := by
  show (intert p x₀ x₀).det ≠ 0
  rw [intert_self, Matrix.det_one]
  exact one_ne_zero

theorem isUnit_det_intert {p : Bundle X ι} {x₀ x : X} (hx : x ∈ trivSet p x₀) :
    IsUnit (intert p x₀ x).det := isUnit_iff_ne_zero.mpr hx

theorem intert_mul_inv {p : Bundle X ι} {x₀ x : X} (hx : x ∈ trivSet p x₀) :
    intert p x₀ x * (intert p x₀ x)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_intert hx)

theorem inv_mul_intert {p : Bundle X ι} {x₀ x : X} (hx : x ∈ trivSet p x₀) :
    (intert p x₀ x)⁻¹ * intert p x₀ x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_intert hx)

theorem isUnit_det_inv_intert {p : Bundle X ι} {x₀ x : X} (hx : x ∈ trivSet p x₀) :
    IsUnit ((intert p x₀ x)⁻¹).det := by
  refine isUnit_iff_ne_zero.mpr ?_
  intro h
  have h1 : ((intert p x₀ x) * (intert p x₀ x)⁻¹).det = 1 := by
    rw [intert_mul_inv hx, Matrix.det_one]
  rw [Matrix.det_mul, h, mul_zero] at h1
  exact zero_ne_one h1

/-- The intertwining identity, read through the inverse. -/
theorem inv_intert_mul {p : Bundle X ι} {x₀ x : X} (hx : x ∈ trivSet p x₀) :
    (intert p x₀ x)⁻¹ * p x₀ = p x * (intert p x₀ x)⁻¹ := by
  have h := intert_mul p x₀ x
  calc (intert p x₀ x)⁻¹ * p x₀
      = (intert p x₀ x)⁻¹ * (p x₀ * (intert p x₀ x * (intert p x₀ x)⁻¹)) := by
        rw [intert_mul_inv hx, Matrix.mul_one]
    _ = (intert p x₀ x)⁻¹ * ((p x₀ * intert p x₀ x) * (intert p x₀ x)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (intert p x₀ x)⁻¹ * ((intert p x₀ x * p x) * (intert p x₀ x)⁻¹) := by rw [h]
    _ = ((intert p x₀ x)⁻¹ * intert p x₀ x) * (p x * (intert p x₀ x)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = p x * (intert p x₀ x)⁻¹ := by rw [inv_mul_intert hx, Matrix.one_mul]

theorem continuous_inv_intert (p : Bundle X ι) (x₀ : X) :
    Continuous fun x : ↥(trivSet p x₀) => (intert p x₀ (x : X))⁻¹ := by
  have hcont : Continuous fun x : ↥(trivSet p x₀) => intert p x₀ (x : X) :=
    (continuous_intert p x₀).comp continuous_subtypeVal
  have hdet : Continuous fun x : ↥(trivSet p x₀) => (intert p x₀ (x : X)).det :=
    hcont.matrix_det
  have hne : ∀ x : ↥(trivSet p x₀), (intert p x₀ (x : X)).det ≠ 0 := fun x => x.2
  have heq : (fun x : ↥(trivSet p x₀) => (intert p x₀ (x : X))⁻¹)
      = fun x : ↥(trivSet p x₀) =>
        ((intert p x₀ (x : X)).det)⁻¹ • (intert p x₀ (x : X)).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact (hdet.inv₀ hne).smul hcont.matrix_adjugate

/-! ### A finite trivializing cover of a compact base -/

/-- **A compact base has a finite trivializing cover.** -/
theorem exists_finite_trivializing_cover [CompactSpace X] (p : Bundle X ι) :
    ∃ s : Finset X, (Set.univ : Set X) ⊆ ⋃ x₀ ∈ s, trivSet p x₀ :=
  isCompact_univ.elim_finite_subcover (fun x₀ : X => trivSet p x₀)
    (fun x₀ => isOpen_trivSet p x₀)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, self_mem_trivSet p x⟩)

/-! ### The model fibres -/

/-- The fibre of the total space over a point, as a subspace of `ι → ℂ`. -/
def fibreSet (q : Matrix ι ι ℂ) : Set (ι → ℂ) := {v | q *ᵥ v = v}

/-- The fibre of the projective bundle over a point. -/
def projFibreSet (q : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  {r | rᴴ = r ∧ r * r = r ∧ r.trace = 1 ∧ q * r = r}

/-- The line spanned by a nonzero vector of the fibre is a point of the
projective fibre. -/
theorem lineOf_mem_projFibreSet {q : Matrix ι ι ℂ} {u : ι → ℂ} (hu : u ≠ 0)
    (hfix : q *ᵥ u = u) : lineOf u ∈ projFibreSet q :=
  ⟨conjTranspose_eq_of_isStarProjection (isStarProjection_lineOf hu),
    (isStarProjection_lineOf hu).isIdempotentElem.eq, trace_lineOf hu, mul_lineOf hfix⟩

/-- Every point of a projective fibre is the line spanned by a unit vector of the
fibre. -/
theorem exists_unitVector_of_mem_projFibreSet {q : Matrix ι ι ℂ} {r : Matrix ι ι ℂ}
    (hr : r ∈ projFibreSet q) :
    ∃ u ∈ unitVectors ι, r = rankOneProj u ∧ q *ᵥ u = u := by
  have hproj : IsStarProjection r := isStarProjection_matrix_iff.mpr ⟨hr.1, hr.2.1⟩
  obtain ⟨u, hu, hru⟩ := eq_rankOneProj_of_trace_one hproj hr.2.2.1
  refine ⟨u, hu, hru, ?_⟩
  have h : q * rankOneProj u = rankOneProj u := by rw [← hru]; exact hr.2.2.2
  have h2 : q *ᵥ (rankOneProj u *ᵥ u) = rankOneProj u *ᵥ u := by
    rw [Matrix.mulVec_mulVec, h]
  rwa [rankOneProj_mulVec_self hu] at h2

/-! ### The projectivized action of an invertible matrix -/

theorem conjNormalize_lineOf {κ : Type} [Fintype κ] (b : Matrix κ ι ℂ) {w : ι → ℂ}
    (hw : w ≠ 0) : conjNormalize b (lineOf w) = lineOf (b *ᵥ w) := by
  have hpos : 0 < Real.sqrt (eucNormSq w) := Real.sqrt_pos.mpr (eucNormSq_pos hw)
  have hc : (((Real.sqrt (eucNormSq w))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (inv_pos.mpr hpos))
  rw [lineOf_eq_rankOneProj_normalizeVec hw, conjNormalize_rankOneProj, normalizeVec_eq_smul,
    Matrix.mulVec_smul, lineOf_smul hc]

theorem mulVec_ne_zero_of_isUnit {a : Matrix ι ι ℂ} (ha : IsUnit a.det) {u : ι → ℂ}
    (hu : u ≠ 0) : a *ᵥ u ≠ 0 := by
  intro h
  refine hu ?_
  have h1 : a⁻¹ *ᵥ (a *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ha, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_zero] at h1
  exact h1.symm

/-- **An invertible intertwiner moves the projective fibre.** -/
theorem conjNormalize_mem_projFibreSet {a q q' : Matrix ι ι ℂ} (ha : IsUnit a.det)
    (hint : a * q = q' * a) {r : Matrix ι ι ℂ} (hr : r ∈ projFibreSet q) :
    conjNormalize a r ∈ projFibreSet q' := by
  obtain ⟨u, hu, hru, hqu⟩ := exists_unitVector_of_mem_projFibreSet hr
  have hune : u ≠ 0 := ne_zero_of_eucNormSq_eq_one hu
  have hau : a *ᵥ u ≠ 0 := mulVec_ne_zero_of_isUnit ha hune
  rw [hru, conjNormalize_rankOneProj]
  refine lineOf_mem_projFibreSet hau ?_
  calc q' *ᵥ (a *ᵥ u) = (q' * a) *ᵥ u := Matrix.mulVec_mulVec u q' a
    _ = (a * q) *ᵥ u := by rw [hint]
    _ = a *ᵥ (q *ᵥ u) := (Matrix.mulVec_mulVec u a q).symm
    _ = a *ᵥ u := by rw [hqu]

theorem conjNormalize_conjNormalize {a : Matrix ι ι ℂ} (ha : IsUnit a.det)
    {q : Matrix ι ι ℂ} {r : Matrix ι ι ℂ} (hr : r ∈ projFibreSet q) :
    conjNormalize a⁻¹ (conjNormalize a r) = r := by
  obtain ⟨u, hu, hru, -⟩ := exists_unitVector_of_mem_projFibreSet hr
  have hune : u ≠ 0 := ne_zero_of_eucNormSq_eq_one hu
  have hau : a *ᵥ u ≠ 0 := mulVec_ne_zero_of_isUnit ha hune
  rw [hru, conjNormalize_rankOneProj, conjNormalize_lineOf _ hau, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ha, Matrix.one_mulVec, lineOf_of_mem_unitVectors hu]

/-! ### The local trivializations -/

/-- The restriction of a bundle to a subspace of the base. -/
def restrictTo (p : Bundle X ι) (U : Set X) : Bundle ↥U ι :=
  comap ⟨Subtype.val, continuous_subtypeVal⟩ p

@[simp]
theorem restrictTo_apply (p : Bundle X ι) (U : Set X) (x : ↥U) :
    p.restrictTo U x = p (x : X) := rfl

end Local

end Bundle

end CharClass
end K1Injectivity
