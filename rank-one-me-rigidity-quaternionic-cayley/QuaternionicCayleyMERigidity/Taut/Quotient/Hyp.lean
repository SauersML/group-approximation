/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Coupling
public import QuaternionicCayleyMERigidity.Taut.Frame.Sides
public import QuaternionicCayleyMERigidity.Taut.Lattice.Proper
public import QuaternionicCayleyMERigidity.Taut.Quotient.Family
public import QuaternionicCayleyMERigidity.Taut.Quotient.Motion

/-!
# The degree of an equivariant family of maps of hyperbolic space

`Γ` is a torsion-free cocompact lattice in the group of the hyperbolic form over `K`, it preserves the
orientation, and `Ω` is an ergodic coupling of `Γ` with itself. A measurable family of locally
Lipschitz maps `Q ω` of hyperbolic space, equivariant from side `i` of the coupling to side `j`, whose
minors of order `N - 1` and `N` are integrable over the quotient, has a degree: there is an integer
`d` such that the integral of `Jac (Q ω) · q(ω, Q ω y)` over the quotient on side `i` is `d` times the
integral of `q` over the quotient on side `j`, for every bounded measurable invariant `q`
(`exists_hasDegree`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function Module
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

open Deform

section Sides

variable {Γ : Type*} [Group Γ] {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]

theorem surjective_side (i : Bool) : Surjective (side (Γ := Γ) i) := by
  intro g
  cases i
  · exact ⟨(1, g), rfl⟩
  · exact ⟨(g, 1), rfl⟩

/-- A fundamental domain on one side is one in the sense of Mathlib. -/
theorem isFundamentalDomain_side {m : Measure Ω} {i : Bool} {X : Set Ω}
    (h : IsSideDomain (Γ := Γ) m i X) : IsFundamentalDomain (side (Γ := Γ) i).ker X m where
  nullMeasurableSet := h.measurableSet.nullMeasurableSet
  ae_covers := by
    filter_upwards [h.existsUnique] with ω hω
    obtain ⟨γ, ⟨h1, h2⟩, -⟩ := hω
    exact ⟨⟨γ, MonoidHom.mem_ker.2 h1⟩, h2⟩
  aedisjoint := by
    intro a b hab
    change m (a • X ∩ b • X) = 0
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h.existsUnique] with ω hω hmem
    have ha : a⁻¹ • ω ∈ X := mem_smul_set_iff_inv_smul_mem.1 hmem.1
    have hb : b⁻¹ • ω ∈ X := mem_smul_set_iff_inv_smul_mem.1 hmem.2
    have h1 : ((a⁻¹ : (side (Γ := Γ) i).ker) : Γ × Γ) = ((b⁻¹ : (side (Γ := Γ) i).ker) : Γ × Γ) :=
      hω.unique ⟨MonoidHom.mem_ker.1 a⁻¹.2, ha⟩ ⟨MonoidHom.mem_ker.1 b⁻¹.2, hb⟩
    exact hab (inv_injective (Subtype.ext h1))

end Sides

open scoped ChartAction

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- A cocompact lattice is countable. -/
theorem countable_of_isUniformLattice {Γ : Subgroup (hypGroup K n)} (hΓ : IsUniformLattice Γ) :
    Countable Γ := by
  have hu := uniformActionOfLattice K n Γ hΓ
  have h1 : (⋃ j : ℕ, {g : Γ | ∃ y ∈ Metric.closedBall (0 : Hyp K n) j,
      g • y ∈ Metric.closedBall (0 : Hyp K n) j}) = univ := by
    refine eq_univ_of_forall fun g => ?_
    obtain ⟨j, hj⟩ := exists_nat_ge (dist (g • (0 : Hyp K n)) 0)
    exact mem_iUnion.2 ⟨j, 0, Metric.mem_closedBall_self (Nat.cast_nonneg j), hj⟩
  rw [← countable_univ_iff, ← h1]
  exact countable_iUnion fun j => (hu.finite_inter _ _ (Hyp.isCompact_closedBall_zero _)
    (Hyp.isCompact_closedBall_zero _)).countable

variable [MeasurableSpace K] [BorelSpace K]

/-- The lattice acts in the chart by isometries that preserve the orientation, and properly. -/
theorem frameAction_of_lattice {L : V K n → V K n ≃L[ℝ] V K n}
    (hL : ∀ y, (L y : V K n →L[ℝ] V K n) = frame y) (hp : ∀ y, 0 < (L y : V K n →L[ℝ] V K n).det)
    (μ : Measure (V K n)) [μ.IsAddHaarMeasure] {Γ : Subgroup (hypGroup K n)}
    (hΓ : IsUniformLattice Γ) (hO : OrientedInChart Γ (Hyp.val : Hyp K n → V K n)) :
    FrameAction μ L Γ where
  differentiable g := (contDiff_smul (g : hypGroup K n)).differentiable one_ne_zero
  norm_eq g := norm_frameDeriv_smul hL (g : hypGroup K n)
  det_eq_one g := det_frameDeriv_smul hL hp hO g
  measurePreserving g := measurePreserving_motion hL hp μ (g : hypGroup K n)
  finite A hA := by
    have hc : IsCompact ((chart : V K n → Hyp K n) '' A) := hA.image chart.continuous
    refine ((uniformActionOfLattice K n Γ hΓ).finite_inter _ _ hc hc).subset ?_
    rintro g ⟨y, hy, hgy⟩
    exact ⟨chart y, mem_image_of_mem _ hy, g • y, hgy, chart_smul (g : hypGroup K n) y⟩

/-- **The degree of an equivariant family of maps of hyperbolic space.** -/
theorem exists_hasDegree (hn : 2 ≤ n) {B : Type*} [MeasurableSpace B] (𝓗 : Space (V K n) B)
    (hL : ∀ y, (𝓗.L y : V K n →L[ℝ] V K n) = frame y) {Γ : Subgroup (hypGroup K n)}
    (hΓ : IsUniformLattice Γ) (hO : OrientedInChart Γ (Hyp.val : Hyp K n → V K n))
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] {m : Measure Ω}
    (hc : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m) {i j : Bool} {X X' : Set Ω}
    (hX : IsSideDomain (Γ := Γ) m i X) (hX' : IsSideDomain (Γ := Γ) m j X') {D : Set (V K n)}
    (hD : MeasurableSet D) (hDc : IsCompact (closure D)) (hDu : ∀ y, ∃! g : Γ, g • y ∈ D)
    {Q : Ω → V K n → V K n} (hQ : Measurable fun p : Ω × V K n => Q p.1 p.2)
    (hQL : ∀ᵐ ω ∂m, LocallyLipschitz (Q ω)) (hQe : Equivariant (Γ := Γ) m i j Q)
    (hint : ∀ k, k = finrank ℝ (V K n) - 1 ∨ k = finrank ℝ (V K n) →
      Integrable (fun p : Ω × V K n => minorNorm k (frameDeriv 𝓗.L (Q p.1) p.2))
        ((m.prod 𝓗.vol).restrict (X ×ˢ D))) :
    ∃ d : ℤ, HasDegree ((m.prod 𝓗.vol).restrict (X ×ˢ D)) ((m.prod 𝓗.vol).restrict (X' ×ˢ D))
      (Invariant (Γ := Γ) m j) (fun p => (frameDeriv 𝓗.L (Q p.1) p.2).det) Q d := by
  haveI := countable_of_isUniformLattice hΓ
  haveI : SigmaFinite m := hc.sigmaFinite
  haveI : MeasurableConstSMul (Γ × Γ) Ω := hc.measurableConstSMul
  haveI : ErgodicSMul (Γ × Γ) Ω m := he.ergodicSMul hc
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ (V K n) = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rw [finrank_V]
    exact (Nat.mul_pos (by omega) finrank_pos).ne'
  obtain ⟨ρ, C, hρ, hρc, hρL⟩ := exists_potential (K := K) (n := n)
  have hρL' : ∀ y v, |fderiv ℝ ρ y v| ≤ C * ‖𝓗.L y v‖ := by
    intro y v
    have h1 : 𝓗.L y v = frame y v := congrArg (fun A : V K n →L[ℝ] V K n => A v) (hL y)
    rw [h1]
    exact hρL y v
  exact exists_hasDegree_of_action (μ := volume) (Q := Q) (φ := side i) (ψ := side j) 𝓗.L_cont
    𝓗.L_det hk hρ hρc hρL' (frameAction_of_lattice hL 𝓗.L_det volume hΓ hO) (surjective_side i)
    (surjective_side j) (isFundamentalDomain_side hX) (isFundamentalDomain_side hX')
    hX'.measure_ne_top (IsFundamentalDomain.mk' hD.nullMeasurableSet hDu) hDc hQ hQL hQe
    fun r hr => hint r (by omega)

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
