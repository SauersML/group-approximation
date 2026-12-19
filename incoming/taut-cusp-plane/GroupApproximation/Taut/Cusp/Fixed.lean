import GroupApproximation.Taut.Cusp.Lattice
import GroupApproximation.Taut.Cusp.Map
import GroupApproximation.Taut.Cusp.Statement
import GroupApproximation.Taut.Cusp.Torsion
import GroupApproximation.Taut.Lr.Center

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Fixed points on `L ^ r` for all lattices in a group of rank one

Let `G` be a group of rank one with a `CuspFrame`, in which the volume of the cusps decreases like
`exp (-Q t)`. If one lattice in `G` has fixed points for the affine actions on `L ^ r` of
`HasFixedLp`, for `2 < r < r₀` with `r₀ ≤ Q`, then all lattices have them
(`fixedPointsLr_of_frame`).

A lattice without torsion is integrable of every order below `Q` (`IsTight.exists_map`), so an
action can be induced to `G` and restricted to the other lattice. A lattice that is finitely
generated has a subgroup of finite index without torsion, by Selberg's lemma. If this subgroup has
a fixed point, the cocycle of the whole lattice is bounded, and it has a fixed point, too.

On paper this is contained in Theorem 8.6 of A. Marrakchi and M. de la Salle (arXiv:2001.02490),
which uses the induction of affine actions of U. Bader, A. Furman, T. Gelander and N. Monod (2007)
and the integrability of these lattices, due to R. Schwartz (2000).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GroupApproximation.Taut.Cusp

open Kazhdan (Domain)
open Lr (HasFixedLp FixedPointsLr)

/-- A cocycle that has a fixed point for a subgroup of finite index has a fixed point. -/
theorem exists_fixed_of_finite {Γ E : Type*} [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℝ} (hr : 0 < r) (hE : Lr.IsConvexNorm E r) (π : Γ →* (E ≃ₗᵢ[ℝ] E))
    {a : Γ → E} (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) {N : Subgroup Γ} [N.FiniteIndex] {x : E}
    (hx : ∀ γ ∈ N, π γ x + a γ = x) : ∃ y, ∀ γ, π γ y + a γ = y := by
  obtain ⟨T, hT, hTN⟩ := exists_representatives N
  obtain ⟨M, hM⟩ := (hT.image fun t => ‖a t⁻¹‖).bddAbove
  refine Lr.exists_fixed_point_of_bounded hr hE π ha (C := M + (‖x‖ + ‖x‖)) fun γ => ?_
  obtain ⟨t, ht, hγt⟩ := hTN γ
  have h1 : a γ = π (γ * t) (a t⁻¹) + a (γ * t) := by rw [← ha, mul_inv_cancel_right]
  have h2 : a (γ * t) = x - π (γ * t) x := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hx _ hγt
  have h3 : ‖a (γ * t)‖ ≤ ‖x‖ + ‖x‖ := by
    rw [h2]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ h3)
  rw [LinearIsometryEquiv.norm_map]
  exact hM (mem_image_of_mem _ ht)

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- **Fixed points for lattices without torsion.** -/
theorem exists_fixed_of_isTight {F : CuspFrame G} {Q r : ℝ} (hQ : F.HasDecay μ Q)
    {Γ Γ₀ : Subgroup G} (hΓ : Couplings.IsLattice μ Γ) (hΓ₀ : Couplings.IsLattice μ Γ₀)
    (h : F.IsTight Γ) {X H : Type} [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Fact (1 ≤ ENNReal.ofReal r)] (hr : 2 ≤ r)
    (hrQ : r < Q) {π : Γ →* (Lp H (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal r) m)}
    {a : Γ → Lp H (ENNReal.ofReal r) m} (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) (hfix : HasFixedLp Γ₀ H (ENNReal.ofReal r)) :
    ∃ f : Lp H (ENNReal.ofReal r) m, ∀ γ, π γ f + a γ = f := by
  haveI : Countable Γ := Couplings.countable_of_discrete hΓ.discrete
  haveI : Countable Γ₀ := Couplings.countable_of_discrete hΓ₀.discrete
  obtain ⟨D⟩ := exists_domain hΓ
  obtain ⟨D₀⟩ := exists_domain hΓ₀
  obtain ⟨F₀, h1, h2, h3⟩ := h.exists_map D hQ (two_pos.trans_le hr) hrQ π ha
  exact Lr.exists_fixed_point_of_induced D D₀ hr hπ ha hfix h1 h2 fun k => h3 k

/-- **Fixed points for all lattices from fixed points for one lattice.** -/
theorem fixedPointsLr_of_frame {F : CuspFrame G} {Q r₀ : ℝ} (hQ : F.HasDecay μ Q) (hr₀ : r₀ ≤ Q)
    (hfg : ∀ Γ : Subgroup G, Couplings.IsLattice μ Γ → Group.FG Γ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ρ : G →* (E →L[ℝ] E))
    (hρ : Function.Injective ρ) {Γ₀ : Subgroup G} (hΓ₀ : Couplings.IsLattice μ Γ₀)
    (hfix : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (r : ℝ)
      [Fact (1 ≤ ENNReal.ofReal r)], 2 < r → r < r₀ → HasFixedLp Γ₀ H (ENNReal.ofReal r)) :
    FixedPointsLr μ r₀ := by
  intro Γ hΓ X _ m _ _ _ _ H _ _ _ r _ hr hrr π a hπ ha
  haveI := hfg Γ hΓ
  obtain ⟨N, hN, htf⟩ := exists_torsionFree (ρ.comp Γ.subtype)
    (hρ.comp Γ.subtype_injective)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = N.map Γ.subtype := ⟨_, rfl⟩
  have hle : Δ ≤ Γ := by
    rw [hΔ]
    rintro _ ⟨γ, -, rfl⟩
    exact γ.2
  have hmem : ∀ γ : Γ, γ ∈ N → (γ : G) ∈ Δ := fun γ hγ => by
    rw [hΔ]
    exact ⟨γ, hγ, rfl⟩
  have hΔL : Couplings.IsLattice μ Δ := by
    obtain ⟨T, hT, hTN⟩ := exists_representatives N
    refine isLattice_of_finite hΓ hle (hT.image Subtype.val) fun γ hγ => ?_
    obtain ⟨t, ht, h1⟩ := hTN ⟨γ, hγ⟩
    exact ⟨t, mem_image_of_mem _ ht, t.2, hmem _ h1⟩
  have hΔt : ∀ γ ∈ Δ, IsOfFinOrder γ → γ = 1 := by
    intro γ hγ hfin
    rw [hΔ] at hγ
    obtain ⟨δ, hδ, rfl⟩ := hγ
    have h1 : IsOfFinOrder δ := (Γ.subtype_injective.isOfFinOrder_iff (f := Γ.subtype)).1 hfin
    rw [htf δ hδ h1, map_one]
  obtain ⟨ι, hι⟩ : ∃ ι : Δ →* Γ, ∀ δ : Δ, (ι δ : G) = δ := ⟨Subgroup.inclusion hle, fun _ => rfl⟩
  letI : MulAction Δ X := MulAction.compHom X ι
  have hsmul : ∀ (δ : Δ) (x : X), δ • x = ι δ • x := fun _ _ => rfl
  haveI : MeasurableConstSMul Δ X := ⟨fun δ => measurable_const_smul (ι δ)⟩
  haveI : SMulInvariantMeasure Δ X m :=
    ⟨fun δ s hs => SMulInvariantMeasure.measure_preimage_smul (ι δ) hs⟩
  obtain ⟨f, hf⟩ := exists_fixed_of_isTight hQ hΔL hΓ₀ (isTight_of_isLattice F hΔL hΔt) hr.le
    (hrr.trans_le hr₀) (π := π.comp ι) (a := fun δ => a (ι δ)) (fun δ f => by
      have h1 := hπ (ι δ) f
      simp only [hsmul, map_inv]
      exact h1) (fun γ δ => by
      rw [map_mul]
      exact ha (ι γ) (ι δ)) (hfix H r hr hrr)
  refine exists_fixed_of_finite (two_pos.trans hr) (Lr.isConvexNorm_Lp hr.le) π ha (N := N) (x := f)
    fun γ hγ => ?_
  have h1 : ι ⟨γ, hmem γ hγ⟩ = γ := Subtype.ext (hι _)
  have h2 := hf ⟨γ, hmem γ hγ⟩
  change π (ι ⟨γ, hmem γ hγ⟩) f + a (ι ⟨γ, hmem γ hγ⟩) = f at h2
  rwa [h1] at h2

end GroupApproximation.Taut.Cusp
