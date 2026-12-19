/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.PlaneMain
public import HyperbolicLatticeCouplings.Taut.Lr.Cocompact
public import HyperbolicLatticeCouplings.Taut.Lr.Convex
public import HyperbolicLatticeCouplings.Taut.Lr.Moving
public import HyperbolicLatticeCouplings.Taut.Lr.OrbitCommute
public import HyperbolicLatticeCouplings.Taut.Lr.PlaneHarmonic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Fixed points of lattices of the Cayley hyperbolic plane on `L ^ r`

Let `Γ` be a discrete subgroup with compact quotient of the group `CayleyIsom` of all isometries of
the Cayley hyperbolic plane; it may have torsion. Let `Γ` act on a space `X` and preserve a measure,
and let it act by affine isometries on `L ^ r` of `X` with values in a Hilbert space, such that the
linear part moves the norms of the values by the action on `X`. If `2 < r < (26 + 4 √33) / 3`, about
`16.3`, there is a fixed point (`exists_fixed_point_cayley`). The group `CayleyIsom` is the
exceptional group `F₄(-20)`; that fact is neither proved nor used here.

This is not every action by isometries: those that also rescale the measure are not covered here.
The step from those to actions like these is a theorem of A. Marrakchi and M. de la Salle
(arXiv:2001.02490). It is carried out in the folder `Taut/Isometries`, and the result for all
isometric actions of these lattices is in `Taut/Isometries/Lattices.lean`.

The proof is the one of the file `Full` for `Sp(n,1)`. The cocycle has its values in the closed
subspace `moving` of `L ^ r` without invariant vectors, and there property (T) makes averages
contract. So there is an equivariant function on the group with values in the subspace that is equal
to its averages over a function of the distance, and it is harmonic (`exists_harmonic`). By the file
`PlaneHarmonic` it is constant, and its value is a fixed point. Property (T) of the group is due to
B. Kostant, and that lattices inherit it to D. Kazhdan. The use of the subspace is due to U. Bader,
A. Furman, T. Gelander and N. Monod (2007). For semisimple groups the harmonic function was found in
this way by K. Boucher and G. Grützner (arXiv:2601.06322). For the credit of the other steps, to N.
Mok, P. Pansu, K. Corlette and K. Uhlenbeck, see the file `PlaneHarmonic`.
-/

@[expose] public section

open MeasureTheory Topology
open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine

open Kazhdan.Orbit
open Kazhdan (Domain IsNine IsPlaneGapData turned)

/-! ### The harmonic function -/

section Harmonic

variable {W E G α ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Fintype α]
  {σ : W →L[ℝ] ℝ} {Y : E →ₗ[ℝ] W →L[ℝ] W} {p : G → W} {rot : E → ℝ → G}

/-- **An equivariant harmonic function.** If averages contract, there is a continuous function that
is equivariant for the affine action, is equal to its averages over the density, and has the average
0 over the Laplacian of the density. -/
theorem exists_harmonic (hO : IsOrbit σ Y p rot) (hN : HasSwap fun g => σ (p g)) {μ : Measure G}
    [μ.IsHaarMeasure] (e : OrthonormalBasis α ℝ E) {Γ : Subgroup G} [Countable Γ]
    (hd : DiscreteTopology Γ) (D : Domain μ Γ) (hD : IsCompact (closure D.carrier)) {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] {π : Γ →* (B ≃ₗᵢ[ℝ] B)} {a : Γ → B}
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) {b : ℝ → ℝ} (hb : IsProfile b)
    (hlap : IsRadial (fun g => σ (p g)) (fn p (lap σ Y e (base σ hb))))
    (h0 : ∀ g, 0 ≤ fn p (base σ hb) g) (h1 : ∫ g, fn p (base σ hb) g ∂μ = 1) {r c : ℝ}
    (hr : 1 ≤ r) (hc1 : c < 1)
    (hcr : ∀ u : G → B, Continuous u → (∀ (γ : Γ) (g : G), u (γ • g) = π γ (u g)) →
      ∫ g in D.carrier, ‖conv μ (fn p (base σ hb)) u g‖ ^ r ∂μ ≤
        c * ∫ g in D.carrier, ‖u g‖ ^ r ∂μ) :
    ∃ u : G → B, Continuous u ∧ (∀ (γ : Γ) (g : G), u (γ • g) = π γ (u g) + a γ) ∧
      (∀ g, conv μ (fn p (base σ hb)) u g = u g) ∧
        ∀ g, conv μ (fn p (lap σ Y e (base σ hb))) u g = 0 := by
  have hp := hO.continuous_fn (base σ hb)
  have hpc := hO.hasCompactSupport_fn (base σ hb)
  have hq := hO.continuous_fn (lap σ Y e (base σ hb))
  have hqc := hO.hasCompactSupport_fn (lap σ Y e (base σ hb))
  have hbase : IsRadial (fun g => σ (p g)) (fn p (base σ hb)) := fun _ _ h => congrArg b h
  obtain ⟨u, hu, hi, hP⟩ := exists_conv_eq (π := π) (b := a) hd D hD ha hp hpc h0 h1 hr hc1 hcr
  refine ⟨u, hu, hi, hP, ?_⟩
  have hSc : Continuous (conv μ (fn p (lap σ Y e (base σ hb))) u) := continuous_conv hq hqc hu
  have hSi : ∀ (γ : Γ) (g : G), conv μ (fn p (lap σ Y e (base σ hb))) u (γ • g) =
      π γ (conv μ (fn p (lap σ Y e (base σ hb))) u g) := fun γ g =>
    jet_affine hO (μ := μ) hu (fun k => (congrArg u (mul_assoc (γ : G) g k)).trans
      (hi γ (g * k))) (integral_fn_lap hO μ e (base σ hb))
  have hPS : ∀ g, conv μ (fn p (base σ hb)) (conv μ (fn p (lap σ Y e (base σ hb))) u) g =
      conv μ (fn p (lap σ Y e (base σ hb))) u g := fun g => by
    have h2 := conv_comm (μ := μ) hN hp hpc hbase hq hqc hlap hu g
    rw [show conv μ (fn p (base σ hb)) u = u from funext hP] at h2
    exact h2.symm
  have h2 := hcr _ hSc hSi
  simp only [hPS] at h2
  refine eq_zero_of_setIntegral_le D hD hSc (fun γ g => by
    rw [hSi, LinearIsometryEquiv.norm_map]) (zero_lt_one.trans_le hr) ?_
  by_contra h3
  have h4 := mul_pos (sub_pos.2 hc1) (not_le.1 h3)
  linarith

end Harmonic

/-! ### The fixed point -/

/-- **A fixed point from a formula for the curvature.** This is the theorem for any group with an
orbit map whose vector fields have the brackets of the Cayley hyperbolic plane. -/
theorem exists_fixed_point_of_isOrbit {W E G ι α : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype ι] [Fintype α]
    {σ : W →L[ℝ] ℝ} {Y : E →ₗ[ℝ] W →L[ℝ] W} {p : G → W} {rot : E → ℝ → G}
    (hO : IsOrbit σ Y p rot) (hN : HasSwap fun g => σ (p g)) {μ : Measure G} [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (e : OrthonormalBasis α ℝ E) {S : ι → E →ₗ[ℝ] E} (hS : IsNine S)
    (hι : Fintype.card ι = 9) (hα : Fintype.card α = 16)
    (hlap : ∀ {b : ℝ → ℝ} (hb : IsProfile b),
      IsRadial (fun g => σ (p g)) (fn p (lap σ Y e (base σ hb))))
    (hX : ∀ {b : ℝ → ℝ} (hb : IsProfile b),
      IsPlaneGapData S (ops σ Y) (0 : Test σ →ₗ[ℝ] ℝ) (base σ hb))
    {Γ : Subgroup G} (hd : DiscreteTopology Γ)
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    {X : Type} [MeasurableSpace X] {m : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X m] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s : ℝ} (hs0 : 0 < s) (hs : 9 * s ^ 2 < 120 * s + 128)
    [Fact (1 ≤ ENNReal.ofReal (s + 2))]
    (π : Γ →* (Lp H (ENNReal.ofReal (s + 2)) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m))
    (hπ : ∀ γ f, ∀ᵐ y ∂m, ‖π γ f y‖ = ‖f (γ⁻¹ • y)‖) (a : Γ → Lp H (ENNReal.ofReal (s + 2)) m)
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    ∃ f : Lp H (ENNReal.ofReal (s + 2)) m, ∀ γ, π γ f + a γ = f := by
  classical
  have hr2 : 2 ≤ s + 2 := by linarith
  have hr1 : 1 ≤ s + 2 := by linarith
  haveI := hd
  haveI : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨D₀, hD₀, hD, hDu⟩ :=
    fundamentalDomainOfUniform Γ G (isUniformAction_of_cocompact hd hc)
  obtain ⟨D, rfl⟩ : ∃ D : Domain μ Γ, D.carrier = D₀ :=
    ⟨⟨D₀, hD₀, ((measure_mono subset_closure).trans_lt hD.measure_lt_top).ne, hDu⟩, rfl⟩
  -- a density that contracts on the subspace
  obtain ⟨Q, ε, hQ⟩ := hT
  obtain ⟨ε', hε', hmov⟩ := exists_moved_of_mem π hπ hs0.le hQ
  obtain ⟨K, hK, hcon⟩ := exists_contraction_rpow.{0, 0} (μ := μ) Q D hD
  obtain ⟨b, hb, h0, h1, hpos⟩ := exists_profile_pos hO μ hK
  have hp := hO.continuous_fn (base σ hb)
  have hpc := hO.hasCompactSupport_fn (base σ hb)
  obtain ⟨c, -, hc1, hcr⟩ := hcon _ hp hpc h0 h1 hpos hε' hr1
  haveI : CompleteSpace (moving π hs0.le) := (isClosed_moving π hs0.le).completeSpace_coe
  have hM : IsConvexNorm (moving π hs0.le) (s + 2) := fun x y => isConvexNorm_Lp hr2 x.1 y.1
  have ham := cocycle_mem_moving ⟨Q, ε, hQ⟩ π hπ hs0.le ha
  -- the harmonic function
  obtain ⟨v, hv, hvi, hvP, hvS⟩ := exists_harmonic hO hN (μ := μ) e hd D hD
    (π := onMoving π hπ hs0.le) (a := fun γ => ⟨a γ, ham γ⟩) (fun γ δ => Subtype.ext (ha γ δ)) hb
    (hlap hb) h0 h1 hr1 hc1 fun u hu hi => hcr _ (onMoving π hπ hs0.le) hM hmov u hu hi
  obtain ⟨u, hu⟩ : ∃ u : G → Lp H (ENNReal.ofReal (s + 2)) m, ∀ g, u g = v g := ⟨_, fun _ => rfl⟩
  have hu' : u = fun g => (v g : Lp H (ENNReal.ofReal (s + 2)) m) := funext hu
  have huc : Continuous u := by
    rw [hu']
    exact continuous_subtype_val.comp hv
  have hui : ∀ (γ : Γ) (g : G), u (γ • g) = π γ (u g) + a γ := fun γ g =>
    (hu _).trans ((congrArg Subtype.val (hvi γ g)).trans
      (congrArg (fun x => π γ x + a γ) (hu g).symm))
  have hconv : ∀ (φ : Test σ) (g : G), conv μ (fn p φ) u g = conv μ (fn p φ) v g := fun φ g => by
    rw [hu']
    exact (moving π hs0.le).subtypeL.integral_comp_comm
      (integrable_conv (μ := μ) (hO.continuous_fn φ) (hO.hasCompactSupport_fn φ) hv g)
  have hP : ∀ g, conv μ (fn p (base σ hb)) u g = u g := fun g => by rw [hconv, hvP, hu]
  have hL : ∀ g, jet hO μ huc g (turned e (ops σ Y) (base σ hb) LinearMap.id) = 0 := fun g => by
    change conv μ (fn p (lap σ Y e (base σ hb))) u g = 0
    rw [hconv, hvS, Submodule.coe_zero]
  -- it is constant
  have hconst := eq_of_jet_eq_zero hO hb e huc hP fun g k =>
    first_eq_zero hO e S hb huc hui D hD (hX hb) hS hι hα hs0 hs hπ hL g k
  refine ⟨u 1, fun γ => ?_⟩
  rw [← hui γ 1]
  exact hconst _

/-! ### The Cayley hyperbolic plane -/

open Kazhdan (Fits planeRot field size pos)
open Plane Plane.Model Cayley.Octo

/-- Some isometry exchanges the centre with its image under a given isometry. -/
theorem hasSwap_plane {ι E W V : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {M : Model E W V} {S : ι → E →ₗ[ℝ] E} (hM : Fits M S) :
    HasSwap fun g : M.Isom => size ι E (pos S (act g 0)) := fun l => by
  obtain ⟨j, h1, h2⟩ := exists_act_eq_of_dst_eq (M := M) (dst_comm (M := M) 0 (act l 0))
  refine ⟨j, fun k => ?_, fun k => ?_⟩
  · have h3 : M.dst 0 (act (j * k) 0) = M.dst 0 (act (k⁻¹ * l) 0) := by
      rw [act_mul, act_mul, ← dst_act k 0 (act k⁻¹ (act l 0)), act_act_inv,
        dst_comm (M := M) (act k 0), ← dst_act j (act l 0) (act k 0), h2]
    change size ι E (pos S (act (j * k) 0)) = size ι E (pos S (act (k⁻¹ * l) 0))
    rw [Kazhdan.size_pos hM, Kazhdan.size_pos hM, h3]
  · have h3 : M.dst 0 (act ((j * k)⁻¹ * l) 0) = M.dst 0 (act k 0) := by
      rw [act_mul, ← dst_act (j * k) 0 (act (j * k)⁻¹ (act l 0)), act_act_inv, act_mul, ← h1,
        dst_act, dst_comm]
    change size ι E (pos S (act ((j * k)⁻¹ * l) 0)) = size ι E (pos S (act k 0))
    rw [Kazhdan.size_pos hM, Kazhdan.size_pos hM, h3]

/-- **Lattices of the Cayley hyperbolic plane have fixed points on `L ^ r`.** Let `Γ` be a discrete
subgroup with compact quotient of the group of all isometries of the Cayley hyperbolic plane, that
preserves a measure `m` on `X`. Let `π` be a linear action of `Γ` by isometries of `L ^ r` of `X`
with values in a Hilbert space, with `‖π γ f x‖ = ‖f (γ⁻¹ x)‖` for almost every `x`. This is not
every action by isometries: those that also rescale the measure are not covered. If
`2 < r < (26 + 4 √33) / 3`, every affine action `f ↦ π γ f + a γ` has a fixed point. -/
theorem exists_fixed_point_cayley {Γ : Subgroup CayleyIsom} (hd : DiscreteTopology Γ)
    (hc : ∃ K : Set CayleyIsom, IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) {X : Type}
    [MeasurableSpace X] {m : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X m] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {r : ℝ} (hr : 2 < r) (hrn : r < (26 + 4 * √33) / 3)
    [Fact (1 ≤ ENNReal.ofReal r)]
    (π : Γ →* (Lp H (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal r) m))
    (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (a : Γ → Lp H (ENNReal.ofReal r) m)
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    ∃ f : Lp H (ENNReal.ofReal r) m, ∀ γ, π γ f + a γ = f := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, (sub_add_cancel r 2).symm⟩
  have hs0 : 0 < s := by linarith
  have hs : 9 * s ^ 2 < 120 * s + 128 := by
    have h1 : √33 ^ 2 = (33 : ℝ) := Real.sq_sqrt (by norm_num)
    have h2 : (5 : ℝ) < √33 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h3 : 0 < (20 + 4 * √33 - 3 * s) * (3 * s + 4 * √33 - 20) :=
      mul_pos (by linarith) (by linarith)
    have h4 : (20 + 4 * √33 - 3 * s) * (3 * s + 4 * √33 - 20) =
        16 * √33 ^ 2 - 400 + 120 * s - 9 * s ^ 2 := by ring
    rw [h4, h1] at h3
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure CayleyIsom, μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  haveI := cayleyModel.isMulRightInvariant_isom μ
  have hS := Kazhdan.isNine_gen (stdOrthonormalBasis ℝ Octonion)
  have hM := Kazhdan.fits_gen (stdOrthonormalBasis ℝ Octonion)
  have hι : Fintype.card (Option (Fin (Module.finrank ℝ Octonion))) = 9 := by
    have h := finrank_octonion
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  haveI : Nontrivial (Option (Fin (Module.finrank ℝ Octonion))) :=
    Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact exists_fixed_point_of_isOrbit (Kazhdan.isOrbit hS hM) (hasSwap_plane hM) (μ := μ)
    (stdOrthonormalBasis ℝ Tangent) hS hι (by rw [Fintype.card_fin, finrank_tangent])
    (fun hb g g' h => Kazhdan.lap_eq_of_onCone hS _ hb (Kazhdan.onCone_pos _)
      (Kazhdan.onCone_pos _) h)
    (fun hb => Kazhdan.isPlaneGapData hS hb fun u φ ψ => by
      simp only [LinearMap.zero_apply, inner_zero_left, neg_zero])
    hd hc (Kazhdan.hasKazhdanPropertyT_of_isLattice_cayleyIsom μ (isLattice_of_cocompact μ hd hc))
    hs0 hs π hπ a ha

end HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine
