/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Cocompact
public import HyperbolicLatticeCouplings.Taut.Lr.Commute
public import HyperbolicLatticeCouplings.Taut.Lr.Convex
public import HyperbolicLatticeCouplings.Taut.Lr.Harmonic
public import HyperbolicLatticeCouplings.Taut.Lr.Moving
public import HyperbolicLatticeCouplings.Taut.Lr.Range

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Fixed points of lattices in `Sp(n,1)` on `L ^ r`, for all actions that preserve a measure

Let `Γ` be a discrete subgroup of `Sp(n,1)`, `2 ≤ n`, with compact quotient. Let it act on a space
`X` and preserve a measure, and let it act by affine isometries on `L ^ r` of `X` with values in a
Hilbert space, such that the linear part moves the norms of the values by the action on `X`. If
`2 < r < rStar n`, there is a fixed point (`exists_fixed_point_of_cocompact`). The group `Γ` may
have torsion. For torsion-free cocompact lattices this is `exists_fixed_point_Lr`. Here

  `rStar n = 2 + 2 ((4 n - 1) (n + 1) + (2 n + 1) √((n + 1) (5 n + 1))) / (n + 2)²`.

For `n = 2` this number is `(37 + 5 √33) / 8`, about `8.2`, for `n = 3` it is `10`, and for large
`n` it tends to `10 + 4 √5`, about `18.9`.

This is not every action by isometries: those that also rescale the measure are not covered here.
The step from those to actions like these is a theorem of A. Marrakchi and M. de la Salle
(arXiv:2001.02490). It is carried out in the folder `Taut/Isometries`, and the result for all
isometric actions of these lattices is in `Taut/Isometries/Lattices.lean`.

The cocycle has its values in the closed subspace `moving` of `L ^ r` without invariant vectors, and
there property (T) makes averages contract (`exists_contraction_rpow`). So there is an equivariant
function `u` on `Sp(n,1)` with values in the subspace that is equal to its averages over a function
of the distance, and it is harmonic (`exists_harmonic`). By the file `Harmonic` it is constant, and
its value is a fixed point. The use of the subspace is due to U. Bader, A. Furman, T. Gelander and
N. Monod (2007). For semisimple groups the harmonic function was found in this way by K. Boucher and
G. Grützner (arXiv:2601.06322). For the credit of the other steps, to N. Mok, P. Pansu and
K. Uhlenbeck, see the file `Harmonic`.
-/

@[expose] public section

open MeasureTheory Topology
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

open Kazhdan

/-- **An equivariant harmonic function.** If averages contract, there is a continuous function that
is equivariant for the affine action, is equal to its averages over the density, and has the average
0 over the Laplacian of the density. -/
theorem exists_harmonic {n : ℕ} [MeasurableSpace (hypGroup ℍ[ℝ] n)] [BorelSpace (hypGroup ℍ[ℝ] n)]
    {μ : Measure (hypGroup ℍ[ℝ] n)} [μ.IsHaarMeasure] {Γ : Subgroup (hypGroup ℍ[ℝ] n)} [Countable Γ]
    (hd : DiscreteTopology Γ) (D : Domain μ Γ) (hD : IsCompact (closure D.carrier)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {a : Γ → E}
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) {b : ℝ → ℝ} (hb : IsProfile b)
    (h0 : ∀ g, 0 ≤ fn (base (n := n) hb) g) (h1 : ∫ g, fn (base (n := n) hb) g ∂μ = 1) {r c : ℝ}
    (hr : 1 ≤ r) (hc1 : c < 1)
    (hcr : ∀ u : hypGroup ℍ[ℝ] n → E, Continuous u →
      (∀ (γ : Γ) (g : hypGroup ℍ[ℝ] n), u (γ • g) = π γ (u g)) →
        ∫ g in D.carrier, ‖conv μ (fn (base hb)) u g‖ ^ r ∂μ ≤
          c * ∫ g in D.carrier, ‖u g‖ ^ r ∂μ) :
    ∃ u : hypGroup ℍ[ℝ] n → E, Continuous u ∧
      (∀ (γ : Γ) (g : hypGroup ℍ[ℝ] n), u (γ • g) = π γ (u g) + a γ) ∧
        (∀ g, conv μ (fn (base hb)) u g = u g) ∧
          ∀ g, conv μ (fn (lap op (base hb))) u g = 0 := by
  have hp := continuous_fn (base (n := n) hb)
  have hpc := hasCompactSupport_fn (base (n := n) hb)
  have hq := continuous_fn (lap op (base (n := n) hb))
  have hqc := hasCompactSupport_fn (lap op (base (n := n) hb))
  obtain ⟨u, hu, hi, hP⟩ := exists_conv_eq (π := π) (b := a) hd D hD ha hp hpc h0 h1 hr hc1 hcr
  refine ⟨u, hu, hi, hP, ?_⟩
  have hSc : Continuous (conv μ (fn (lap op (base hb))) u) := continuous_conv hq hqc hu
  have hSi : ∀ (γ : Γ) (g : hypGroup ℍ[ℝ] n), conv μ (fn (lap op (base hb))) u (γ • g) =
      π γ (conv μ (fn (lap op (base hb))) u g) := fun γ g =>
    jet_affine (μ := μ) hu (fun k => (congrArg u (mul_assoc (γ : hypGroup ℍ[ℝ] n) g k)).trans
      (hi γ (g * k))) (integral_fn_lap μ hb)
  have hPS : ∀ g, conv μ (fn (base hb)) (conv μ (fn (lap op (base hb))) u) g =
      conv μ (fn (lap op (base hb))) u g := fun g => by
    have h2 := conv_comm (μ := μ) hp hpc (isRadial_base hb) hq hqc (isRadial_lap hb) hu g
    rw [show conv μ (fn (base hb)) u = u from funext hP] at h2
    exact h2.symm
  have h2 := hcr _ hSc hSi
  simp only [hPS] at h2
  refine eq_zero_of_setIntegral_le D hD hSc (fun γ g => by
    rw [hSi, LinearIsometryEquiv.norm_map]) (zero_lt_one.trans_le hr) ?_
  by_contra h3
  have h4 := mul_pos (sub_pos.2 hc1) (not_le.1 h3)
  linarith

/-- **Cocompact lattices in `Sp(n,1)` have fixed points on `L ^ r`.** Let `Γ` be a discrete
subgroup of `Sp(n,1)`, `2 ≤ n`, with compact quotient, that preserves a measure `m` on `X`. It may
have torsion. Let `π` be a linear action of `Γ` by isometries of `L ^ r` of `X` with values in a
Hilbert space, with `‖π γ f x‖ = ‖f (γ⁻¹ x)‖` for almost every `x`. This is not every action by
isometries: those that also rescale the measure are not covered. If `2 < r < rStar n`, every affine
action `f ↦ π γ f + a γ` has a fixed point. The number `rStar n` is `(37 + 5 √33) / 8` for `n = 2`
and `10` for `n = 3`. -/
theorem exists_fixed_point_of_cocompact {n : ℕ} (hn : 2 ≤ n) {Γ : Subgroup (hypGroup ℍ[ℝ] n)}
    (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set (hypGroup ℍ[ℝ] n), IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) {X : Type}
    [MeasurableSpace X] {m : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X m] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {r : ℝ} (hr : 2 < r) (hrn : r < rStar n) [Fact (1 ≤ ENNReal.ofReal r)]
    (π : Γ →* (Lp H (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal r) m))
    (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (a : Γ → Lp H (ENNReal.ofReal r) m)
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    ∃ f : Lp H (ENNReal.ofReal r) m, ∀ γ, π γ f + a γ = f := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, (sub_add_cancel r 2).symm⟩
  have hs0 : 0 < s := by linarith
  have hs := sq_lt_of_lt_rStar hn hs0 hrn
  have hr1 : 1 ≤ s + 2 := one_le_two.trans hr.le
  letI : MeasurableSpace (hypGroup ℍ[ℝ] n) := borel _
  haveI : BorelSpace (hypGroup ℍ[ℝ] n) := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (hypGroup ℍ[ℝ] n), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨Δ, hΔ⟩ := existsUniformLattice_quaternion n
  haveI := isMulRightInvariant_of_isUniformLattice μ hΔ
  haveI := hd
  haveI : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨D₀, hD₀, hD, hDu⟩ :=
    fundamentalDomainOfUniform Γ (hypGroup ℍ[ℝ] n) (isUniformAction_of_cocompact hd hco)
  obtain ⟨D, rfl⟩ : ∃ D : Domain μ Γ, D.carrier = D₀ :=
    ⟨⟨D₀, hD₀, ((measure_mono subset_closure).trans_lt hD.measure_lt_top).ne, hDu⟩, rfl⟩
  -- a density that contracts on the subspace
  have hT := hasKazhdanPropertyT_lattice hn μ (isLattice_of_cocompact μ hd hco)
  obtain ⟨Q, ε, hQ⟩ := hT
  obtain ⟨ε', hε', hmov⟩ := exists_moved_of_mem π hπ hs0.le hQ
  obtain ⟨K, hK, hcon⟩ := exists_contraction_rpow.{0, 0} (μ := μ) Q D hD
  obtain ⟨b, hb, h0, h1, hpos⟩ := exists_profile_pos μ hK
  have hp := continuous_fn (base (n := n) hb)
  have hpc := hasCompactSupport_fn (base (n := n) hb)
  obtain ⟨c, -, hc1, hc⟩ := hcon _ hp hpc h0 h1 hpos hε' hr1
  haveI : CompleteSpace (moving π hs0.le) := (isClosed_moving π hs0.le).completeSpace_coe
  have hM : IsConvexNorm (moving π hs0.le) (s + 2) := fun x y => isConvexNorm_Lp hr.le x.1 y.1
  have ham := cocycle_mem_moving ⟨Q, ε, hQ⟩ π hπ hs0.le ha
  -- the harmonic function
  obtain ⟨v, hv, hvi, hvP, hvS⟩ := exists_harmonic (μ := μ) hd D hD
    (π := onMoving π hπ hs0.le) (a := fun γ => ⟨a γ, ham γ⟩) (fun γ δ => Subtype.ext (ha γ δ)) hb
    h0 h1 hr1 hc1 fun u hu hi => hc _ (onMoving π hπ hs0.le) hM hmov u hu hi
  obtain ⟨u, hu⟩ : ∃ u : hypGroup ℍ[ℝ] n → Lp H (ENNReal.ofReal (s + 2)) m, ∀ g, u g = v g :=
    ⟨_, fun _ => rfl⟩
  have hu' : u = fun g => (v g : Lp H (ENNReal.ofReal (s + 2)) m) := funext hu
  have huc : Continuous u := by
    rw [hu']
    exact continuous_subtype_val.comp hv
  have hui : ∀ (γ : Γ) (g : hypGroup ℍ[ℝ] n), u (γ • g) = π γ (u g) + a γ := fun γ g =>
    (hu _).trans ((congrArg Subtype.val (hvi γ g)).trans
      (congrArg (fun x => π γ x + a γ) (hu g).symm))
  have hconv : ∀ (φ : Test n) (g : hypGroup ℍ[ℝ] n), conv μ (fn φ) u g = conv μ (fn φ) v g :=
    fun φ g => by
      rw [hu']
      exact (moving π hs0.le).subtypeL.integral_comp_comm
        (integrable_conv (μ := μ) (continuous_fn φ) (hasCompactSupport_fn φ) hv g)
  have hP : ∀ g, conv μ (fn (base hb)) u g = u g := fun g => by rw [hconv, hvP, hu]
  have hS : ∀ g, jet μ huc g (lap op (base hb)) = 0 := fun g => by
    rw [jet_apply, hconv, hvS, Submodule.coe_zero]
  -- it is constant
  have hconst := eq_of_jet_eq_zero hb (one_le_two.trans hn) huc hP fun g j r =>
    first_eq_zero hb huc hui D hD hn hs0 hs hπ hS g (j, r)
  refine ⟨u 1, fun γ => ?_⟩
  rw [← hui γ 1]
  exact hconst _

/-- **Lattices in `Sp(n,1)` have fixed points on `L ^ r`.** Let `Γ` be a torsion-free cocompact
lattice in `Sp(n,1)`, `2 ≤ n`, that preserves a measure `m` on `X`. Let `π` be a linear action of
`Γ` by isometries of `L ^ r` of `X` with values in a Hilbert space, with `‖π γ f x‖ = ‖f (γ⁻¹ x)‖`
for almost every `x`. This is not every action by isometries: those that also rescale the measure
are not covered. If `2 < r < rStar n`, every affine action `f ↦ π γ f + a γ` has a fixed
point. The number `rStar n` is `(37 + 5 √33) / 8` for `n = 2` and `10` for `n = 3`. -/
theorem exists_fixed_point_Lr {n : ℕ} (hn : 2 ≤ n) {Γ : Subgroup (hypGroup ℍ[ℝ] n)}
    (hΓ : IsUniformLattice Γ) {X : Type} [MeasurableSpace X] {m : Measure X} [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℝ} (hr : 2 < r)
    (hrn : r < rStar n) [Fact (1 ≤ ENNReal.ofReal r)]
    (π : Γ →* (Lp H (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal r) m))
    (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (a : Γ → Lp H (ENNReal.ofReal r) m)
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    ∃ f : Lp H (ENNReal.ofReal r) m, ∀ γ, π γ f + a γ = f := by
  obtain ⟨K, hK, hcov⟩ := (isUniformAction_group hΓ).cocompact
  exact exists_fixed_point_of_cocompact hn hΓ.discrete ⟨K, hK, fun g => by
    obtain ⟨γ, h⟩ := hcov g
    exact ⟨γ, γ.2, h⟩⟩ hr hrn π hπ a ha

end HyperbolicLatticeCouplings.Lib.Taut.Lr
