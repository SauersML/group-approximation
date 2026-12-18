import GroupApproximation.Taut.Kazhdan.CouplingMean
import GroupApproximation.Taut.Frame.Coupling
import GroupApproximation.Taut.Couplings.Rigidity
import GroupApproximation.Taut.Couplings.Discrete
import GroupApproximation.Manuscript.SimpleKazhdanSofic.Full.A2ThomT.Ext

set_option autoImplicit false

/-!
# Property (T) is invariant under measure equivalence

If two countable groups have a coupling and one of them has Kazhdan's property (T), then so has the
other one (`hasKazhdanPropertyT_of_isCoupling`, `MeasureEquivalent.hasKazhdanPropertyT`). This is a
theorem of A. Furman, *Gromov's measure equivalence and rigidity of higher rank lattices*, Ann. of
Math. 150 (1999), Corollary 1.4. Nothing is assumed about the coupling, in particular not that it is
ergodic. Two lattices in the same unimodular group, locally compact and with a countable base, have
a coupling. So one of them has property (T) if and only if the other one has
(`hasKazhdanPropertyT_iff_of_isLattice`).

## The proof

Let `L` have property (T), and let `π` be a representation of `Q` with a unit vector `v` that is
moved little by a large finite set. The induced representation of `L` on `L²(D, E)` moves the
constant function `v` little. By property (T) there is a vector close to it that `L` fixes. It is a
map `g` on the coupling that is equivariant under `Q`, invariant under `L` and close to `v` on `D`,
and so also on the domain `Y` of `L`. The integral of `g` over `Y` is fixed by `Q`, and it is not
zero.

This is not Furman's proof. Furman takes an ergodic coupling and a weakly mixing representation,
which exists by a theorem of B. Bekka and A. Valette, and mentions a similar earlier statement of
R. Zimmer.
-/

open MeasureTheory Set
open GroupApproximation.Taut.Couplings GroupApproximation.KazhdanFixedSpace
open scoped ENNReal

namespace GroupApproximation.Taut.Kazhdan

universe u u' v w

namespace Coupling

/-- A positive number whose square is as small as one likes. -/
theorem exists_mul_sq_le {c V : ℝ} (hc : 0 ≤ c) (hV : 0 < V) : ∃ e : ℝ, 0 < e ∧ c * e ^ 2 ≤ V := by
  have hc1 : 0 < c + 1 := by linarith
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ V / (c + 1) :=
    ⟨min 1 (V / (c + 1)), lt_min one_pos (div_pos hV hc1), min_le_left _ _, min_le_right _ _⟩
  refine ⟨e, he0, ?_⟩
  have h1 : e * (c + 1) ≤ V := (le_div_iff₀ hc1).1 he2
  have h2 : 0 ≤ c * e * (1 - e) := mul_nonneg (mul_nonneg hc he0.le) (by linarith)
  nlinarith

variable {L : Type u} {Q : Type u'} {Z : Type w} [Group L] [Group Q] [Countable L] [Countable Q]
  [MulAction (L × Q) Z] [MeasurableSpace Z] {m : Measure Z} {Y D : Set Z}

/-- The step from an almost invariant vector to an invariant one, for one representation. -/
theorem exists_fixed_vector (h : StrictCoupling L Q m Y D) {S : Finset L} {κ : ℝ}
    (hS : IsKazhdanPair.{u, max w v} L S κ) {F : Finset Q} {e ε : ℝ} (he : 0 ≤ e)
    (hF : m.real (Y ∩ farSet h F) ≤ m.real Y / 72) (heF : 2 * F.card * e ^ 2 ≤ m.real Y / 8)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (π : Q →* (E ≃ₗᵢ[ℝ] E)) {v : E} (hv : ‖v‖ = 1)
    (hπ : ∀ q ∈ F, ‖π q v - v‖ ≤ ε)
    (hdisp : ∀ l ∈ S, ‖lpRep h π l (constLp h v) - constLp h v‖ ≤ κ * e) :
    ∃ y : E, y ≠ 0 ∧ ∀ q : Q, π q y = y := by
  have hκ : 0 < κ := hS.1
  have hV : 0 < m.real Y := ENNReal.toReal_pos h.measY_ne_zero h.finY
  haveI : IsFiniteMeasure (m.restrict Y) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact h.finY.lt_top⟩
  -- A vector `φ` that `L` fixes, close to the constant function.
  have h1 := (Full.A2ThomT.IsKazhdanPair.isRelativeKazhdanPair hS ⊤).mul_norm_movingProjection_le
    (lpRep h π) (constLp h v) (mul_nonneg hκ.le he) hdisp
  have h2 : ‖subgroupMovingProjection (lpRep h π) ⊤ (constLp h v)‖ ≤ e :=
    le_of_mul_le_mul_left h1 hκ
  rw [subgroupMovingProjection_eq_sub_fixedProjection, norm_sub_rev] at h2
  obtain ⟨φ, hφ⟩ : ∃ φ : Lp E 2 (onDom m D),
      φ = (fixedProjection (lpRep h π) ⊤ (constLp h v) : Lp E 2 (onDom m D)) := ⟨_, rfl⟩
  rw [← hφ] at h2
  have h3 : ∀ l, lpRep h π l φ = φ := fun l => by
    rw [hφ]
    exact fixedProjection_mem (lpRep h π) ⊤ (constLp h v) ⟨l, Subgroup.mem_top l⟩
  -- The map on the coupling, and its distance to `v` on both domains.
  obtain ⟨g, hgm, hgq, hgl, hgb, hgv⟩ := exists_invariant_map h π h3 hv
  have h4 : ∫ z in D, ‖g z - v‖ ^ 2 ∂m ≤ e ^ 2 := by
    have e1 : ∫ z in D, ‖g z - v‖ ^ 2 ∂m = ∫ d : D, ‖g d - v‖ ^ 2 ∂onDom m D :=
      (integral_subtype_comap h.measX fun z => ‖g z - v‖ ^ 2).symm
    have hL : MemLp (⇑φ - fun _ : D => v) 2 (onDom m D) :=
      (Lp.memLp φ).sub (memLp_const_onDom h v)
    have hI : Integrable (fun d : D => ‖φ d - v‖ ^ 2) (onDom m D) :=
      (memLp_two_iff_integrable_sq_norm hL.1).1 hL
    have e2 : ∫ d : D, ‖g d - v‖ ^ 2 ∂onDom m D ≤ ∫ d : D, ‖φ d - v‖ ^ 2 ∂onDom m D := by
      refine integral_mono_of_nonneg (ae_of_all _ fun d => sq_nonneg _) hI ?_
      filter_upwards [hgv] with d hd
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [e1]
    refine e2.trans ?_
    rw [← norm_sub_constLp_sq h φ v]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h5 := setIntegral_sq_le h π hgm hgq hgb hv F hπ
  have h6 : ∫ z in Y, ‖g z - v‖ ^ 2 ∂m ≤ 3 / 8 * m.real Y := by
    have k1 : 2 * (F.card : ℝ) * ∫ z in D, ‖g z - v‖ ^ 2 ∂m ≤ 2 * F.card * e ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg zero_le_two (Nat.cast_nonneg _))
    have k2 : ε ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hε0 hε 2
    have k3 : 2 * ε ^ 2 * m.real Y ≤ 2 * (1 / 4) ^ 2 * m.real Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 zero_le_two) hV.le
    linarith
  -- The integral over `Y` is fixed by `Q`, and it is not zero.
  refine ⟨(∫ z in Y, g z ∂m), fun hw => ?_, fun q => apply_setIntegral_eq h π hgq hgl q⟩
  have j1 : Integrable g (m.restrict Y) :=
    Integrable.of_bound hgm.aestronglyMeasurable 2 (ae_of_all _ hgb)
  have j2 : ∫ z in Y, (g z - v) ∂m = -(m.real Y • v) := by
    rw [integral_sub j1 (integrable_const v), hw, setIntegral_const, zero_sub]
  have j3 : m.real Y ≤ ∫ z in Y, ‖g z - v‖ ∂m := by
    have k1 := norm_integral_le_integral_norm (μ := m.restrict Y) fun z => g z - v
    rwa [j2, norm_neg, norm_smul, hv, mul_one, Real.norm_of_nonneg hV.le] at k1
  have j4 : Integrable (fun z => ‖g z - v‖ ^ 2) (m.restrict Y) := by
    refine Integrable.of_bound
      ((hgm.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable (3 ^ 2)
      (ae_of_all _ fun z => ?_)
    have k1 : ‖g z - v‖ ≤ 3 := by
      have k2 := norm_sub_le (g z) v
      rw [hv] at k2
      linarith [hgb z]
    change ‖‖g z - v‖ ^ 2‖ ≤ 3 ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) k1 2
  have j5 : ∫ z in Y, ‖g z - v‖ ∂m ≤ ∫ z in Y, (1 / 4 + ‖g z - v‖ ^ 2) ∂m := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _)
      ((integrable_const (1 / 4 : ℝ)).add j4) (ae_of_all _ fun z => ?_)
    change ‖g z - v‖ ≤ 1 / 4 + ‖g z - v‖ ^ 2
    nlinarith [sq_nonneg (‖g z - v‖ - 1 / 2)]
  rw [integral_add (integrable_const (1 / 4 : ℝ)) j4, setIntegral_const, smul_eq_mul] at j5
  linarith

/-- **Property (T) passes from `L` to `Q`** through a coupling with exact domains. -/
theorem hasKazhdanPropertyT_of_strictCoupling (h : StrictCoupling L Q m Y D)
    (hL : HasKazhdanPropertyT.{u, max w v} L) : HasKazhdanPropertyT.{u', v} Q := by
  classical
  obtain ⟨S, κ, hS⟩ := hL
  have hκ : 0 < κ := hS.1
  have hV : 0 < m.real Y := ENNReal.toReal_pos h.measY_ne_zero h.finY
  obtain ⟨F₀, hF₀⟩ := exists_tail h (η := m.real Y / 72) (by linarith)
  obtain ⟨e, he0, he⟩ := exists_mul_sq_le (c := 2 * F₀.card) (V := m.real Y / 8)
    (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (by linarith)
  have hκe : 0 < (κ * e) ^ 2 := pow_pos (mul_pos hκ he0) 2
  choose F hF using fun l : L => exists_tail_onDom h l (η := (κ * e) ^ 2 / 8) (by linarith)
  obtain ⟨e', he0', he'⟩ := exists_mul_sq_le (c := (onDom m D).real univ) (V := (κ * e) ^ 2 / 2)
    measureReal_nonneg (by linarith)
  obtain ⟨ε, hε0, hε4, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ e' :=
    ⟨min (1 / 4) e', lt_min (by norm_num) he0', min_le_left _ _, min_le_right _ _⟩
  refine ⟨F₀ ∪ S.biUnion F, ε, hε0, ?_⟩
  intro E _ _ _ π v hv hnear
  refine exists_fixed_vector h hS he0.le hF₀ he hε0.le hε4 π hv
    (fun q hq => (hnear q (Finset.mem_union_left _ hq)).le) fun l hl => ?_
  have h1 := norm_lpRep_constLp_sub_sq_le h π hv (F l) (ε := ε) (fun q hq =>
    (hnear q (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hl, hq⟩))).le) l
  have h2 : ε ^ 2 * (onDom m D).real univ ≤ e' ^ 2 * (onDom m D).real univ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε0.le hεe 2) measureReal_nonneg
  have h3 := hF l
  refine (sq_le_sq₀ (norm_nonneg _) (mul_pos hκ he0).le).1 ?_
  linarith

end Coupling

/-- **Property (T) passes through every coupling** of countable groups. -/
theorem hasKazhdanPropertyT_of_isCoupling {A : Type u} {B : Type u'} {Ω : Type w} [Group A]
    [Group B] [Countable A] [Countable B] [MeasurableSpace Ω] [MulAction (A × B) Ω]
    {m : Measure Ω} (h : IsCoupling A B m) (hA : HasKazhdanPropertyT.{u, max w v} A) :
    HasKazhdanPropertyT.{u', v} B := by
  obtain ⟨S, -, -, Y, X, hS⟩ := exists_strict h
  exact Coupling.hasKazhdanPropertyT_of_strictCoupling hS hA

/-- **Property (T) is invariant under measure equivalence** (A. Furman, 1999). -/
theorem _root_.GroupApproximation.Taut.MeasureEquivalent.hasKazhdanPropertyT {A B : Type u}
    [Group A] [Group B] [Countable A] [Countable B] (h : MeasureEquivalent A B)
    (hA : HasKazhdanPropertyT.{u, max u v} A) : HasKazhdanPropertyT.{u, v} B := by
  obtain ⟨Ω, _, _, _, m, hm⟩ := h
  exact hasKazhdanPropertyT_of_isCoupling hm hA

/-- The same in the other direction. -/
theorem _root_.GroupApproximation.Taut.MeasureEquivalent.hasKazhdanPropertyT_left {A B : Type u}
    [Group A] [Group B] [Countable A] [Countable B] (h : MeasureEquivalent A B)
    (hB : HasKazhdanPropertyT.{u, max u v} B) : HasKazhdanPropertyT.{u, v} A := by
  obtain ⟨Ω, _, _, _, m, hm⟩ := h
  exact hasKazhdanPropertyT_of_isCoupling hm.swap hB

section Lattices

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- If a group `A` with property (T) embeds as a lattice, then every lattice in the same unimodular
group has property (T). The two lattices need not be commensurable, and they may have torsion or a
quotient that is not compact. -/
theorem hasKazhdanPropertyT_of_isLattice_range {A : Type u'} [Group A] [Countable A] {ι : A →* G}
    (hι : Function.Injective ι) (hA : IsLattice μ ι.range)
    (hT : HasKazhdanPropertyT.{u', max u v} A) {Δ : Subgroup G} (hΔ : IsLattice μ Δ) :
    HasKazhdanPropertyT.{u, v} Δ := by
  haveI : Countable Δ := countable_of_discrete hΔ.discrete
  obtain ⟨_, Y, X, h⟩ := exists_strictCoupling_of_lattices (j := Δ.subtype) hι
    Δ.subtype_injective hA (by rwa [Subgroup.range_subtype])
  exact Coupling.hasKazhdanPropertyT_of_strictCoupling h hT

/-- Of two lattices in the same unimodular group, one has property (T) if and only if the other one
has. -/
theorem hasKazhdanPropertyT_iff_of_isLattice {Γ Δ : Subgroup G} (hΓ : IsLattice μ Γ)
    (hΔ : IsLattice μ Δ) : HasKazhdanPropertyT.{u, u} Γ ↔ HasKazhdanPropertyT.{u, u} Δ := by
  haveI : Countable Γ := countable_of_discrete hΓ.discrete
  haveI : Countable Δ := countable_of_discrete hΔ.discrete
  constructor
  · intro hT
    exact hasKazhdanPropertyT_of_isLattice_range (ι := Γ.subtype) Γ.subtype_injective
      (by rwa [Subgroup.range_subtype]) hT hΔ
  · intro hT
    exact hasKazhdanPropertyT_of_isLattice_range (ι := Δ.subtype) Δ.subtype_injective
      (by rwa [Subgroup.range_subtype]) hT hΓ

end Lattices

end GroupApproximation.Taut.Kazhdan
