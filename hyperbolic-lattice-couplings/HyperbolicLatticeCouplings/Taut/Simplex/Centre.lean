/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Simplex.Energy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The centre of mass of a family of points

`weight A i M γ y` is a smooth function `φ (γ⁻¹ y)` with compact support, and `centre A i M p ζ y` is
the point `x` where `∑ γ, weight γ y ^ p * profile x (ζ γ)` is smallest. Near each `y` only finitely
many `γ` count. The centre is the only critical point (`IsCentre`), it is equivariant
(`isCentre_act`), and it is a smooth function of `y` and of finitely many of the points `ζ γ`
(`exists_local_centre`).
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace HyperbolicLatticeCouplings.Lib.Taut.Simplex

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {P : Pairing V W}
  {G Γ : Type*} [Group G] [Group Γ]

/-- A smooth function on the ball: 1 where `cosh² d(y, 0) ≤ M - 1`, and 0 where it is at least `M`. -/
noncomputable def cutoff (P : Pairing V W) (M : ℝ) (y : V) : ℝ :=
  Real.smoothTransition (M - P.coshSq y 0)

/-- The translate of `cutoff` by `γ`. -/
noncomputable def weight (A : Motions P G) (i : Γ →* G) (M : ℝ) (γ : Γ) (y : V) : ℝ :=
  cutoff P M (A.act (i γ)⁻¹ y)

section Weight

variable (A : Motions P G) (i : Γ →* G) (M : ℝ)

theorem weight_nonneg (γ : Γ) (y : V) : 0 ≤ weight A i M γ y := Real.smoothTransition.nonneg _

theorem weight_le_one (γ : Γ) (y : V) : weight A i M γ y ≤ 1 := Real.smoothTransition.le_one _

theorem contDiffAt_cutoff {y : V} (hy : y ∈ ball (0 : V) 1) : ContDiffAt ℝ ∞ (cutoff P M) y :=
  ContDiffAt.comp (g := Real.smoothTransition) (f := fun y => M - P.coshSq y 0) y
    Real.smoothTransition.contDiffAt
    (contDiffAt_const.sub (P.contDiffAt_coshSq_left hy zero_mem_ball'))

theorem contDiffAt_weight (γ : Γ) {y : V} (hy : y ∈ ball (0 : V) 1) :
    ContDiffAt ℝ ∞ (weight A i M γ) y :=
  ContDiffAt.comp (g := cutoff P M) (f := A.act (i γ)⁻¹) y
    (contDiffAt_cutoff M (A.act_mem _ hy)) (A.contDiffAt_act _ hy)

theorem weight_mul_act (g γ : Γ) {y : V} (hy : y ∈ ball (0 : V) 1) :
    weight A i M (g * γ) (A.act (i g) y) = weight A i M γ y := by
  rw [weight, weight, ← A.mul_act _ _ y hy, map_mul, mul_inv_rev, inv_mul_cancel_right]

theorem weight_act (g γ : Γ) {y : V} (hy : y ∈ ball (0 : V) 1) :
    weight A i M γ (A.act (i g) y) = weight A i M (g⁻¹ * γ) y := by
  rw [← weight_mul_act A i M g (g⁻¹ * γ) hy, mul_inv_cancel_left]

end Weight

variable {A : Motions P G} {i : Γ →* G}

/-- For a cocompact group the translates of `cutoff` reach the value 1 everywhere. -/
theorem IsCocompactLattice.exists_weight_eq_one (hΓ : IsCocompactLattice A i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ ball (0 : V) 1, ∃ γ, weight A i M γ y = 1 := by
  obtain ⟨r, hr, h⟩ := hΓ.cocompact
  have hr0 : 0 ≤ r := by
    obtain ⟨γ, hγ⟩ := h 0 zero_mem_ball'
    exact (norm_nonneg _).trans hγ
  have hr2 : 0 < 1 - r ^ 2 := by
    have := pow_lt_one₀ hr0 hr two_ne_zero
    linarith
  refine ⟨(1 - r ^ 2)⁻¹ + 1, by positivity, fun y hy => ?_⟩
  obtain ⟨γ, hγ⟩ := h y hy
  refine ⟨γ⁻¹, Real.smoothTransition.one_of_one_le ?_⟩
  rw [map_inv, inv_inv, P.coshSq_zero_right]
  have h1 : (1 - ‖A.act (i γ) y‖ ^ 2)⁻¹ ≤ (1 - r ^ 2)⁻¹ := by
    refine inv_anti₀ hr2 ?_
    have := pow_le_pow_left₀ (norm_nonneg _) hγ 2
    linarith
  linarith

/-- Only finitely many of the weights are different from 0 on a compact part of the ball. -/
theorem IsCocompactLattice.exists_support (hΓ : IsCocompactLattice A i) (M : ℝ) {r : ℝ}
    (hr : r < 1) :
    ∃ I : Finset Γ, ∀ y : V, ‖y‖ ≤ r → ∀ γ, γ ∉ I → weight A i M γ y = 0 := by
  -- outside of the ball of radius `ρ` the function `cutoff` is 0
  set c : ℝ := (max M 1)⁻¹ with hc
  have hm : (0 : ℝ) < max M 1 := lt_max_of_lt_right one_pos
  have hc0 : 0 < c := inv_pos.2 hm
  set ρ := √(1 - c) with hρ
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    linarith
  have hcut : ∀ x ∈ ball (0 : V) 1, cutoff P M x ≠ 0 → ‖x‖ ≤ ρ := by
    intro x hx hne
    have hx1 := one_sub_sq_pos hx
    have h1 : 0 < M - P.coshSq x 0 := by
      by_contra h
      exact hne (Real.smoothTransition.zero_of_nonpos (not_lt.1 h))
    rw [P.coshSq_zero_right] at h1
    have h2 : (1 - ‖x‖ ^ 2)⁻¹ ≤ max M 1 := by
      have := le_max_left M 1
      linarith
    have h3 : c ≤ 1 - ‖x‖ ^ 2 := by
      rw [hc]
      exact (inv_le_comm₀ hx1 hm).1 h2
    exact Real.le_sqrt_of_sq_le (by linarith)
  set r' := max r ρ with hr'
  have hr'1 : r' < 1 := max_lt hr hρ1
  have hfin := (hΓ.proper r' hr'1).preimage (f := fun γ : Γ => γ⁻¹) inv_injective.injOn
  refine ⟨hfin.toFinset, fun y hy γ hγ => ?_⟩
  by_contra hne
  refine hγ (hfin.mem_toFinset.2 ⟨y, hy.trans (le_max_left _ _), ?_⟩)
  have hyb : y ∈ ball (0 : V) 1 := mem_ball_zero_iff.2 (hy.trans_lt hr)
  rw [map_inv]
  exact (hcut _ (A.act_mem _ hyb) hne).trans (le_max_right _ _)

/-! ### The centre -/

theorem force_congr {ι : Type*} {I J : Finset ι} {w : ι → ℝ} {z : ι → V}
    (hI : ∀ γ, γ ∉ I → w γ = 0) (hJ : ∀ γ, γ ∉ J → w γ = 0) (x : V) :
    force P I w z x = force P J w z x := by
  classical
  have h1 : force P I w z x = force P (I ∪ J) w z x :=
    Finset.sum_subset Finset.subset_union_left fun γ _ hγ => by rw [hI γ hγ, zero_smul]
  have h2 : force P J w z x = force P (I ∪ J) w z x :=
    Finset.sum_subset Finset.subset_union_right fun γ _ hγ => by rw [hJ γ hγ, zero_smul]
  rw [h1, h2]

variable (A i) in
/-- `x` is a critical point of the weighted sum. The sum runs over any finite set that contains all
`γ` whose weight is not 0. -/
def IsCentre (M : ℝ) (p : ℕ) (ζ : Γ → V) (y x : V) : Prop :=
  x ∈ ball (0 : V) 1 ∧ ∀ I : Finset Γ, (∀ γ, γ ∉ I → weight A i M γ y = 0) →
    force P I (fun γ => weight A i M γ y ^ p) ζ x = 0

variable (A i) in
open Classical in
/-- The centre of mass. -/
noncomputable def centre (M : ℝ) (p : ℕ) (ζ : Γ → V) (y : V) : V :=
  if h : ∃ x, IsCentre A i M p ζ y x then h.choose else 0

variable {M : ℝ} {p : ℕ}

theorem isCentre_of_force (hp : p ≠ 0) {ζ : Γ → V} {y x : V} (hx : x ∈ ball (0 : V) 1)
    {I : Finset Γ} (hI : ∀ γ, γ ∉ I → weight A i M γ y = 0)
    (h : force P I (fun γ => weight A i M γ y ^ p) ζ x = 0) : IsCentre A i M p ζ y x := by
  refine ⟨hx, fun J hJ => ?_⟩
  rw [← h]
  exact force_congr (fun γ hγ => by rw [hJ γ hγ, zero_pow hp])
    (fun γ hγ => by rw [hI γ hγ, zero_pow hp]) x

section Lattice

variable (hΓ : IsCocompactLattice A i)
  (hM : ∀ y ∈ ball (0 : V) 1, ∃ γ, weight A i M γ y = 1)

include hΓ

/-- The finite sums for one point `y`. -/
theorem exists_support_at {y : V} (hy : y ∈ ball (0 : V) 1) :
    ∃ I : Finset Γ, ∀ γ, γ ∉ I → weight A i M γ y = 0 := by
  obtain ⟨I, hI⟩ := hΓ.exists_support M (mem_ball_zero_iff.1 hy)
  exact ⟨I, hI y le_rfl⟩

include hM

theorem isCentre_unique {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1) {y : V}
    (hy : y ∈ ball (0 : V) 1) {x x' : V} (hx : IsCentre A i M p ζ y x)
    (hx' : IsCentre A i M p ζ y x') : x = x' := by
  obtain ⟨I, hI⟩ := exists_support_at (M := M) hΓ hy
  obtain ⟨γ, hγ⟩ := hM y hy
  have hγI : γ ∈ I := by
    by_contra h
    rw [hI γ h] at hγ
    exact zero_ne_one hγ
  exact eq_of_force_eq_zero A (fun γ _ => hζ γ) (fun γ _ => pow_nonneg (weight_nonneg A i M γ y) p)
    hγI (by rw [hγ, one_pow]; exact one_pos) hx.1 hx'.1 (hx.2 I hI) (hx'.2 I hI)

variable [FiniteDimensional ℝ V]

omit hΓ in
/-- The centre exists, and it is the point where the sum is smallest. -/
theorem exists_isCentre (hp : p ≠ 0) {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1) {y : V}
    (hy : y ∈ ball (0 : V) 1) {I : Finset Γ} (hI : ∀ γ, γ ∉ I → weight A i M γ y = 0) :
    ∃ x, IsCentre A i M p ζ y x ∧ ∀ x' ∈ ball (0 : V) 1,
      energy P I (fun γ => weight A i M γ y ^ p) ζ x ≤
        energy P I (fun γ => weight A i M γ y ^ p) ζ x' := by
  obtain ⟨γ, hγ⟩ := hM y hy
  have hγI : γ ∈ I := by
    by_contra h
    rw [hI γ h] at hγ
    exact zero_ne_one hγ
  obtain ⟨x, hx, hmin⟩ := exists_isMin (P := P) (w := fun γ => weight A i M γ y ^ p) (z := ζ)
    (I := I) (fun γ _ => hζ γ) (fun γ _ => pow_nonneg (weight_nonneg A i M γ y) p) hγI
    (by rw [hγ, one_pow]; exact one_pos)
  exact ⟨x, isCentre_of_force hp hx hI (force_eq_zero_of_isMin (fun γ _ => hζ γ) hx hmin), hmin⟩

theorem isCentre_centre (hp : p ≠ 0) {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1) {y : V}
    (hy : y ∈ ball (0 : V) 1) : IsCentre A i M p ζ y (centre A i M p ζ y) := by
  obtain ⟨I, hI⟩ := exists_support_at (M := M) hΓ hy
  obtain ⟨x, hx, -⟩ := exists_isCentre hM hp hζ hy hI
  have h : ∃ x, IsCentre A i M p ζ y x := ⟨x, hx⟩
  rw [centre, dite_eq_left h]
  exact h.choose_spec

theorem eq_centre (hp : p ≠ 0) {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1) {y : V}
    (hy : y ∈ ball (0 : V) 1) {x : V} (hx : IsCentre A i M p ζ y x) :
    centre A i M p ζ y = x :=
  isCentre_unique hΓ hM hζ hy (isCentre_centre hΓ hM hp hζ hy) hx

theorem energy_centre_le (hp : p ≠ 0) {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1) {y : V}
    (hy : y ∈ ball (0 : V) 1) {I : Finset Γ} (hI : ∀ γ, γ ∉ I → weight A i M γ y = 0) {x' : V}
    (hx' : x' ∈ ball (0 : V) 1) :
    energy P I (fun γ => weight A i M γ y ^ p) ζ (centre A i M p ζ y) ≤
      energy P I (fun γ => weight A i M γ y ^ p) ζ x' := by
  obtain ⟨x, hx, hmin⟩ := exists_isCentre hM hp hζ hy hI
  rw [eq_centre hΓ hM hp hζ hy hx]
  exact hmin x' hx'

/-- (2.2): the centre is equivariant. -/
theorem centre_act (hp : p ≠ 0) {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1) (g : Γ) (h : G)
    {y : V} (hy : y ∈ ball (0 : V) 1) :
    centre A i M p (fun γ => A.act h (ζ (g⁻¹ * γ))) (A.act (i g) y) =
      A.act h (centre A i M p ζ y) := by
  classical
  have hc := isCentre_centre hΓ hM hp hζ hy
  obtain ⟨I, hI⟩ := exists_support_at (M := M) hΓ hy
  refine eq_centre hΓ hM hp (fun γ => A.act_mem h (hζ _)) (A.act_mem _ hy) ?_
  refine isCentre_of_force hp (I := I.image (g * ·)) (A.act_mem h hc.1) (fun γ hγ => ?_) ?_
  · rw [weight_act A i M g γ hy]
    refine hI _ fun hmem => hγ (Finset.mem_image.2 ⟨g⁻¹ * γ, hmem, ?_⟩)
    exact mul_inv_cancel_left g γ
  · have h1 := force_act_eq_zero A (fun γ _ => hζ γ) h hc.1 (hc.2 I hI)
    rw [← h1, force, force, Finset.sum_image fun a _ b _ hab => mul_left_cancel hab]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [weight_mul_act A i M g γ hy, inv_mul_cancel_left]

/-- (2.3): near each point the centre is a smooth function of `y` and of finitely many points. -/
theorem exists_local_centre (hp : p ≠ 0) {ζ₀ : Γ → V} (hζ₀ : ∀ γ, ζ₀ γ ∈ ball (0 : V) 1) {y₀ : V}
    (hy₀ : y₀ ∈ ball (0 : V) 1) :
    ∃ (I : Finset Γ) (σ : (I → V) × V → V), ContDiffAt ℝ ∞ σ (fun γ => ζ₀ γ, y₀) ∧
      ∀ᶠ q in 𝓝 ((fun γ : I => ζ₀ γ), y₀), ∀ ζ : Γ → V, (∀ γ, ζ γ ∈ ball (0 : V) 1) →
        (fun γ : I => ζ γ) = q.1 → centre A i M p ζ q.2 = σ q := by
  obtain ⟨r, hr0, hr1⟩ := exists_between (mem_ball_zero_iff.1 hy₀)
  obtain ⟨I, hI⟩ := hΓ.exists_support M hr1
  have hc := isCentre_centre hΓ hM hp hζ₀ hy₀
  -- a sum over `I` as a sum over the type of its elements
  have hsum : ∀ (ζ : Γ → V) (y x : V),
      force P Finset.univ (fun γ : I => weight A i M γ y ^ p) (fun γ : I => ζ γ) x =
        force P I (fun γ => weight A i M γ y ^ p) ζ x := fun ζ y x =>
    Finset.sum_coe_sort I fun γ => weight A i M γ y ^ p • fderiv ℝ (fun x => P.profile x (ζ γ)) x
  obtain ⟨γ, hγ⟩ := hM y₀ hy₀
  have hγI : γ ∈ I := by
    by_contra h
    rw [hI y₀ hr0.le γ h] at hγ
    exact zero_ne_one hγ
  obtain ⟨σ, hσ, hσ0, hev⟩ := exists_local_solution A
    (φ := fun (γ : I) y => weight A i M γ y ^ p) (y₀ := y₀) (i₀ := ⟨γ, hγI⟩)
    (ζ₀ := fun γ : I => ζ₀ γ)
    (fun γ => (contDiffAt_weight A i M γ hy₀).pow p)
    (fun γ => pow_nonneg (weight_nonneg A i M γ y₀) p)
    (by simp only [hγ, one_pow, zero_lt_one]) (fun γ => hζ₀ γ) hc.1
    ((hsum ζ₀ y₀ _).trans (hc.2 I (hI y₀ hr0.le)))
  refine ⟨I, σ, hσ, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 ((fun γ : I => ζ₀ γ), y₀), σ q ∈ ball (0 : V) 1 := by
    refine hσ.continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
    rw [hσ0]
    exact hc.1
  have h2 : ∀ᶠ q in 𝓝 ((fun γ : I => ζ₀ γ), y₀), q.2 ∈ ball (0 : V) r :=
    continuousAt_snd.eventually_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr0))
  filter_upwards [hev, h1, h2] with q hq hq1 hq2 ζ hζ hζq
  have hq2' := mem_ball_zero_iff.1 hq2
  refine eq_centre hΓ hM hp hζ (mem_ball_zero_iff.2 (hq2'.trans hr1)) ?_
  refine isCentre_of_force hp hq1 (hI q.2 hq2'.le) ?_
  rw [← hsum ζ q.2, hζq]
  exact hq

theorem contDiffAt_centre (hp : p ≠ 0) {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1) {y : V}
    (hy : y ∈ ball (0 : V) 1) : ContDiffAt ℝ ∞ (centre A i M p ζ) y := by
  obtain ⟨I, σ, hσ, hev⟩ := exists_local_centre hΓ hM hp hζ hy
  have h1 : ContDiffAt ℝ ∞ (fun y' : V => ((fun γ : I => ζ γ), y')) y :=
    contDiffAt_const.prodMk contDiffAt_id
  have h2 : ContDiffAt ℝ ∞ (fun y' => σ ((fun γ : I => ζ γ), y')) y :=
    ContDiffAt.comp (g := σ) (f := fun y' : V => ((fun γ : I => ζ γ), y')) y hσ h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually hev] with y' hy'
  exact hy' ζ hζ rfl

theorem continuousOn_centre (hp : p ≠ 0) :
    ContinuousOn (fun q : (Γ → V) × V => centre A i M p q.1 q.2)
      ({ζ | ∀ γ, ζ γ ∈ ball (0 : V) 1} ×ˢ ball 0 1) := by
  rintro ⟨ζ, y⟩ ⟨hζ, hy⟩
  obtain ⟨I, σ, hσ, hev⟩ := exists_local_centre hΓ hM hp hζ hy
  have h1 : Continuous fun q : (Γ → V) × V => ((fun γ : I => q.1 γ), q.2) :=
    (continuous_pi fun γ : I => (continuous_apply (γ : Γ)).comp continuous_fst).prodMk
      continuous_snd
  have h2 : ContinuousAt (fun q : (Γ → V) × V => σ ((fun γ : I => q.1 γ), q.2)) (ζ, y) :=
    ContinuousAt.comp (g := σ) (f := fun q : (Γ → V) × V => ((fun γ : I => q.1 γ), q.2))
      hσ.continuousAt h1.continuousAt
  have h3 := h1.continuousAt.eventually hev
  refine h2.continuousWithinAt.congr_of_eventuallyEq ?_ (h3.self_of_nhds ζ hζ rfl)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h3, self_mem_nhdsWithin] with q hq hqs
  exact hq q.1 hqs.1 rfl

end Lattice

end HyperbolicLatticeCouplings.Lib.Taut.Simplex
