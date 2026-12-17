/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BergelsonQuestion118.Averages.Basic
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Random walks average

Let `κ` be a probability measure on a countable group `Γ` whose support generates `Γ` as a group.
`step κ m` is the law of the position after `m` steps of the random walk with steps of law `κ` that
starts at `1`, and `walk κ N` is the mean of the laws at the times `0, 1, ..., N`.

`averaging_walk`: the measures `walk κ N` have the two properties `Averaging`. There is no condition
on `Γ`, except that it is countable.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace GroupApproximation.MultipleAverages

universe u

section Walk

variable {Γ : Type u} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- The law of the random walk with steps of law `κ` after `m` steps from `1`: the law of
`g₁ g₂ ⋯ g_m`, where `g₁, g₂, ...` are independent with law `κ`. Each new step is on the right. -/
noncomputable def step (κ : Measure Γ) : ℕ → Measure Γ
  | 0 => Measure.dirac 1
  | m + 1 => (step κ m).mconv κ

/-- The mean of the laws of the random walk at the times `0, ..., N`. -/
noncomputable def walk (κ : Measure Γ) (N : ℕ) : Measure Γ :=
  ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ m ∈ Finset.range (N + 1), step κ m

/-- Every countable group has a probability measure whose support generates it: take one that
charges every element. So the statements about random walks below are never empty. -/
theorem exists_generating_measure :
    ∃ κ : Measure Γ, IsProbabilityMeasure κ ∧ Subgroup.closure {g | κ {g} ≠ 0} = ⊤ := by
  obtain ⟨c, hc, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) Γ
  have h0 : ∑' g, c g ≠ 0 := fun h => (hc 1).ne' (tsum_eq_zero_iff.1 h 1)
  have h1 : ∑' g, c g ≠ ∞ := (hsum.trans ENNReal.one_lt_top).ne
  obtain ⟨p, hp⟩ : ∃ p : PMF Γ, ∀ g, p g ≠ 0 :=
    ⟨PMF.normalize c h0 h1, fun g => (PMF.mem_support_normalize_iff h0 h1 g).2 (hc g).ne'⟩
  refine ⟨p.toMeasure, inferInstance, ?_⟩
  have h : {g | p.toMeasure {g} ≠ 0} = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    change p.toMeasure {g} ≠ 0
    rw [p.toMeasure_apply_singleton g (measurableSet_singleton g)]
    exact hp g
  rw [h, Subgroup.closure_univ]

variable (κ : Measure Γ) [IsProbabilityMeasure κ]

instance isProbabilityMeasure_step (m : ℕ) : IsProbabilityMeasure (step κ m) := by
  haveI : MeasurableMul₂ Γ := ⟨Measurable.of_discrete⟩
  induction m with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ m ih =>
    haveI := ih
    exact Measure.probabilitymeasure_of_probabilitymeasures_mconv _ _

lemma integral_step_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (w : Γ → E) : ∫ g, w g ∂step κ 0 = w 1 :=
  integral_dirac w 1

lemma integral_step_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Γ → E} {C : ℝ}
    (hw : ∀ g, ‖w g‖ ≤ C) (m : ℕ) :
    ∫ g, w g ∂step κ (m + 1) = ∫ a, ∫ b, w (a * b) ∂κ ∂step κ m := by
  change ∫ g, w g ∂(Measure.map (fun x : Γ × Γ => x.1 * x.2) ((step κ m).prod κ)) = _
  rw [integral_map Measurable.of_discrete.aemeasurable AEStronglyMeasurable.of_discrete]
  exact integral_prod (fun x : Γ × Γ => w (x.1 * x.2))
    (integrable_of_bdd _ (C := C) fun x => hw _)

/-- The positions after `l + m` steps. -/
lemma integral_step_add {φ : Γ → ℝ} (hφ : ∀ g, ‖φ g‖ ≤ 1) (l m : ℕ) :
    ∫ g, φ g ∂step κ (l + m) = ∫ a, ∫ b, φ (a * b) ∂step κ m ∂step κ l := by
  induction m generalizing φ with
  | zero =>
    simp only [add_zero, integral_step_zero, mul_one]
  | succ m ih =>
    have h1 : ∀ x, ‖∫ c, φ (x * c) ∂κ‖ ≤ 1 := fun x => norm_integral_le_of_bdd κ fun c => hφ _
    rw [← add_assoc, integral_step_succ κ hφ, ih h1]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    change _ = ∫ b, φ (a * b) ∂step κ (m + 1)
    rw [integral_step_succ κ (fun b => hφ (a * b))]
    simp only [mul_assoc]

lemma integral_walk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Γ → E} {C : ℝ}
    (hw : ∀ g, ‖w g‖ ≤ C) (N : ℕ) :
    ∫ g, w g ∂walk κ N
      = ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ m ∈ Finset.range (N + 1), ∫ g, w g ∂step κ m := by
  unfold walk
  rw [integral_smul_measure, integral_finsetSum_measure fun i _ => integrable_of_bdd _ hw,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

instance isProbabilityMeasure_walk (N : ℕ) : IsProbabilityMeasure (walk κ N) := by
  have h : walk κ N Set.univ = 1 := by
    unfold walk
    have h1 : (∑ m ∈ Finset.range (N + 1), step κ m) Set.univ = ((N + 1 : ℕ) : ℝ≥0∞) := by
      simp
    rw [smul_apply, h1, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
  exact ⟨h⟩

/-! ### Finite sums instead of integrals -/

/-- A finite set carries almost all of a probability measure on `Γ`. -/
lemma exists_finset_compl (m : Measure Γ) [IsProbabilityMeasure m] {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Γ, m.real (S : Set Γ)ᶜ ≤ ε := by
  obtain ⟨f, hf⟩ := exists_injective_nat Γ
  have hmono : Monotone fun n : ℕ => {a | f a < n} := fun n k hnk a (ha : f a < n) =>
    lt_of_lt_of_le ha hnk
  have hun : (⋃ n : ℕ, {a | f a < n}) = Set.univ :=
    Set.eq_univ_of_forall fun a => Set.mem_iUnion.2 ⟨f a + 1, Nat.lt_succ_self _⟩
  have ht : Tendsto (fun n : ℕ => m.real {a | f a < n}) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := m) hmono
    rw [hun, measure_univ] at h
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  obtain ⟨n, hn⟩ := (ht.eventually_const_lt (show 1 - ε < 1 by linarith)).exists
  have hfin : {a | f a < n}.Finite := (Set.finite_lt_nat n).preimage hf.injOn
  refine ⟨hfin.toFinset, ?_⟩
  rw [probReal_compl_eq_one_sub hfin.toFinset.measurableSet, hfin.coe_toFinset]
  linarith

/-- The integral of a bounded function is a finite sum, up to the mass outside the finite set. -/
lemma norm_integral_sub_sum_le (m : Measure Γ) [IsProbabilityMeasure m] (S : Finset Γ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {w : Γ → E} {C : ℝ}
    (hw : ∀ g, ‖w g‖ ≤ C) :
    ‖(∫ g, w g ∂m) - ∑ b ∈ S, m.real {b} • w b‖ ≤ C * m.real (S : Set Γ)ᶜ := by
  have hi : Integrable w m := integrable_of_bdd m hw
  rw [← integral_add_compl S.measurableSet hi, setIntegral_finset _ hi.integrableOn,
    add_sub_cancel_left]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun g _ => hw g

/-! ### Absorption -/

lemma abs_sum_shift_le {a : ℕ → ℝ} (ha : ∀ l, |a l| ≤ 1) (K m : ℕ) :
    |∑ l ∈ Finset.range K, a (l + m) - ∑ l ∈ Finset.range K, a l| ≤ 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 := Finset.sum_range_succ (fun l => a (l + m)) K
    have e2 := Finset.sum_range_succ' (fun l => a (l + m)) K
    have e3 : ∑ l ∈ Finset.range K, a (l + (m + 1)) = ∑ l ∈ Finset.range K, a (l + 1 + m) :=
      Finset.sum_congr rfl fun l _ => by
        congr 1
        omega
    have h1 := abs_le.1 (ha (K + m))
    have h2 := abs_le.1 (ha (0 + m))
    have h3 := abs_le.1 ih
    rw [e3]
    push_cast
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- One more random walk of at most `M` steps hardly changes the mean over many times. -/
lemma abs_walk_absorb_le {φ : Γ → ℝ} (hφ : ∀ g, |φ g| ≤ 1) (M N : ℕ) :
    |(∫ g, φ g ∂walk κ N) - ∫ g, ∫ b, φ (g * b) ∂walk κ M ∂walk κ N|
      ≤ 2 * M / ((N + 1 : ℕ) : ℝ) := by
  have hφ' : ∀ g, ‖φ g‖ ≤ 1 := hφ
  have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ l, a l = ∫ g, φ g ∂step κ l := ⟨_, fun _ => rfl⟩
  have ha1 : ∀ l, |a l| ≤ 1 := fun l => by
    rw [ha]
    exact norm_integral_le_of_bdd (step κ l) hφ'
  have e0 : ∫ g, φ g ∂walk κ N = ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (N + 1), a l := by
    rw [integral_walk κ hφ', smul_eq_mul]
    simp only [ha]
  have hb : ∀ m, ∀ g, ‖∫ b, φ (g * b) ∂step κ m‖ ≤ 1 := fun m g =>
    norm_integral_le_of_bdd (step κ m) fun b => hφ' _
  have e1 : ∀ m, ∫ g, ∫ b, φ (g * b) ∂step κ m ∂walk κ N
      = ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (N + 1), a (l + m) := fun m => by
    rw [integral_walk κ (hb m), smul_eq_mul]
    simp only [ha, integral_step_add κ hφ']
  have e2 : ∫ g, ∫ b, φ (g * b) ∂walk κ M ∂walk κ N
      = ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (M + 1),
        (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (N + 1), a (l + m)) := by
    have e3 : ∀ g, ∫ b, φ (g * b) ∂walk κ M
        = ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (M + 1), ∫ b, φ (g * b) ∂step κ m := fun g => by
      rw [integral_walk κ (fun b => hφ' (g * b)), smul_eq_mul]
    simp only [e3]
    rw [integral_const_mul, integral_finsetSum _ fun m _ => integrable_of_bdd _ (hb m)]
    simp only [e1]
  have e4 : (∫ g, φ g ∂walk κ N) - ∫ g, ∫ b, φ (g * b) ∂walk κ M ∂walk κ N
      = ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (M + 1), (((N + 1 : ℕ) : ℝ)⁻¹ *
        (∑ l ∈ Finset.range (N + 1), a l - ∑ l ∈ Finset.range (N + 1), a (l + m))) := by
    rw [e0, e2]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    rw [inv_mul_cancel_left₀ hM.ne']
  rw [e4, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((M + 1 : ℕ) : ℝ)⁻¹),
    inv_mul_le_iff₀ hM]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h5 : ∀ m ∈ Finset.range (M + 1), |((N + 1 : ℕ) : ℝ)⁻¹ *
      (∑ l ∈ Finset.range (N + 1), a l - ∑ l ∈ Finset.range (N + 1), a (l + m))|
      ≤ 2 * M / ((N + 1 : ℕ) : ℝ) := fun m hm => by
    have hm' : (m : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹), abs_sub_comm,
      inv_mul_le_iff₀ hN, mul_div_cancel₀ _ hN.ne']
    exact (abs_sum_shift_le ha1 (N + 1) m).trans (by linarith)
  refine (Finset.sum_le_sum h5).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The mean ergodic theorem along the walk -/

/-- If the support of `κ` generates `Γ` as a group, the averages of a unitary representation
along the walk tend to 0 on vectors that are orthogonal to the invariant ones. -/
lemma tendsto_walk_zero (hκ : Subgroup.closure {g | κ {g} ≠ 0} = ⊤) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (π : Γ →* (H →L[ℝ] H))
    (hπ : ∀ g v, ‖π g v‖ = ‖v‖) {ζ : H} (hζ : ∀ η, (∀ g, π g η = η) → ⟪ζ, η⟫_ℝ = 0) :
    Tendsto (fun N => ∫ g, π g ζ ∂walk κ N) atTop (𝓝 0) := by
  have hb : ∀ v g, ‖π g v‖ ≤ ‖v‖ := fun v g => (hπ g v).le
  have hi : ∀ (m : Measure Γ) [IsProbabilityMeasure m] v, Integrable (fun g => π g v) m :=
    fun m _ v => integrable_of_bdd m (hb v)
  let T₀ : H →ₗ[ℝ] H :=
    { toFun := fun v => ∫ g, π g v ∂κ
      map_add' := fun v v' => by
        rw [← integral_add (hi κ v) (hi κ v')]
        simp only [map_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← integral_smul]
        simp only [map_smul] }
  let T : H →L[ℝ] H := T₀.mkContinuous 1 fun v => by
    rw [one_mul]
    exact norm_integral_le_of_bdd κ (hb v)
  have hT : ∀ v, T v = ∫ g, π g v ∂κ := fun _ => rfl
  have hT1 : ‖T‖ ≤ 1 := T₀.mkContinuous_norm_le zero_le_one _
  -- the powers of `T` are the means over the steps of the walk
  have hpow : ∀ m v, T^[m] v = ∫ g, π g v ∂step κ m := by
    intro m
    induction m with
    | zero =>
      intro v
      rw [integral_step_zero, map_one]
      rfl
    | succ m ih =>
      intro v
      rw [Function.iterate_succ_apply, ih, integral_step_succ κ (hb v)]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      change π a (T v) = ∫ b, π (a * b) v ∂κ
      rw [hT, ← (π a).integral_comp_comm (hi κ v)]
      simp only [map_mul, clm_mul_apply]
  have hwalk : ∀ N, birkhoffAverage ℝ T _root_.id (N + 1) ζ = ∫ g, π g ζ ∂walk κ N := by
    intro N
    rw [integral_walk κ (hb ζ)]
    unfold birkhoffAverage birkhoffSum
    simp only [hpow, _root_.id]
  -- a vector fixed by `T` is fixed by the whole group
  have hfix : ∀ y, T y = y → ∀ g, π g y = y := by
    intro y hy
    have h0 : ∫ g, ‖π g y - y‖ ^ 2 ∂κ = 0 := by
      have e : (fun g => ‖π g y - y‖ ^ 2) = fun g => 2 * ‖y‖ ^ 2 - 2 * ⟪y, π g y⟫_ℝ := by
        funext g
        rw [norm_sub_sq_real, hπ, real_inner_comm]
        ring
      have i1 : Integrable (fun g => ⟪y, π g y⟫_ℝ) κ :=
        integrable_of_bdd κ (C := ‖y‖ * ‖y‖) fun g => by
          refine (norm_inner_le_norm _ _).trans ?_
          rw [hπ]
      rw [e, integral_sub (integrable_const _) (i1.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_inner (hi κ y), ← hT, hy,
        real_inner_self_eq_norm_sq, sub_self]
    have i2 : Integrable (fun g => ‖π g y - y‖ ^ 2) κ :=
      integrable_of_bdd κ (C := (‖y‖ + ‖y‖) ^ 2) fun g => by
        rw [norm_pow, norm_norm]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
        rw [hπ]
    have h1 := (integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg _) i2).1 h0
    have h2 : ∀ g, κ {g} ≠ 0 → π g y = y := by
      intro g hg
      by_contra hne
      refine hg (measure_mono_null ?_ (ae_iff.1 h1))
      rintro _ rfl
      change ¬ (‖π _ y - y‖ ^ 2 = 0)
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
      exact hne
    let St : Subgroup Γ :=
      { carrier := {g | π g y = y}
        one_mem' := by
          change π 1 y = y
          rw [map_one]
          rfl
        mul_mem' := by
          intro a b (ha : π a y = y) (hb' : π b y = y)
          change π (a * b) y = y
          rw [map_mul, clm_mul_apply, hb', ha]
        inv_mem' := by
          intro a (ha : π a y = y)
          change π a⁻¹ y = y
          have h3 : π a⁻¹ (π a y) = y := by
            rw [← clm_mul_apply, ← map_mul, inv_mul_cancel, map_one]
            rfl
          rwa [ha] at h3 }
    have h4 : (⊤ : Subgroup Γ) ≤ St := by
      rw [← hκ, Subgroup.closure_le]
      exact fun g hg => h2 g hg
    exact fun g => h4 (Subgroup.mem_top g)
  -- the limit of the averages is fixed, and orthogonal to all invariant vectors
  have hlim := (T.tendsto_birkhoffAverage_orthogonalProjection hT1 ζ).comp (tendsto_add_atTop_nat 1)
  obtain ⟨y, hy⟩ : ∃ y : H, y = ((T.eqLocus (1 : H →L[ℝ] H)).orthogonalProjectionOnto ζ : H) :=
    ⟨_, rfl⟩
  have hyT : T y = y := by
    have h := ((T.eqLocus (1 : H →L[ℝ] H)).orthogonalProjectionOnto ζ).2
    rw [← hy] at h
    exact h
  have hlim' : Tendsto (fun N => ∫ g, π g ζ ∂walk κ N) atTop (𝓝 y) := by
    rw [hy]
    refine hlim.congr fun N => ?_
    exact hwalk N
  have h5 : ∀ N, ⟪y, ∫ g, π g ζ ∂walk κ N⟫_ℝ = 0 := by
    intro N
    rw [← integral_inner (hi _ ζ)]
    have h6 : ∀ g, ⟪y, π g ζ⟫_ℝ = 0 := fun g => by
      have h7 : ⟪π g y, π g ζ⟫_ℝ = ⟪y, ζ⟫_ℝ :=
        LinearIsometry.inner_map_map (⟨(π g).toLinearMap, hπ g⟩ : H →ₗᵢ[ℝ] H) y ζ
      rw [hfix y hyT g] at h7
      rw [h7, real_inner_comm]
      exact hζ y (hfix y hyT)
    simp only [h6, integral_zero]
  have h8 : ⟪y, y⟫_ℝ = 0 := by
    have h9 : Tendsto (fun N => ⟪y, ∫ g, π g ζ ∂walk κ N⟫_ℝ) atTop (𝓝 ⟪y, y⟫_ℝ) :=
      tendsto_const_nhds.inner hlim'
    simp only [h5] at h9
    exact (tendsto_nhds_unique h9 tendsto_const_nhds)
  rwa [inner_self_eq_zero.1 h8] at hlim'

/-- **Random walks average**, on every countable group. -/
theorem averaging_walk (hκ : Subgroup.closure {g | κ {g} ≠ 0} = ⊤) : Averaging (walk κ) where
  prob N := isProbabilityMeasure_walk κ N
  absorb := by
    intro H _ _ _ π hπ ζ hζ δ hδ
    have h0 := tendsto_walk_zero κ hκ π hπ hζ
    obtain ⟨M, hM⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 h0).eventually_lt_const
      (show 0 < δ / 2 by positivity)).exists
    rw [sub_zero] at hM
    obtain ⟨S, hS⟩ := exists_finset_compl (walk κ M)
      (show 0 < δ / (2 * (‖ζ‖ + 1)) by positivity)
    refine ⟨S, fun b => (walk κ M).real {b}, ?_, ?_⟩
    · have h1 := (norm_integral_sub_sum_le (walk κ M) S fun g => (hπ g ζ).le).trans
        (mul_le_mul_of_nonneg_left hS (norm_nonneg ζ))
      have h2 : ‖ζ‖ * (δ / (2 * (‖ζ‖ + 1))) ≤ δ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg ζ]
      have h3 := norm_sub_norm_le (∑ b ∈ S, (walk κ M).real {b} • π b ζ)
        (∫ g, π g ζ ∂walk κ M)
      rw [norm_sub_rev] at h3
      linarith
    · have h4 : Tendsto (fun N : ℕ => 2 * (M : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (2 * (M : ℝ))).comp (tendsto_add_atTop_nat 1)
      filter_upwards [h4.eventually_lt_const (show 0 < δ / 2 by positivity)] with N hN φ hφ
      have h5 := abs_walk_absorb_le κ hφ M N
      have h6 : |(∫ g, ∫ b, φ (g * b) ∂walk κ M ∂walk κ N)
          - ∫ g, ∑ b ∈ S, (walk κ M).real {b} * φ (g * b) ∂walk κ N| ≤ δ / 2 := by
        have h7 : ∀ g, ‖(∫ b, φ (g * b) ∂walk κ M)
            - ∑ b ∈ S, (walk κ M).real {b} * φ (g * b)‖ ≤ δ / 2 := fun g => by
          have h8 := norm_integral_sub_sum_le (walk κ M) S (w := fun b => φ (g * b)) (C := 1)
            fun b => hφ _
          have h9 : δ / (2 * (‖ζ‖ + 1)) ≤ δ / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [norm_nonneg ζ]
          rw [one_mul] at h8
          exact h8.trans (hS.trans h9)
        rw [← integral_sub]
        · exact norm_integral_le_of_bdd _ h7
        · exact integrable_of_bdd _ (C := 1) fun g =>
            norm_integral_le_of_bdd (walk κ M) fun b => hφ _
        · refine integrable_of_bdd _ (C := ∑ b ∈ S, (walk κ M).real {b} * 1) fun g => ?_
          refine norm_sum_le_of_le _ fun b _ => ?_
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hφ _) measureReal_nonneg
      have h10 := abs_sub_le (∫ g, φ g ∂walk κ N) (∫ g, ∫ b, φ (g * b) ∂walk κ M ∂walk κ N)
        (∫ g, ∑ b ∈ S, (walk κ M).real {b} * φ (g * b) ∂walk κ N)
      linarith

end Walk

end GroupApproximation.MultipleAverages
