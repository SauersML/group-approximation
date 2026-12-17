import GroupApproximation.Growth.Exact.JointStatement
import GroupApproximation.Growth.Exact.OnePoint
import GroupApproximation.Growth.Law.Lattice
import GroupApproximation.Growth.Squeeze.Limit
import GroupApproximation.Growth.Squeeze.Mass
import GroupApproximation.Growth.Squeeze.Moments
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# From one height at a time to the joint law: proofs

For the ramps of one height at the start and one at the end, the sum over all starts is, up to the
unit of height, half the height at the start plus a function of the difference of the two heights.
So the law of this difference decides its mean, and by `onePointDecides` the means of all products
of bumps.  From these `Law.lawFromBumps` recovers the joint law.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

namespace GroupApproximation.Growth.Exact

open Law (IsTest latticeSum several)
open Squeeze (Profile mass)

/-! ### Functions of one difference of heights -/

section Difference

variable {α ι : Type} [Fintype ι] {l : Filter α} {P₀ P : α → ProbabilityMeasure (ι → ℝ)}
  {Q : ProbabilityMeasure (ι → ℝ)} {M : ℝ}

theorem lipschitz_apply (i : ι) : LipschitzWith 1 fun z : ι → ℝ ↦ z i := by
  refine LipschitzWith.of_le_add fun x y ↦ ?_
  have h := dist_le_pi_dist x y i
  rw [Real.dist_eq] at h
  linarith [(abs_le.1 h).2]

/-- If a Lipschitz function depends only on one difference of heights, and this difference has the
same limit law for both families, then the means agree in the limit. -/
theorem tendsto_sub_of_difference
    (hM : ∀ᶠ T in l,
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(P₀ T : Measure (ι → ℝ)) ≤ ENNReal.ofReal M ∧
        ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(P T : Measure (ι → ℝ)) ≤ ENNReal.ofReal M)
    (h₀ : Tendsto P₀ l (𝓝 Q)) {i₀ i₁ : ι}
    (h₁ : ∀ φ : ℝ →ᵇ ℝ, Tendsto (fun T ↦ ∫ z, φ (z i₁ - z i₀) ∂(P T : Measure (ι → ℝ))) l
      (𝓝 (∫ z, φ (z i₁ - z i₀) ∂(Q : Measure (ι → ℝ)))))
    {h : (ι → ℝ) → ℝ} (hh : LipschitzWith 1 h) {q : ℝ → ℝ} (hq : Continuous q)
    (e : ∀ z, h z = q (z i₁ - z i₀)) :
    Tendsto (fun T ↦ ∫ z, h z ∂(P₀ T : Measure (ι → ℝ)) - ∫ z, h z ∂(P T : Measure (ι → ℝ))) l
      (𝓝 0) := by
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have up : ENNReal.ofReal M ≤ ENNReal.ofReal (max M 0) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * h 0 ^ 2 + 2 * max M 0 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    linarith [sq_nonneg (h 0)]
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  obtain ⟨R, hR, hDR⟩ : ∃ R : ℝ, 0 < R ∧ D / R < δ / 3 := by
    have hR : 0 < 3 * (D + 1) / δ := by positivity
    refine ⟨3 * (D + 1) / δ, hR, ?_⟩
    rw [div_lt_iff₀ hR]
    have h1 : δ / 3 * (3 * (D + 1) / δ) = D + 1 := by field_simp
    linarith
  have hbd : ∀ t : ℝ, |max (-R) (min (q t) R)| ≤ R := fun t ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcut : Continuous fun t : ℝ ↦ max (-R) (min (q t) R) :=
    continuous_const.max (hq.min continuous_const)
  have a0 : Tendsto (fun T ↦ ∫ z, max (-R) (min (h z) R) ∂(P₀ T : Measure (ι → ℝ))) l
      (𝓝 (∫ z, max (-R) (min (h z) R) ∂(Q : Measure (ι → ℝ)))) :=
    Squeeze.tendsto_integral_of_bounded h₀
      (continuous_const.max (hh.continuous.min continuous_const)) (C := R) fun z ↦ by
        rw [e]
        exact hbd _
  have a1 : Tendsto (fun T ↦ ∫ z, max (-R) (min (h z) R) ∂(P T : Measure (ι → ℝ))) l
      (𝓝 (∫ z, max (-R) (min (h z) R) ∂(Q : Measure (ι → ℝ)))) := by
    have e' : h = fun z ↦ q (z i₁ - z i₀) := funext e
    rw [e']
    exact h₁ (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : ℝ ↦ max (-R) (min (q t) R)) hcut R hbd)
  have a2 := a0.sub a1
  rw [sub_self] at a2
  filter_upwards [hM, Metric.tendsto_nhds.1 a2 (δ / 3) (by positivity)] with T hT h3
  have b0 := Squeeze.abs_integral_sub_cut_le hh hM0 (hT.1.trans up) hR
  have b1 := Squeeze.abs_integral_sub_cut_le hh hM0 (hT.2.trans up) hR
  rw [← hD, abs_le] at b0 b1
  rw [Real.dist_eq, sub_zero, abs_lt] at h3 ⊢
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, h3.1, h3.2]

/-- Moving all heights up by `a` adds `a / 2` to the mass. -/
theorem mass_shift {ψ : (ι → ℝ) → ℝ} (hψ : Profile ψ) (a : ℝ) (x : ι → ℝ) :
    mass ψ (fun i ↦ a + x i) = mass ψ x + a / 2 := by
  have key : ∀ (b : ℝ) (y : ι → ℝ), 0 ≤ b → mass ψ (fun i ↦ b + y i) = mass ψ y + b / 2 := by
    intro b y hb
    have h1 : Squeeze.gap (fun r : ℝ ↦ ψ fun i ↦ r + b + y i) =
        Squeeze.gap (fun r : ℝ ↦ ψ fun i ↦ r + y i) + b := (hψ.step y).gap_shift hb
    have h2 : (fun r : ℝ ↦ ψ fun i ↦ r + (b + y i)) = fun r : ℝ ↦ ψ fun i ↦ r + b + y i :=
      funext fun r ↦ congrArg ψ (funext fun i ↦ (add_assoc r b (y i)).symm)
    rw [Squeeze.mass_eq_gap, Squeeze.mass_eq_gap, h2, h1]
    ring
  rcases le_total 0 a with ha | ha
  · exact key a x ha
  · have h1 := key (-a) (fun i ↦ a + x i) (by linarith)
    have h2 : (fun i ↦ -a + (a + x i)) = x := funext fun i ↦ by ring
    rw [h2] at h1
    linarith

end Difference

/-! ### One test function for the start and one for the end -/

section Pair

variable {S : Type}

/-- The function `F` of the heights at the start and the function `G` of those at the end. -/
def pair (F G : (S → ℝ) → ℝ) (j : Fin 2) : (S → ℝ) → ℝ :=
  if j = 0 then F else G

theorem several_pair (F G : (S → ℝ) → ℝ) (z : Heights S) :
    several (pair F G) z = F (fun s ↦ z (0, s)) * G fun s ↦ z (1, s) :=
  Fin.prod_univ_two fun j ↦ pair F G j fun s ↦ z (j, s)

variable [Fintype S]

theorem Climbs.isTest {K : ℝ} {F : (S → ℝ) → ℝ} (h : Climbs K F) : IsTest F :=
  ⟨h.mono, h.nonneg, h.le_one, h.lipschitz, K, h.top, h.bot⟩

theorem isTest_pair {F G : (S → ℝ) → ℝ} (hF : IsTest F) (hG : IsTest G) (j : Fin 2) :
    IsTest (pair F G j) := by
  unfold pair
  split_ifs
  exacts [hF, hG]

theorem profile_several {F : Fin 2 → (S → ℝ) → ℝ} (hF : ∀ j, IsTest (F j)) :
    Profile (several F) where
  mono x y h := Finset.prod_le_prod (fun j _ ↦ (hF j).nonneg _)
    fun j _ ↦ (hF j).mono fun s ↦ h (j, s)
  measurable := (Law.continuous_several fun j ↦ by
    obtain ⟨C, hC⟩ := (hF j).lipschitz
    exact hC.continuous).measurable
  nonneg z := Finset.prod_nonneg fun j _ ↦ (hF j).nonneg _
  le_one z := Finset.prod_le_one (fun j _ ↦ (hF j).nonneg _) fun j _ ↦ (hF j).le_one _
  ends := by
    choose K hK1 hK0 using fun j ↦ (hF j).ends
    refine ⟨max (K 0) (K 1), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · refine Finset.prod_eq_one fun j _ ↦ hK1 j _ fun s ↦ le_trans ?_ (hz (j, s))
      fin_cases j
      exacts [le_max_left _ _, le_max_right _ _]
    · refine Finset.prod_eq_zero (Finset.mem_univ 0) (hK0 0 _ fun s ↦ (hz (0, s)).trans ?_)
      exact neg_le_neg (le_max_left _ _)

/-- The mean of the sum over all starts is the mean of the mass, up to the unit of height. -/
theorem abs_integral_latticeSum_sub_le {F : Fin 2 → (S → ℝ) → ℝ} (hF : ∀ j, IsTest (F j)) {ε M : ℝ}
    (hε : 0 < ε) {ρ : ProbabilityMeasure (Heights S)}
    (hM : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(ρ : Measure (Heights S)) ≤ ENNReal.ofReal M) :
    |∫ z, latticeSum F ε z ∂(ρ : Measure (Heights S)) -
      ∫ z, mass (several F) z ∂(ρ : Measure (Heights S))| ≤ ε := by
  have hψ := profile_several hF
  have h1 : Integrable (mass (several F)) (ρ : Measure (Heights S)) :=
    Squeeze.integrable_of_lipschitz hψ.lipschitz_mass hM
  have h2 : ∀ z : Heights S, ‖latticeSum F ε z - mass (several F) z‖ ≤ ε := fun z ↦ by
    rw [Real.norm_eq_abs]
    exact hψ.abs_latticeMass_sub_mass_le hε z
  have h3 : Measurable fun z : Heights S ↦ latticeSum F ε z - mass (several F) z :=
    ((hψ.measurable_latticeMass hε).const_mul ε).sub hψ.lipschitz_mass.continuous.measurable
  have h4 : Integrable (fun z : Heights S ↦ latticeSum F ε z - mass (several F) z)
      (ρ : Measure (Heights S)) :=
    Integrable.of_bound h3.aestronglyMeasurable ε (Eventually.of_forall h2)
  have h5 : Integrable (fun z : Heights S ↦ latticeSum F ε z) (ρ : Measure (Heights S)) :=
    (h4.add h1).congr (Eventually.of_forall fun z ↦ sub_add_cancel _ _)
  have h6 := norm_integral_le_of_norm_le_const (μ := (ρ : Measure (Heights S)))
    (Eventually.of_forall h2)
  rw [integral_sub h5 h1, Real.norm_eq_abs, probReal_univ, mul_one] at h6
  exact h6

end Pair

/-! ### Two ramps -/

section Ramps

variable {Θ S : Type} [Fintype S] {l : Filter Θ} {ε : Θ → ℝ}
  {P₀ P : Θ → ProbabilityMeasure (Heights S)} {Q : ProbabilityMeasure (Heights S)} {M : ℝ}

/-- The mass of two ramps depends on the difference of the two heights, up to half the height at the
start. -/
theorem mass_ramps {K : ℝ} (hK : 0 < K) (s s' : S) :
    ∃ q : ℝ → ℝ, Continuous q ∧ ∀ z : Heights S,
      mass (several (pair (fun x ↦ ramp K (x s)) fun x ↦ ramp K (x s'))) z =
        q (z (1, s') - z (0, s)) + z (0, s) / 2 := by
  classical
  have hψ := profile_several
    (isTest_pair (climbs_ramp hK s).isTest (climbs_ramp hK s').isTest)
  have hn : ((0 : Fin 2), s) ≠ (1, s') := fun h ↦ by
    have h' : (0 : Fin 2) = 1 := congrArg Prod.fst h
    exact absurd h' (by decide)
  refine ⟨fun d ↦ mass (several (pair (fun x ↦ ramp K (x s)) fun x ↦ ramp K (x s')))
    fun i ↦ if i = (1, s') then d else 0, hψ.lipschitz_mass.continuous.comp
      (continuous_pi fun i ↦ ?_), fun z ↦ ?_⟩
  · by_cases hi : i = (1, s')
    · simp only [if_pos hi]
      exact continuous_id
    · simp only [if_neg hi]
      exact continuous_const
  · refine Eq.trans ?_ (mass_shift hψ (z (0, s)) fun i ↦
      if i = (1, s') then z (1, s') - z (0, s) else 0)
    rw [Squeeze.mass_eq_gap, Squeeze.mass_eq_gap]
    refine congrArg (fun φ : ℝ → ℝ ↦ 1 / 2 * Squeeze.gap φ) (funext fun r ↦ ?_)
    refine (several_pair _ _ _).trans (Eq.trans ?_ (several_pair _ _ _).symm)
    change ramp K (r + z (0, s)) * ramp K (r + z (1, s')) =
      ramp K (r + (z (0, s) + if ((0 : Fin 2), s) = (1, s') then z (1, s') - z (0, s) else 0)) *
        ramp K (r + (z (0, s) + if ((1 : Fin 2), s') = (1, s') then z (1, s') - z (0, s) else 0))
    rw [if_neg hn, if_pos rfl, add_zero, add_sub_cancel]

/-- For two ramps the sums over all starts agree in the limit. -/
theorem tendsto_ramps {K : ℝ} (hK : 0 < K) (s s' : S) (hε : ∀ᶠ T in l, 0 < ε T)
    (hε0 : Tendsto ε l (𝓝 0))
    (hmean : ∀ᶠ T in l, ∀ s, ∫ z, z (0, s) ∂(P₀ T : Measure (Heights S)) =
      ∫ z, z (0, s) ∂(P T : Measure (Heights S)))
    (hM : ∀ᶠ T in l,
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(P₀ T : Measure (Heights S)) ≤ ENNReal.ofReal M ∧
        ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(P T : Measure (Heights S)) ≤ ENNReal.ofReal M)
    (h₁ : ∀ φ : ℝ →ᵇ ℝ,
      Tendsto (fun T ↦ ∫ z, φ (z (1, s') - z (0, s)) ∂(P T : Measure (Heights S))) l
        (𝓝 (∫ z, φ (z (1, s') - z (0, s)) ∂(Q : Measure (Heights S)))))
    (h₀ : Tendsto P₀ l (𝓝 Q)) :
    Tendsto (fun T ↦
      ∫ z, latticeSum (pair (fun x ↦ ramp K (x s)) fun x ↦ ramp K (x s')) (ε T) z
        ∂(P₀ T : Measure (Heights S)) -
      ∫ z, latticeSum (pair (fun x ↦ ramp K (x s)) fun x ↦ ramp K (x s')) (ε T) z
        ∂(P T : Measure (Heights S))) l (𝓝 0) := by
  have ht := isTest_pair (climbs_ramp hK s).isTest (climbs_ramp hK s').isTest
  obtain ⟨q, hq, e⟩ := mass_ramps hK s s'
  generalize pair (fun x ↦ ramp K (x s)) (fun x ↦ ramp K (x s')) = F at ht e ⊢
  have hψ := profile_several ht
  have hh : LipschitzWith 1 fun z : Heights S ↦ (mass (several F) z - z (0, s) / 2) / 2 := by
    refine LipschitzWith.of_le_add fun x y ↦ ?_
    have a := hψ.lipschitz_mass.le_add_mul x y
    rw [NNReal.coe_one, one_mul] at a
    have b := dist_le_pi_dist x y (0, s)
    rw [Real.dist_eq] at b
    have c : 0 ≤ dist x y := dist_nonneg
    linarith [(abs_le.1 b).1]
  have main := tendsto_sub_of_difference hM h₀ h₁ hh (hq.div_const 2) fun z ↦ by
    change (mass (several F) z - z (0, s) / 2) / 2 = q (z (1, s') - z (0, s)) / 2
    rw [e z, add_sub_cancel_right]
  have mean : ∀ ρ : ProbabilityMeasure (Heights S),
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(ρ : Measure (Heights S)) ≤ ENNReal.ofReal M →
      ∫ z, (mass (several F) z - z (0, s) / 2) / 2 ∂(ρ : Measure (Heights S)) =
        (∫ z, mass (several F) z ∂(ρ : Measure (Heights S)) -
          (∫ z, z (0, s) ∂(ρ : Measure (Heights S))) / 2) / 2 := by
    intro ρ hρ
    have a : Integrable (fun z : Heights S ↦ mass (several F) z) (ρ : Measure (Heights S)) :=
      Squeeze.integrable_of_lipschitz hψ.lipschitz_mass hρ
    have b : Integrable (fun z : Heights S ↦ z (0, s)) (ρ : Measure (Heights S)) :=
      Squeeze.integrable_of_lipschitz (lipschitz_apply (0, s)) hρ
    have c : ∫ z : Heights S, (mass (several F) z - z (0, s) / 2) ∂(ρ : Measure (Heights S)) =
        ∫ z, mass (several F) z ∂(ρ : Measure (Heights S)) -
          ∫ z : Heights S, z (0, s) / 2 ∂(ρ : Measure (Heights S)) :=
      integral_sub a (b.div_const 2)
    rw [integral_div, c, integral_div]
  have rest : Tendsto (fun T ↦ ∫ z, latticeSum F (ε T) z ∂(P₀ T : Measure (Heights S)) -
      ∫ z, latticeSum F (ε T) z ∂(P T : Measure (Heights S)) -
      2 * (∫ z, (mass (several F) z - z (0, s) / 2) / 2 ∂(P₀ T : Measure (Heights S)) -
        ∫ z, (mass (several F) z - z (0, s) / 2) / 2 ∂(P T : Measure (Heights S)))) l (𝓝 0) := by
    have h2 := hε0.const_mul 2
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hε, hmean, hM] with T hT hm hMT
    have c0 := abs_le.1 (abs_integral_latticeSum_sub_le ht hT hMT.1)
    have c1 := abs_le.1 (abs_integral_latticeSum_sub_le ht hT hMT.2)
    rw [mean _ hMT.1, mean _ hMT.2, hm s, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [c0.1, c0.2, c1.1, c1.2]
  have sum := rest.add (main.const_mul 2)
  rw [mul_zero, add_zero] at sum
  exact sum.congr fun T ↦ sub_add_cancel _ _

end Ramps

/-! ### Counting all starts -/

section Counted

variable {S : Type}

/-- The heights at the start and the heights at the end. -/
def split (z : Heights S) : (S → ℝ) × (S → ℝ) :=
  (fun s ↦ z (0, s), fun s ↦ z (1, s))

theorem measurable_split : Measurable (split (S := S)) :=
  (measurable_pi_lambda _ fun s ↦ measurable_pi_apply (0, s)).prodMk
    (measurable_pi_lambda _ fun s ↦ measurable_pi_apply (1, s))

/-- The indicator of a start of height at least `0` at the place `s₀`. -/
noncomputable def atLeastZero (s₀ : S) (p : (S → ℝ) × (S → ℝ)) : ℝ :=
  (Ici (0 : ℝ)).indicator 1 (p.1 s₀)

/-- The start runs through all even heights, each counted with the mass `ε`. -/
noncomputable def counted (ε : ℝ) (ρ : ProbabilityMeasure (Heights S)) :
    Measure ((S → ℝ) × (S → ℝ)) :=
  (Law.spread (Law.lattice ε fun _ ↦ 1) (ρ : Measure (Heights S))).map split

theorem several_pair_sub (F G : (S → ℝ) → ℝ) (s₀ : S) (z : Heights S) :
    several (pair F G) z - (Ici (0 : ℝ)).indicator 1 (z (0, s₀)) =
      F (split z).1 * G (split z).2 - atLeastZero s₀ (split z) :=
  congrArg (fun t : ℝ ↦ t - (Ici (0 : ℝ)).indicator 1 (z (0, s₀))) (several_pair F G z)

variable [Fintype S] {F G : (S → ℝ) → ℝ} {s₀ : S} {ε : ℝ} {ρ : ProbabilityMeasure (Heights S)}

theorem measurable_integrand (hF : IsTest F) (hG : IsTest G) (s₀ : S) :
    Measurable fun p : (S → ℝ) × (S → ℝ) ↦ F p.1 * G p.2 - atLeastZero s₀ p := by
  obtain ⟨C, hC⟩ := hF.lipschitz
  obtain ⟨C', hC'⟩ := hG.lipschitz
  exact ((hC.continuous.measurable.comp measurable_fst).mul
    (hC'.continuous.measurable.comp measurable_snd)).sub
      ((measurable_one.indicator measurableSet_Ici).comp
        ((measurable_pi_apply s₀).comp measurable_fst))

theorem integrable_counted (hF : IsTest F) (hG : IsTest G) (hε : 0 < ε)
    (h0 : ∀ᵐ z ∂(ρ : Measure (Heights S)), z (0, s₀) = 0)
    (hn : Integrable (fun z ↦ ‖z‖) (ρ : Measure (Heights S))) :
    Integrable (fun p ↦ F p.1 * G p.2 - atLeastZero s₀ p) (counted ε ρ) :=
  (integrable_map_measure (measurable_integrand hF hG s₀).aestronglyMeasurable
    measurable_split.aemeasurable).2
      ((Law.integrable_centred (isTest_pair hF hG) (i₀ := (0, s₀)) hε h0 hn).congr
        (Eventually.of_forall fun z ↦ several_pair_sub F G s₀ z))

theorem pairMean_counted (hF : IsTest F) (hG : IsTest G) (hε : 0 < ε)
    (h0 : ∀ᵐ z ∂(ρ : Measure (Heights S)), z (0, s₀) = 0)
    (hn : Integrable (fun z ↦ ‖z‖) (ρ : Measure (Heights S))) :
    pairMean (atLeastZero s₀) (counted ε ρ) F G =
      ∫ z, latticeSum (pair F G) ε z ∂(ρ : Measure (Heights S)) := by
  rw [← Law.integral_centred (isTest_pair hF hG) (i₀ := (0, s₀)) hε h0 hn]
  exact (integral_map measurable_split.aemeasurable
    (measurable_integrand hF hG s₀).aestronglyMeasurable).trans
      (integral_congr_ae (Eventually.of_forall fun z ↦ (several_pair_sub F G s₀ z).symm))

end Counted

/-! ### The two theorems -/

/-- A smooth function with compact support is a bump for all large boxes. -/
theorem exists_bump {S : Type} [Fintype S] {f : (S → ℝ) → ℝ} (hf : f ∈ Law.bumps S) :
    ∃ K₀ L : ℝ, 0 < L ∧ ∀ K, K₀ ≤ K → Bump K L f := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf.2 hf.1 (by simp)
  obtain ⟨R, hR⟩ := (HasCompactSupport.isCompact hf.2).isBounded.subset_closedBall 0
  have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
  refine ⟨R + 1, C + 1, by linarith, fun K hK ↦ ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have h0 : 0 ≤ ∑ i, |x i - y i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have h1 := hC.dist_le_mul x y
    rw [Real.dist_eq] at h1
    have h2 : dist x y ≤ ∑ i, |x i - y i| := (dist_pi_le_iff h0).2 fun i ↦ by
      rw [Real.dist_eq]
      exact Finset.single_le_sum (f := fun i ↦ |x i - y i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    calc |f x - f y| ≤ C * dist x y := h1
      _ ≤ C * ∑ i, |x i - y i| := mul_le_mul_of_nonneg_left h2 hC0
      _ ≤ (C + 1) * ∑ i, |x i - y i| := mul_le_mul_of_nonneg_right (by linarith) h0
  · obtain ⟨s, hs⟩ := hx
    refine image_eq_zero_of_notMem_tsupport fun hz ↦ ?_
    have h1 : dist (x s) ((0 : S → ℝ) s) ≤ R :=
      (dist_le_pi_dist x 0 s).trans (Metric.mem_closedBall.1 (hR hz))
    rw [Pi.zero_apply, Real.dist_eq, sub_zero] at h1
    linarith

/-- See `JointFromOneHeight`. -/
theorem jointFromOneHeight : JointFromOneHeight := by
  intro Θ S _ l ε P₀ P Q s₀ M hε hε0 h0 hmean hM hord h1 hP₀
  haveI : Nonempty S := ⟨s₀⟩
  have hn : ∀ ρ : ProbabilityMeasure (Heights S),
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(ρ : Measure (Heights S)) ≤ ENNReal.ofReal M →
      Integrable (fun z ↦ ‖z‖) (ρ : Measure (Heights S)) := fun ρ hρ ↦
    Squeeze.integrable_of_lipschitz lipschitzWith_one_norm hρ
  refine Law.lawFromBumps (j₀ := (0 : Fin 2)) (s₀ := s₀)
    (Law.latticeSpreads (w := fun _ ↦ (1 : ℝ)) hε continuous_const fun _ ↦ one_pos)
    (h0.mono fun T h ↦ ⟨h.2, h.1⟩) ?_ hP₀
  intro f hf
  obtain ⟨K₀, L, hL, hf0⟩ := exists_bump (hf 0)
  obtain ⟨K₁, L', hL', hf1⟩ := exists_bump (hf 1)
  obtain ⟨K, hK, k0, k1⟩ : ∃ K : ℝ, 0 < K ∧ K₀ ≤ K ∧ K₁ ≤ K :=
    ⟨max 1 (max K₀ K₁), lt_max_of_lt_left one_pos, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have b0 := hf0 K k0
  have b1 := hf1 K k1
  have good : ∀ᶠ T in l, MoreAligned K (atLeastZero s₀) (counted (ε T) (P₀ T))
      (counted (ε T) (P T)) := by
    filter_upwards [hε, h0, hM, hord] with T e z m o
    refine ⟨fun F G hF hG ↦ integrable_counted hF.isTest hG.isTest e z.1 (hn _ m.1),
      fun F G hF hG ↦ integrable_counted hF.isTest hG.isTest e z.2 (hn _ m.2),
      fun F G hF hG ↦ ?_⟩
    rw [pairMean_counted hF.isTest hG.isTest e z.1 (hn _ m.1),
      pairMean_counted hF.isTest hG.isTest e z.2 (hn _ m.2)]
    exact o (pair F G) (isTest_pair hF.isTest hG.isTest)
  have small : Tendsto (fun T ↦ onePoint K (atLeastZero s₀) (counted (ε T) (P₀ T))
      (counted (ε T) (P T))) l (𝓝 0) := by
    have t := tendsto_finsetSum (Finset.univ : Finset S) fun s _ ↦
      tendsto_finsetSum (Finset.univ : Finset S) fun s' _ ↦
        tendsto_ramps hK s s' hε hε0 hmean hM (h1 s s') hP₀
    simp only [Finset.sum_const_zero] at t
    refine t.congr' ?_
    filter_upwards [hε, h0, hM] with T e z m
    rw [onePoint]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [pairMean_counted (climbs_ramp hK s).isTest (climbs_ramp hK s').isTest e z.1 (hn _ m.1),
      pairMean_counted (climbs_ramp hK s).isTest (climbs_ramp hK s').isTest e z.2 (hn _ m.2)]
  have key := onePointDecides hK hL hL' good b0 b1 small
  have hm : ∀ μ : Measure ((S → ℝ) × (S → ℝ)),
      AEStronglyMeasurable (fun p ↦ f 0 p.1 * f 1 p.2) μ := fun μ ↦
    ((b0.continuous.comp continuous_fst).mul
      (b1.continuous.comp continuous_snd)).aestronglyMeasurable
  have hs : ∀ z : Heights S, f 0 (split z).1 * f 1 (split z).2 = several f z := fun z ↦
    (Fin.prod_univ_two fun j ↦ f j fun s ↦ z (j, s)).symm
  have tr : ∀ (T : Θ) (ρ : ProbabilityMeasure (Heights S)),
      ∫ p, f 0 p.1 * f 1 p.2 ∂counted (ε T) ρ =
        ∫ z, several f z ∂Law.spread (Law.lattice (ε T) fun _ ↦ 1) (ρ : Measure (Heights S)) :=
    fun T ρ ↦ (integral_map measurable_split.aemeasurable (hm _)).trans
      (integral_congr_ae (Eventually.of_forall hs))
  have back : ∀ (T : Θ) (ρ : ProbabilityMeasure (Heights S)),
      Integrable (fun p ↦ f 0 p.1 * f 1 p.2) (counted (ε T) ρ) →
      Integrable (fun z ↦ several f z)
        (Law.spread (Law.lattice (ε T) fun _ ↦ 1) (ρ : Measure (Heights S))) := fun T ρ h ↦
    ((integrable_map_measure (hm _) measurable_split.aemeasurable).1 h).congr
      (Eventually.of_forall hs)
  change (∀ᶠ T in l,
      Integrable (fun z ↦ several f z - 0)
        (Law.spread (Law.lattice (ε T) fun _ ↦ 1) (P T : Measure (Heights S))) ∧
      Integrable (fun z ↦ several f z - 0)
        (Law.spread (Law.lattice (ε T) fun _ ↦ 1) (P₀ T : Measure (Heights S)))) ∧
    Tendsto (fun T ↦
      ∫ z, (several f z - 0) ∂Law.spread (Law.lattice (ε T) fun _ ↦ 1)
        (P T : Measure (Heights S)) -
      ∫ z, (several f z - 0) ∂Law.spread (Law.lattice (ε T) fun _ ↦ 1)
        (P₀ T : Measure (Heights S))) l (𝓝 0)
  simp only [sub_zero]
  constructor
  · filter_upwards [good] with T g
    exact ⟨back T _ (Bump.integrable_mul hK hL hL' g.int₁ b0 b1),
      back T _ (Bump.integrable_mul hK hL hL' g.int₀ b0 b1)⟩
  · have key' := key.neg
    rw [neg_zero] at key'
    refine key'.congr fun T ↦ ?_
    rw [tr, tr]
    exact neg_sub _ _

/-- See `LimitFromOneHeight`. -/
theorem limitFromOneHeight : LimitFromOneHeight := by
  intro S _ law ν s₀ hstart hmean hM hord h₁ h₀
  refine ⟨fun c hc ↦ ?_, hM⟩
  obtain ⟨M, m⟩ := hM c hc
  obtain ⟨M', m'⟩ := hM 0 le_rfl
  refine jointFromOneHeight (M := max M M') (ε := fun T : ℝ ↦ T ^ (-(1 / 3) : ℝ))
    ((eventually_gt_atTop 0).mono fun T hT ↦ Real.rpow_pos_of_pos hT _) Squeeze.tendsto_scale
    ((hstart 0 le_rfl).and (hstart c hc)) ((hmean c hc).mono fun T h s ↦ (h s).symm) ?_
    (hord c hc) (h₁ c hc) h₀
  filter_upwards [m, m'] with T a b
  exact ⟨b.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),
    a.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

end GroupApproximation.Growth.Exact
