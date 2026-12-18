import GroupApproximation.Taut.Frame.Explicit
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Measure.Count

/-!
# Tests of the definitions

Four notions of the statement, each on a case where the answer is known to be yes and on one where
it is known to be no. None of this is used in the proof.

* **Distance.** A point has distance `0` from itself, and the points at Euclidean distance `3 / 5`
  from the centre have hyperbolic distance `log 2` from it.
* **Lattices.** A discrete group is a lattice in itself; the trivial subgroup of an infinite group
  is not a lattice.
* **Couplings.** A countable group `A` acts on itself by `x ↦ a x b⁻¹`. This is an ergodic coupling
  of `A` with itself, and it is integrable if `A` is finitely generated. The trivial group is not
  measure equivalent to an infinite group: a fundamental domain of the trivial group is the whole
  space, so the measure is finite, and infinitely many disjoint translates of a set of positive
  measure don't fit in.
* **Property (T).** The trivial group has it, the group of the integers doesn't: it acts on `ℂ` by
  rotations through multiples of a small angle, which move `1` very little and fix only `0`.
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Quaternion Topology

namespace HyperbolicLatticeCouplings

/-! ### Distance -/

/-- A point of the ball has distance `0` from itself. -/
theorem hypDist_self_eq_zero {n : ℕ} {x : Vec ℍ n} (hx : x ∈ hypSpace ℍ n) : hypDist x x = 0 := by
  obtain ⟨z, rfl⟩ := exists_val hx
  rw [hypDist_val, dist_self]

/-- A point at Euclidean distance `3 / 5` from the centre has hyperbolic distance `log 2` from
it. -/
theorem hypDist_eq_log_two {n : ℕ} {y : Vec ℍ n} (hy : ‖y‖ = 3 / 5) :
    hypDist 0 y = Real.log 2 := by
  have h1 : form (column (0 : Vec ℍ n)) (column y) = 1 := by
    simp [form, column]
  have h2 : Real.cosh (Real.log 2) = 5 / 4 := by
    rw [Real.cosh_log two_pos]
    norm_num
  have h3 : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h4 : ‖(1 : ℍ)‖ / (√(1 - ‖(0 : Vec ℍ n)‖ ^ 2) * √(1 - (3 / 5 : ℝ) ^ 2)) = 5 / 4 := by
    rw [h3, norm_zero, norm_one, show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, Real.sqrt_one]
    norm_num
  rw [hypDist, h1, hy, h4, ← h2, Real.arcosh_cosh (Real.log_nonneg one_le_two)]

/-! ### Lattices -/

/-- A discrete group is a lattice in itself, for the counting measure. -/
theorem isLattice_top {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] :
    IsLattice (Measure.count : Measure G) (⊤ : Subgroup G) := by
  refine ⟨inferInstance, {1}, MeasurableSet.of_discrete, ?_, fun g => ⟨g⁻¹, Subgroup.mem_top _, ?_⟩⟩
  · rw [Measure.count_singleton]
    exact ENNReal.one_ne_top
  · exact Set.mem_singleton_iff.2 (mul_inv_cancel g)

/-- The trivial subgroup of an infinite group is not a lattice, for the counting measure. -/
theorem not_isLattice_bot {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [Infinite G] : ¬ IsLattice (Measure.count : Measure G) (⊥ : Subgroup G) := by
  rintro ⟨_, F, _, hF, hc⟩
  have h : F = Set.univ := Set.eq_univ_of_forall fun g => by
    obtain ⟨γ, hγ, hg⟩ := hc g
    rwa [Subgroup.mem_bot.1 hγ, mul_one] at hg
  rw [h, Measure.count_apply_infinite Set.infinite_univ] at hF
  exact hF rfl

/-! ### Couplings -/

/-- The action of `A × A` on the group `A` by `(a, b) x = a x b⁻¹`. -/
@[reducible] def twoSided (A : Type*) [Group A] : MulAction (A × A) A where
  smul g x := g.1 * x * g.2⁻¹
  one_smul x := by
    change (1 : A) * x * (1 : A)⁻¹ = x
    rw [one_mul, inv_one, mul_one]
  mul_smul g h x := by
    change g.1 * h.1 * x * (g.2 * h.2)⁻¹ = g.1 * (h.1 * x * h.2⁻¹) * g.2⁻¹
    simp only [mul_inv_rev, mul_assoc]

section TwoSided

attribute [local instance] twoSided

variable {A : Type*} [Group A]

theorem twoSided_smul (a b x : A) : (a, b) • x = a * x * b⁻¹ := rfl

variable [MeasurableSpace A]

/-- The action is ergodic for the counting measure: it has only one orbit. -/
theorem isErgodic_count : IsErgodic A A (Measure.count : Measure A) := by
  intro E _ hi
  rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Or.inl measure_empty
  · have h : E = Set.univ := Set.eq_univ_of_forall fun y => by
      have h1 := (hi (y * x⁻¹, 1) x).2 hx
      rwa [twoSided_smul, inv_mul_cancel_right, inv_one, mul_one] at h1
    exact Or.inr (by rw [h, Set.compl_univ, measure_empty])

variable [DiscreteMeasurableSpace A]

theorem isLeftDomain_one : IsLeftDomain A A (Measure.count : Measure A) {1} := by
  refine ⟨MeasurableSet.of_discrete, ?_, Eventually.of_forall fun x => ⟨x⁻¹, ?_, fun a ha => ?_⟩⟩
  · rw [Measure.count_singleton]
    exact ENNReal.one_ne_top
  · have h : x⁻¹ * x * (1 : A)⁻¹ = 1 := by rw [inv_mul_cancel, inv_one, mul_one]
    exact Set.mem_singleton_iff.2 h
  · have h : a * x * (1 : A)⁻¹ = 1 := Set.mem_singleton_iff.1 ha
    rw [inv_one, mul_one] at h
    exact eq_inv_of_mul_eq_one_left h

theorem isRightDomain_one : IsRightDomain A A (Measure.count : Measure A) {1} := by
  refine ⟨MeasurableSet.of_discrete, ?_, Eventually.of_forall fun x => ⟨x, ?_, fun b hb => ?_⟩⟩
  · rw [Measure.count_singleton]
    exact ENNReal.one_ne_top
  · have h : (1 : A) * x * x⁻¹ = 1 := by rw [one_mul, mul_inv_cancel]
    exact Set.mem_singleton_iff.2 h
  · have h : (1 : A) * x * b⁻¹ = 1 := Set.mem_singleton_iff.1 hb
    rw [one_mul] at h
    exact (mul_inv_eq_one.1 h).symm

/-- A group with the counting measure is a coupling of the group with itself. -/
theorem isCoupling_count : IsCoupling A A (Measure.count : Measure A) := by
  have hg : ∀ g : A × A, Measurable fun x : A => g • x := fun g => Measurable.of_discrete
  refine ⟨fun g => ⟨hg g, Measure.ext fun s hs => ?_⟩, fun h => ?_,
    ⟨{1}, isLeftDomain_one⟩, ⟨{1}, isRightDomain_one⟩⟩
  · have h : (fun x : A => g • x) ⁻¹' s = (MulAction.toPerm g : Equiv.Perm A).symm '' s :=
      ((MulAction.toPerm g : Equiv.Perm A).image_symm_eq_preimage s).symm
    rw [Measure.map_apply (hg g) hs, h,
      Measure.count_injective_image (MulAction.toPerm g : Equiv.Perm A).symm.injective]
  · have h1 : (Measure.count : Measure A) {1} = 0 :=
      measure_mono_null (Set.subset_univ _) (Measure.measure_univ_eq_zero.2 h)
    rw [Measure.count_singleton] at h1
    exact one_ne_zero h1

/-- This coupling is integrable if the group is finitely generated. -/
theorem isIntegrable_count {S : Finset A} (hS : IsSymmetricGenerating S) :
    IsIntegrable A A (Measure.count : Measure A) := by
  have h : ∀ a : A, (∀ᵐ x ∂(Measure.count : Measure A).restrict {1}, (a, a) • x ∈ ({1} : Set A)) ∧
      ∫⁻ _ in ({1} : Set A), (wordLength S a : ℝ≥0∞) ∂Measure.count ≠ ∞ := by
    refine fun a => ⟨ae_restrict_of_forall_mem MeasurableSet.of_discrete fun x hx => ?_, ?_⟩
    · have h1 : a * x * a⁻¹ = 1 := by rw [Set.mem_singleton_iff.1 hx, mul_one, mul_inv_cancel]
      exact Set.mem_singleton_iff.2 h1
    · rw [setLIntegral_const, Measure.count_singleton, mul_one]
      exact ENNReal.natCast_ne_top _
  exact ⟨⟨S, {1}, fun a _ => a, hS, isRightDomain_one, h⟩,
    ⟨S, {1}, fun a _ => a, hS, isLeftDomain_one, h⟩⟩

end TwoSided

/-- Every countable group is measure equivalent to itself. -/
theorem measureEquivalent_self (A : Type) [Group A] [Countable A] : MeasureEquivalent A A := by
  let _ : MeasurableSpace A := ⊤
  have : DiscreteMeasurableSpace A := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact ⟨A, inferInstance, inferInstance, twoSided A, Measure.count, isCoupling_count⟩

/-- The trivial group is not measure equivalent to an infinite group. -/
theorem not_measureEquivalent_unit (B : Type) [Group B] [Countable B] [Infinite B] :
    ¬ MeasureEquivalent Unit B := by
  rintro ⟨Ω, _, _, _, m, hm⟩
  obtain ⟨Y, hY⟩ := hm.left
  obtain ⟨X, hX⟩ := hm.right
  have hY1 : m Set.univ = m Y := by
    rw [← lintegral_one, ← lintegral_indicator_one hY.measurableSet]
    refine lintegral_congr_ae ?_
    filter_upwards [hY.existsUnique] with ω h
    obtain ⟨a, ha, _⟩ := h
    have h1 : ((1 : Unit × B)) • ω ∈ Y := ha
    rw [one_smul] at h1
    exact (Set.indicator_of_mem h1 (1 : Ω → ℝ≥0∞)).symm
  have hone : Measurable (X.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hX.measurableSet
  have hX1 : ∀ᵐ ω ∂m, ∑' b : B, X.indicator (1 : Ω → ℝ≥0∞) (((1 : Unit), b) • ω) = 1 := by
    filter_upwards [hX.existsUnique] with ω h
    obtain ⟨b, hb, hu⟩ := h
    have h1 : ∑' c : B, X.indicator (1 : Ω → ℝ≥0∞) (((1 : Unit), c) • ω) =
        X.indicator (1 : Ω → ℝ≥0∞) (((1 : Unit), b) • ω) :=
      tsum_eq_single b fun c hc => Set.indicator_of_notMem (fun h2 => hc (hu c h2)) _
    rw [h1]
    exact Set.indicator_of_mem hb (1 : Ω → ℝ≥0∞)
  have hsum : ∑' _ : B, m X = m Set.univ := by
    calc ∑' _ : B, m X
        = ∑' b : B, ∫⁻ ω, X.indicator (1 : Ω → ℝ≥0∞) (((1 : Unit), b) • ω) ∂m :=
          tsum_congr fun b => Eq.symm (((hm.measurePreserving (1, b)).lintegral_comp hone).trans
            (lintegral_indicator_one hX.measurableSet))
      _ = ∫⁻ ω, ∑' b : B, X.indicator (1 : Ω → ℝ≥0∞) (((1 : Unit), b) • ω) ∂m :=
          Eq.symm (lintegral_tsum fun b =>
            (hone.comp (hm.measurePreserving (1, b)).measurable).aemeasurable)
      _ = ∫⁻ _, 1 ∂m := lintegral_congr_ae hX1
      _ = m Set.univ := lintegral_one
  have hX0 : m X = 0 := by
    by_contra h
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h, hY1] at hsum
    exact hY.measure_ne_top hsum.symm
  rw [hX0, tsum_zero] at hsum
  exact hm.ne_zero (Measure.measure_univ_eq_zero.1 hsum.symm)

/-! ### Property (T) -/

/-- The trivial group has property (T). -/
theorem hasPropertyT_unit : HasPropertyT Unit := by
  refine ⟨∅, 1, one_pos, fun E _ _ _ ρ x hx _ => ⟨x, fun h => ?_, fun g => ?_⟩⟩
  · rw [h, norm_zero] at hx
    exact zero_ne_one hx
  · have h : ρ g = 1 := map_one ρ
    rw [h]
    rfl

/-- The rotation of `ℂ` through the angle `t`. -/
noncomputable def turn (t : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toLinearEquiv :=
    LinearEquiv.smulOfNeZero ℂ ℂ (Complex.exp (t * Complex.I)) (Complex.exp_ne_zero _)
  norm_map' w := by
    change ‖Complex.exp (t * Complex.I) * w‖ = ‖w‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem turn_apply (t : ℝ) (w : ℂ) : turn t w = Complex.exp (t * Complex.I) * w := rfl

/-- The integers act on `ℂ`: the number `k` is the rotation through `k t`. -/
noncomputable def turnHom (t : ℝ) : Multiplicative ℤ →* (ℂ ≃ₗᵢ[ℂ] ℂ) :=
  MonoidHom.mk' (fun k => turn ((Multiplicative.toAdd k : ℝ) * t)) fun k l => by
    refine LinearIsometryEquiv.ext fun w => ?_
    change turn (((Multiplicative.toAdd k + Multiplicative.toAdd l : ℤ) : ℝ) * t) w =
      turn ((Multiplicative.toAdd k : ℝ) * t) (turn ((Multiplicative.toAdd l : ℝ) * t) w)
    rw [turn_apply, turn_apply, turn_apply, ← mul_assoc, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, ← add_mul, Int.cast_add]

theorem turnHom_apply (t : ℝ) (k : Multiplicative ℤ) (w : ℂ) :
    turnHom t k w = Complex.exp (((Multiplicative.toAdd k : ℝ) * t : ℝ) * Complex.I) * w := rfl

/-- The group of the integers does not have property (T). -/
theorem not_hasPropertyT_int : ¬ HasPropertyT (Multiplicative ℤ) := by
  rintro ⟨Q, ε, hε, h⟩
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q ∈ Q, ‖turnHom t q 1 - 1‖ < ε := by
    refine (eventually_all_finset Q).2 fun q _ => Eventually.filter_mono nhdsWithin_le_nhds ?_
    simp only [turnHom_apply]
    have hc : Continuous fun t : ℝ =>
        ‖Complex.exp (((Multiplicative.toAdd q : ℝ) * t : ℝ) * Complex.I) * 1 - 1‖ := by
      fun_prop
    have h0 : ‖Complex.exp (((Multiplicative.toAdd q : ℝ) * 0 : ℝ) * Complex.I) * 1 - 1‖ < ε := by
      rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_self, norm_zero]
      exact hε
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t :=
    eventually_of_mem self_mem_nhdsWithin fun _ ht => Set.mem_Ioi.1 ht
  have h2' : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := Eventually.filter_mono nhdsWithin_le_nhds
    (continuousAt_id.eventually_lt continuousAt_const (one_pos : (0 : ℝ) < 1))
  obtain ⟨t, h3, h4, h5⟩ := (h1.and (h2.and h2')).exists
  obtain ⟨y, hy, hi⟩ := h ℂ (turnHom t) 1 norm_one h3
  have h6 : Complex.exp ((((1 : ℤ) : ℝ) * t : ℝ) * Complex.I) * y = y := hi (Multiplicative.ofAdd 1)
  rw [Int.cast_one, one_mul] at h6
  have h7 : Complex.exp (t * Complex.I) = 1 := mul_right_cancel₀ hy (h6.trans (one_mul y).symm)
  have h8 : Real.sin t = 0 := by rw [← Complex.exp_ofReal_mul_I_im, h7, Complex.one_im]
  exact (Real.sin_pos_of_pos_of_lt_pi h4 (h5.trans (by linarith [Real.pi_gt_three]))).ne' h8

end HyperbolicLatticeCouplings
