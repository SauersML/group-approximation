import GroupApproximation.KExclusion.Equilibrium.TwoWay.Balance
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Bound
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Far
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Time
import GroupApproximation.KExclusion.Equilibrium.Unique

/-!
# One law that stays for every density, with jumps in both directions

Particles jump to the right with the rate `p` and to the left with the rate `q`, and there are at
most `K` at a place.  `Still K p q ν` says that the law `ν` of a row is kept by the shift and by the
motion.  `HasDensity ρ ν`, from `KExclusion/Equilibrium/Unique`, says that long stretches of the row
have the density `ρ`.

* `exists_still_even`: for every density `ρ` in `[0, K]` there is such a law.
* `Still.eq`: there is only one, if `0 < p + q`.
* `Still.ergodic`: it is ergodic under the shift.

The proof is that of `KExclusion/Equilibrium/Unique`, where all particles move in one direction.
What changes is the reason why two rows with the same clocks are ordered in a law that stays: the
mean rate of change is zero for every bounded function of finitely many places
(`balanced_of_kept`), and `ae_ordered` needs only this.

The coupling with the same clocks is due to T. M. Liggett (Ann. Probab. 4 (1976), 339-356), who used
it to determine the equilibria of the exclusion process.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

variable {K : ℕ} {p q ρ : ℝ} {ν ν₁ ν₂ : Measure (ℤ → ℕ)}

/-- The shift and the motion keep the law `ν` of a row with at most `K` particles at each place. -/
structure Still (K : ℕ) (p q : ℝ) (ν : Measure (ℤ → ℕ)) : Prop where
  prob : IsProbabilityMeasure ν
  room : ν (atMost K)ᶜ = 0
  kept : ν.map shift = ν
  stays : ∀ t, (ν.prod (law p q)).map (rowAfter K p q t) = ν

/-! ### Existence -/

/-- **For every density there is a law that stays.** -/
theorem exists_still_even (hp : 0 ≤ p) (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hρK : ρ ≤ K) :
    ∃ ν, Still K p q ν ∧ HasDensity ρ ν := by
  obtain ⟨μ, hμ, hμS, hμe⟩ := exists_even_start hρ hρK
  have hμQ : μ (atMost K)ᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hμe.mono fun x hx h ↦ h hx.1)
  obtain ⟨ν, hν, hνQ, hνS, hst, hle⟩ := (motion_row K hp hq).exists_still (isCompact_atMost K)
    continuous_shift (fun t x _ f ↦ integral_shift_rowAfter K p q t x f) μ hμQ hμS
  refine ⟨ν, ⟨hν, hνQ, hνS, hst⟩, fun ε hε ↦ ?_⟩
  obtain ⟨C, -, H⟩ := exists_spread_le K
  refine ⟨max 1 ⌈(C / ε) ^ 2⌉₊, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk2 : (C / ε) ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hk))
  -- the bound is small enough
  have h1 : C * √(k : ℝ) ≤ ε * k := by
    have h3 : C / ε ≤ √(k : ℝ) := (le_abs_self _).trans (Real.abs_le_sqrt hk2)
    have h4 : C ≤ √(k : ℝ) * ε := (div_le_iff₀ hε).1 h3
    have h5 : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
    have h6 : C * √(k : ℝ) ≤ √(k : ℝ) * ε * √(k : ℝ) :=
      mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
    have h7 : √(k : ℝ) * ε * √(k : ℝ) = ε * k := by
      linear_combination ε * h5
    linarith
  -- the deviation as a bounded continuous function
  let B : ℝ := (K + ρ) * k
  have hB : 0 ≤ B := mul_nonneg (add_nonneg (Nat.cast_nonneg K) hρ) (Nat.cast_nonneg k)
  have h0 : ∀ x, 0 ≤ min |spread ρ (-1 + 1) k x| B := fun x ↦ le_min (abs_nonneg _) hB
  have hb : ∀ x, |min |spread ρ (-1 + 1) k x| B| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (h0 x)]
    exact min_le_right _ _
  let f : (ℤ → ℕ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ min |spread ρ (-1 + 1) k x| B)
    ((continuous_abs.comp (continuous_spread ρ (-1 + 1) k)).min continuous_const) B hb
  have hf : ∀ x ∈ atMost K, f x = |spread ρ (-1 + 1) k x| := fun x hx ↦
    min_eq_left (abs_spread_le hρ hx _ _)
  have h2 : ∫ x, f x ∂ν ≤ C * √(k : ℝ) := by
    refine hle f _ fun t ↦ ?_
    have h3 := (motion_row K hp hq).integral_lawAt μ t f.continuous.stronglyMeasurable (C := B) hb
    unfold lawAt at h3
    rw [h3]
    refine (le_abs_self _).trans (abs_integral_le_of_ae (hμe.mono fun x hx ↦ ?_))
    have h4 : ∫ ω, f (rowAfter K p q t (x, ω)) ∂law p q =
        ∫ ω, |spread ρ (-1 + 1) k (rowAfter K p q t (x, ω))| ∂law p q :=
      integral_congr_ae (ae_of_all _ fun ω ↦ hf _ (rowAfter_le hx.1 t ω))
    rw [h4, abs_of_nonneg (integral_nonneg fun ω ↦ abs_nonneg _)]
    exact H hp hq hρ hρK x hx.1 hx.2 t (-1 + 1) hk1
  have h5 : ∫ x, |∑ i ∈ Finset.range k, (x i : ℝ) - ρ * k| ∂ν = ∫ x, f x ∂ν := by
    refine integral_congr_ae ((ae_mem_of_compl_null hνQ).mono fun x hx ↦ ?_)
    change |∑ i ∈ Finset.range k, (x i : ℝ) - ρ * k| = f x
    rw [hf x hx, spread_eq]
  rw [h5]
  exact h2.trans h1

/-! ### Two laws in one -/

/-- **Two laws that stay are the laws of two rows that move by the same clocks and together have a
law that stays.**  Bounds that hold at all times for independent starts hold for this law, too. -/
theorem exists_coupling (hp : 0 ≤ p) (hq : 0 ≤ q) (h₁ : Still K p q ν₁) (h₂ : Still K p q ν₂) :
    ∃ π : Measure ((ℤ → ℕ) × (ℤ → ℕ)), IsProbabilityMeasure π ∧ π (atMost K ×ˢ atMost K)ᶜ = 0 ∧
      π.map (Prod.map shift shift) = π ∧ (∀ t, (π.prod (law p q)).map (pairAfter K p q t) = π) ∧
      π.map Prod.fst = ν₁ ∧ π.map Prod.snd = ν₂ ∧
      ∀ (f : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ) (C : ℝ),
        (∀ t, ∫ z, f z ∂((ν₁.prod ν₂).prod (law p q)).map (pairAfter K p q t) ≤ C) →
          ∫ z, f z ∂π ≤ C := by
  have p₁ := h₁.prob
  have p₂ := h₂.prob
  have hQ : (ν₁.prod ν₂) (atMost K ×ˢ atMost K)ᶜ = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_compl_null h₁.room),
      Measure.quasiMeasurePreserving_snd.ae (ae_mem_of_compl_null h₂.room)] with z a b h
    exact h ⟨a, b⟩
  have hS : (ν₁.prod ν₂).map (Prod.map shift shift) = ν₁.prod ν₂ :=
    ((⟨measurable_shift, h₁.kept⟩ : MeasurePreserving shift ν₁ ν₁).prod
      (⟨measurable_shift, h₂.kept⟩ : MeasurePreserving shift ν₂ ν₂)).map_eq
  obtain ⟨π, hπ, hπQ, hπS, hst, hle⟩ := (motion_pair K hp hq).exists_still
    ((isCompact_atMost K).prod (isCompact_atMost K)) (continuous_shift.prodMap continuous_shift)
    (fun t z _ f ↦ integral_shift_pairAfter K p q t z f) (ν₁.prod ν₂) hQ hS
  -- each row alone has its law at all times
  have m₁ : ∀ t, (((ν₁.prod ν₂).prod (law p q)).map (pairAfter K p q t)).map Prod.fst = ν₁ := by
    intro t
    have e : MeasurePreserving (Prod.map Prod.fst id) ((ν₁.prod ν₂).prod (law p q))
        (ν₁.prod (law p q)) :=
      (measurePreserving_fst (μ := ν₁) (ν := ν₂)).prod (MeasurePreserving.id (law p q))
    rw [Measure.map_map measurable_fst (measurable_pairAfter K p q t)]
    refine Eq.trans ?_ (h₁.stays t)
    rw [← e.map_eq, Measure.map_map (measurable_rowAfter K p q t) e.measurable]
    rfl
  have m₂ : ∀ t, (((ν₁.prod ν₂).prod (law p q)).map (pairAfter K p q t)).map Prod.snd = ν₂ := by
    intro t
    have e : MeasurePreserving (Prod.map Prod.snd id) ((ν₁.prod ν₂).prod (law p q))
        (ν₂.prod (law p q)) :=
      (measurePreserving_snd (μ := ν₁) (ν := ν₂)).prod (MeasurePreserving.id (law p q))
    rw [Measure.map_map measurable_snd (measurable_pairAfter K p q t)]
    refine Eq.trans ?_ (h₂.stays t)
    rw [← e.map_eq, Measure.map_map (measurable_rowAfter K p q t) e.measurable]
    rfl
  exact ⟨π, hπ, hπQ, hπS, hst, map_eq_of_forall hle continuous_fst m₁,
    map_eq_of_forall hle continuous_snd m₂, hle⟩

/-- If both rows have the density `ρ`, they are equal. -/
theorem ae_eq_of_even (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q)
    {π : Measure ((ℤ → ℕ) × (ℤ → ℕ))} [IsProbabilityMeasure π]
    (hQ : π (atMost K ×ˢ atMost K)ᶜ = 0) (hS : π.map (Prod.map shift shift) = π)
    (hst : ∀ t, (π.prod (law p q)).map (pairAfter K p q t) = π) (h1 : HasDensity ρ (π.map Prod.fst))
    (h2 : HasDensity ρ (π.map Prod.snd)) : ∀ᵐ z ∂π, z.1 = z.2 := by
  have hQ' := ae_mem_of_compl_null hQ
  refine ae_eq_of_ordered (ρ := ρ) hS
    (ae_ordered hp hq hpq hQ hS (balanced_of_kept hp hq hst)) (hQ'.mono fun _ hz ↦ hz.1)
    (hQ'.mono fun _ hz ↦ hz.2) fun ε hε ↦ ?_
  obtain ⟨k₁, g1⟩ := h1 ε hε
  obtain ⟨k₂, g2⟩ := h2 ε hε
  have hm : ∀ k : ℕ, Measurable fun x : ℤ → ℕ ↦ |∑ i ∈ Finset.range k, (x i : ℝ) - ρ * k| := by
    intro k
    have h3 := continuous_abs.measurable.comp (measurable_spread ρ (-1 + 1) k)
    have e : (fun x : ℤ → ℕ ↦ |∑ i ∈ Finset.range k, (x i : ℝ) - ρ * k|) =
        abs ∘ spread ρ (-1 + 1) k := funext fun x ↦ congrArg abs (spread_eq ρ k x).symm
    rw [e]
    exact h3
  refine ⟨max 1 (max k₁ k₂), le_max_left _ _, ?_, ?_⟩
  · have h3 := g1 _ ((le_max_left k₁ k₂).trans (le_max_right 1 _))
    rwa [integral_map measurable_fst.aemeasurable (hm _).aestronglyMeasurable] at h3
  · have h3 := g2 _ ((le_max_right k₁ k₂).trans (le_max_right 1 _))
    rwa [integral_map measurable_snd.aemeasurable (hm _).aestronglyMeasurable] at h3

/-- **For every density there is only one law that stays.** -/
theorem Still.eq (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) (h₁ : Still K p q ν₁)
    (h₂ : Still K p q ν₂) (e₁ : HasDensity ρ ν₁) (e₂ : HasDensity ρ ν₂) : ν₁ = ν₂ := by
  obtain ⟨π, hπ, hQ, hS, hst, m₁, m₂, -⟩ := exists_coupling hp hq h₁ h₂
  have h := ae_eq_of_even hp hq hpq hQ hS hst (by rwa [m₁]) (by rwa [m₂])
  rw [← m₁, ← m₂]
  exact Measure.map_congr h

/-! ### Ergodicity and density -/

/-- **Two independent starts become equal at any finite number of places.** -/
theorem Still.meet (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) (h : Still K p q ν)
    (he : HasDensity ρ ν) (F : Finset ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ≥0, ((ν.prod ν).prod (law p q)).real
      {z | ∃ i ∈ F, rowAfter K p q t (z.1.1, z.2) i ≠ rowAfter K p q t (z.1.2, z.2) i} ≤ ε := by
  have hν := h.prob
  obtain ⟨π, hπ, hQ, hS, hst, m₁, m₂, hle⟩ := exists_coupling hp hq h h
  have heq := ae_eq_of_even hp hq hpq hQ hS hst (by rwa [m₁]) (by rwa [m₂])
  by_contra hc
  rw [not_exists] at hc
  let D : Set ((ℤ → ℕ) × (ℤ → ℕ)) := {z | ∃ i ∈ F, z.1 i ≠ z.2 i}
  have hD : MeasurableSet D := by
    have e : D = ⋃ i ∈ F, {z : (ℤ → ℕ) × (ℤ → ℕ) | z.1 i = z.2 i}ᶜ := by
      ext z
      simp only [D, mem_setOf_eq, mem_iUnion, mem_compl_iff, exists_prop, ne_eq]
    rw [e]
    exact Finset.measurableSet_biUnion F fun i _ ↦
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd)).compl
  have hL : Local F (D.indicator (1 : (ℤ → ℕ) × (ℤ → ℕ) → ℝ)) := by
    intro z z' hz
    have e : z ∈ D ↔ z' ∈ D := by
      refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
      rw [(hz i hi).1, (hz i hi).2]
    by_cases hzD : z ∈ D
    · rw [indicator_of_mem hzD, indicator_of_mem (e.1 hzD), Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem hzD, indicator_of_notMem fun h' ↦ hzD (e.2 h')]
  have hb : ∀ z, |-D.indicator (1 : (ℤ → ℕ) × (ℤ → ℕ) → ℝ) z| ≤ 1 := by
    intro z
    rw [abs_neg]
    by_cases hzD : z ∈ D
    · rw [indicator_of_mem hzD, Pi.one_apply, abs_one]
    · rw [indicator_of_notMem hzD, abs_zero]
      exact zero_le_one
  let f : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ -D.indicator (1 : (ℤ → ℕ) × (ℤ → ℕ) → ℝ) z) hL.continuous.neg 1 hb
  have hf : ∀ m : Measure ((ℤ → ℕ) × (ℤ → ℕ)), ∫ z, f z ∂m = -m.real D := by
    intro m
    have h1 : ∫ z, f z ∂m = ∫ z, -D.indicator (1 : (ℤ → ℕ) × (ℤ → ℕ) → ℝ) z ∂m := rfl
    rw [h1, integral_neg, integral_indicator_one hD]
  have h1 : ∫ z, f z ∂π ≤ -ε := by
    refine hle f _ fun t ↦ ?_
    have h2 := (not_le.1 (hc t)).le
    have h3 : (((ν.prod ν).prod (law p q)).map (pairAfter K p q t)).real D =
        ((ν.prod ν).prod (law p q)).real
        {z | ∃ i ∈ F, rowAfter K p q t (z.1.1, z.2) i ≠ rowAfter K p q t (z.1.2, z.2) i} := by
      rw [measureReal_def, Measure.map_apply (measurable_pairAfter K p q t) hD]
      rfl
    rw [hf, h3]
    exact neg_le_neg h2
  have h2 : π.real D = 0 := by
    have h3 : π D = 0 := measure_eq_zero_iff_ae_notMem.2 (heq.mono fun z hz h' ↦ by
      obtain ⟨i, -, hi⟩ := h'
      exact hi (congrFun hz i))
    rw [measureReal_def, h3, ENNReal.toReal_zero]
  rw [hf, h2] at h1
  linarith

/-- **The law that stays is ergodic under the shift.** -/
theorem Still.ergodic (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) (h : Still K p q ν)
    (he : HasDensity ρ ν) : Ergodic shift ν :=
  have := h.prob
  ergodic_of_far_of_meet (measurable_rowAfter K p q) h.room h.kept h.stays (far K p q)
    (h.meet hp hq hpq he)

theorem Still.abs_apply_le (h : Still K p q ν) (i : ℤ) : ∀ᵐ x ∂ν, |(x i : ℝ)| ≤ K :=
  (ae_mem_of_compl_null h.room).mono fun x hx ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 (hx i)

theorem Still.integrable_apply (h : Still K p q ν) (i : ℤ) :
    Integrable (fun x : ℤ → ℕ ↦ (x i : ℝ)) ν :=
  have := h.prob
  integrable_of_abs_le (measurable_entry i).aestronglyMeasurable (h.abs_apply_le i)

/-- The mean number of particles is the same at all places. -/
theorem Still.integral_apply (h : Still K p q ν) (i : ℤ) :
    ∫ x, (x i : ℝ) ∂ν = ∫ x, (x 0 : ℝ) ∂ν := by
  have h1 : ∀ i : ℤ, ∫ x, (x (i + 1) : ℝ) ∂ν = ∫ x, (x i : ℝ) ∂ν := by
    intro i
    have h2 := integral_map (μ := ν) measurable_shift.aemeasurable
      (f := fun x : ℤ → ℕ ↦ (x i : ℝ)) (measurable_entry i).aestronglyMeasurable
    rw [h.kept] at h2
    exact h2.symm
  refine Int.induction_on i rfl (fun i ih ↦ (h1 i).trans ih) fun i ih ↦ ?_
  have h2 := h1 (-(i : ℤ) - 1)
  rw [sub_add_cancel] at h2
  exact h2.symm.trans ih

/-- The mean number of particles at a place is the density. -/
theorem Still.integral_eq (h : Still K p q ν) (he : HasDensity ρ ν) : ∫ x, (x 0 : ℝ) ∂ν = ρ := by
  have hp := h.prob
  have hi := h.integrable_apply
  refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  obtain ⟨k₀, hk⟩ := he ε hε
  have hk0 : (0 : ℝ) < ((k₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k₀)
  have h3 := hk (k₀ + 1) (Nat.le_succ k₀)
  have i1 : Integrable (fun x : ℤ → ℕ ↦ ∑ i ∈ Finset.range (k₀ + 1), (x i : ℝ)) ν :=
    integrable_finsetSum _ fun i _ ↦ hi i
  have e1 : ∫ x : ℤ → ℕ, ∑ i ∈ Finset.range (k₀ + 1), (x i : ℝ) ∂ν =
      (k₀ + 1 : ℕ) * ∫ x, (x 0 : ℝ) ∂ν := by
    have e2 : ∀ i ∈ Finset.range (k₀ + 1), ∫ x : ℤ → ℕ, (x (i : ℤ) : ℝ) ∂ν = ∫ x, (x 0 : ℝ) ∂ν :=
      fun i _ ↦ h.integral_apply i
    rw [integral_finsetSum _ fun (i : ℕ) _ ↦ hi i, Finset.sum_congr rfl e2, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have h4 : ∫ x, (∑ i ∈ Finset.range (k₀ + 1), (x i : ℝ) - ρ * (k₀ + 1 : ℕ)) ∂ν =
      (∫ x, (x 0 : ℝ) ∂ν - ρ) * (k₀ + 1 : ℕ) := by
    rw [integral_sub i1 (integrable_const _), e1, integral_const, probReal_univ, one_smul]
    ring
  have h5 := (abs_integral_le_integral_abs (μ := ν)
    (f := fun x : ℤ → ℕ ↦ ∑ i ∈ Finset.range (k₀ + 1), (x i : ℝ) - ρ * (k₀ + 1 : ℕ))).trans h3
  rw [h4, abs_mul, abs_of_pos hk0] at h5
  exact le_of_mul_le_mul_right h5 hk0

end GroupApproximation.KExclusion.Equilibrium.TwoWay
