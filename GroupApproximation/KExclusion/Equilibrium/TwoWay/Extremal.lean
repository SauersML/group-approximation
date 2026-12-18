import GroupApproximation.KExclusion.Equilibrium.Extremal
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Unique

/-!
# Extremal laws that stay have a density, with jumps in both directions

Particles jump to the right with the rate `p` and to the left with the rate `q`, and there are at
most `K` at a place.  A law of a row that the motion and the shift keep, and that is no mixture of
two other such laws, is one of the laws found in `TwoWay/Unique` (`Still.exists_hasDensity`).

The proof is that of `KExclusion/Equilibrium/Extremal`, where all particles move in one direction.
Take a law of pairs that stays, whose marginals are the given law and the law with the same mean
from `TwoWay/Unique`.  Its rows are ordered, and the motion keeps their order (`rowAfter_mono`).
So the law of the pair given the order stays, too.  Its marginals are the same as before, since the
first law is extremal and the second one is ergodic.  Two ordered rows with the same means are
equal.

For a larger class of processes, that the extremal laws are ergodic and that there is at most one
for each density is due to C. Bahadoran, H. Guiol, K. Ravishankar and E. Saada (arXiv:1701.07994,
Proposition 2.1), who follow T. M. Liggett (Ann. Probab. 4 (1976), 339-356).
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

variable {K : ℕ} {p q : ℝ} {ν : Measure (ℤ → ℕ)} {π : Measure ((ℤ → ℕ) × (ℤ → ℕ))}
  {A : Set ((ℤ → ℕ) × (ℤ → ℕ))}

/-- The shift and the motion with the same clocks keep the law `π` of a pair of rows. -/
structure StillPair (K : ℕ) (p q : ℝ) (π : Measure ((ℤ → ℕ) × (ℤ → ℕ))) : Prop where
  prob : IsProbabilityMeasure π
  room : π (atMost K ×ˢ atMost K)ᶜ = 0
  kept : π.map (Prod.map shift shift) = π
  stays : ∀ t, (π.prod (law p q)).map (pairAfter K p q t) = π

/-- The first row alone stays. -/
theorem StillPair.fst (h : StillPair K p q π) : Still K p q (π.map Prod.fst) := by
  have hp := h.prob
  have hq : IsProbabilityMeasure (π.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  refine ⟨hq, ?_, ?_, fun t ↦ ?_⟩
  · rw [Measure.map_apply measurable_fst (measurableSet_atMost K).compl]
    refine measure_mono_null ?_ h.room
    intro z hz hz'
    exact absurd hz'.1 hz
  · have e : shift ∘ (Prod.fst : (ℤ → ℕ) × (ℤ → ℕ) → ℤ → ℕ) =
        Prod.fst ∘ Prod.map shift shift := rfl
    rw [Measure.map_map measurable_shift measurable_fst, e,
      ← Measure.map_map measurable_fst (measurable_shift.prodMap measurable_shift), h.kept]
  · have e : MeasurePreserving (Prod.map Prod.fst id) (π.prod (law p q))
        ((π.map Prod.fst).prod (law p q)) :=
      (⟨measurable_fst, rfl⟩ : MeasurePreserving Prod.fst π (π.map Prod.fst)).prod
        (MeasurePreserving.id (law p q))
    have e2 : rowAfter K p q t ∘ Prod.map Prod.fst id = Prod.fst ∘ pairAfter K p q t := rfl
    rw [← e.map_eq, Measure.map_map (measurable_rowAfter K p q t) e.measurable, e2,
      ← Measure.map_map measurable_fst (measurable_pairAfter K p q t), h.stays t]

/-- The second row alone stays. -/
theorem StillPair.snd (h : StillPair K p q π) : Still K p q (π.map Prod.snd) := by
  have hp := h.prob
  have hq : IsProbabilityMeasure (π.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  refine ⟨hq, ?_, ?_, fun t ↦ ?_⟩
  · rw [Measure.map_apply measurable_snd (measurableSet_atMost K).compl]
    refine measure_mono_null ?_ h.room
    intro z hz hz'
    exact absurd hz'.2 hz
  · have e : shift ∘ (Prod.snd : (ℤ → ℕ) × (ℤ → ℕ) → ℤ → ℕ) =
        Prod.snd ∘ Prod.map shift shift := rfl
    rw [Measure.map_map measurable_shift measurable_snd, e,
      ← Measure.map_map measurable_snd (measurable_shift.prodMap measurable_shift), h.kept]
  · have e : MeasurePreserving (Prod.map Prod.snd id) (π.prod (law p q))
        ((π.map Prod.snd).prod (law p q)) :=
      (⟨measurable_snd, rfl⟩ : MeasurePreserving Prod.snd π (π.map Prod.snd)).prod
        (MeasurePreserving.id (law p q))
    have e2 : rowAfter K p q t ∘ Prod.map Prod.snd id = Prod.snd ∘ pairAfter K p q t := rfl
    rw [← e.map_eq, Measure.map_map (measurable_rowAfter K p q t) e.measurable, e2,
      ← Measure.map_map measurable_snd (measurable_pairAfter K p q t), h.stays t]

/-- `A` does not change under the shift, and up to probability zero not under the motion. -/
structure Kept (K : ℕ) (p q : ℝ) (π : Measure ((ℤ → ℕ) × (ℤ → ℕ))) (A : Set ((ℤ → ℕ) × (ℤ → ℕ))) :
    Prop where
  measurable : MeasurableSet A
  shifted : Prod.map shift shift ⁻¹' A = A
  motion : ∀ t, (A ×ˢ univ : Set (((ℤ → ℕ) × (ℤ → ℕ)) × Readings)) =ᵐ[π.prod (law p q)]
    pairAfter K p q t ⁻¹' A

/-- If the motion does not leave `A`, then it does not enter `A` either, since `A` has the same
probability at all times. -/
theorem StillPair.kept_of_forall (h : StillPair K p q π) (hA : MeasurableSet A)
    (hS : Prod.map shift shift ⁻¹' A = A) (hm : ∀ t, ∀ z ∈ A, ∀ ω, pairAfter K p q t (z, ω) ∈ A) :
    Kept K p q π A := by
  have hp := h.prob
  refine ⟨hA, hS, fun t ↦ ae_eq_of_subset_of_measure_ge (fun w hw ↦ hm t w.1 hw.1 w.2) ?_
    (hA.prod MeasurableSet.univ).nullMeasurableSet (measure_ne_top _ _)⟩
  rw [← Measure.map_apply (measurable_pairAfter K p q t) hA, h.stays t, Measure.prod_prod,
    measure_univ, mul_one]

theorem Kept.compl (h : Kept K p q π A) : Kept K p q π Aᶜ := by
  refine ⟨h.measurable.compl, ?_, fun t ↦ ?_⟩
  · rw [preimage_compl, h.shifted]
  · have e : (Aᶜ ×ˢ univ : Set (((ℤ → ℕ) × (ℤ → ℕ)) × Readings)) = (A ×ˢ univ)ᶜ := by
      ext p
      simp only [mem_prod, mem_univ, and_true, mem_compl_iff]
    rw [e, preimage_compl]
    exact (h.motion t).compl

/-- **The law given such an event stays.** -/
theorem StillPair.part (h : StillPair K p q π) (hA : Kept K p q π A) (h0 : π A ≠ 0) :
    StillPair K p q (lawGiven π A) := by
  have hp := h.prob
  have hSm : Measurable (Prod.map shift shift : (ℤ → ℕ) × (ℤ → ℕ) → (ℤ → ℕ) × (ℤ → ℕ)) :=
    measurable_shift.prodMap measurable_shift
  refine ⟨⟨?_⟩, lawGiven_null (Measure.absolutelyContinuous_of_le Measure.restrict_le_self h.room),
    ?_, fun t ↦ ?_⟩
  · rw [lawGiven, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
  · have h1 := Measure.restrict_map (μ := π) hSm hA.measurable
    rw [h.kept, hA.shifted] at h1
    rw [lawGiven, Measure.map_smul, ← h1]
  · rw [lawGiven, Measure.prod_smul_left, Measure.map_smul, Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_congr_set (hA.motion t),
      ← Measure.restrict_map (measurable_pairAfter K p q t) hA.measurable, h.stays t]

/-- An extremal first marginal is the first marginal given `A`, too. -/
theorem StillPair.map_fst_lawGiven (h : StillPair K p q π)
    (hext : ∀ μ₁ μ₂, Still K p q μ₁ → Still K p q μ₂ →
      π.map Prod.fst ∈ openSegment ℝ≥0∞ μ₁ μ₂ → μ₁ = π.map Prod.fst)
    (hA : Kept K p q π A) (h0 : π A ≠ 0) : (lawGiven π A).map Prod.fst = π.map Prod.fst := by
  have hp := h.prob
  by_cases h1 : π Aᶜ = 0
  · have h2 : π.restrict A = π := Measure.restrict_eq_self_of_ae_mem (ae_mem_of_compl_null h1)
    have h3 : π A = 1 := (prob_compl_eq_zero_iff hA.measurable).1 h1
    rw [lawGiven, h2, h3, inv_one, one_smul]
  · refine hext _ ((lawGiven π Aᶜ).map Prod.fst) (h.part hA h0).fst (h.part hA.compl h1).fst
      ⟨π A, π Aᶜ, pos_iff_ne_zero.2 h0, pos_iff_ne_zero.2 h1, prob_add_prob_compl hA.measurable,
        ?_⟩
    rw [← Measure.map_smul, ← Measure.map_smul, smul_lawGiven h0, smul_lawGiven h1,
      ← Measure.map_add _ _ measurable_fst, Measure.restrict_add_restrict_compl hA.measurable]

/-- An ergodic second marginal is the second marginal given `A`, too. -/
theorem StillPair.map_snd_lawGiven (h : StillPair K p q π) (he : Ergodic shift (π.map Prod.snd))
    (hA : Kept K p q π A) (h0 : π A ≠ 0) : (lawGiven π A).map Prod.snd = π.map Prod.snd := by
  have h1 := (h.part hA h0).snd
  have hp := h1.prob
  have hq := h.snd.prob
  have h2 : lawGiven π A ≪ π := fun s hs ↦
    lawGiven_null (Measure.absolutelyContinuous_of_le Measure.restrict_le_self hs)
  exact he.eq_of_absolutelyContinuous ⟨measurable_shift, h1.kept⟩ (h2.map measurable_snd)

/-- If the rows are ordered on such an event of positive probability, the marginals are equal. -/
theorem StillPair.marginals_eq (h : StillPair K p q π)
    (hext : ∀ μ₁ μ₂, Still K p q μ₁ → Still K p q μ₂ →
      π.map Prod.fst ∈ openSegment ℝ≥0∞ μ₁ μ₂ → μ₁ = π.map Prod.fst)
    (he : Ergodic shift (π.map Prod.snd))
    (hmean : ∫ x, (x 0 : ℝ) ∂π.map Prod.fst = ∫ x, (x 0 : ℝ) ∂π.map Prod.snd)
    (hA : Kept K p q π A) (h0 : π A ≠ 0)
    (hord : (∀ z ∈ A, z.1 ≤ z.2) ∨ ∀ z ∈ A, z.2 ≤ z.1) : π.map Prod.fst = π.map Prod.snd := by
  have e1 := h.map_fst_lawGiven hext hA h0
  have e2 := h.map_snd_lawGiven he hA h0
  have hP := h.part hA h0
  have hmem : ∀ᵐ z ∂lawGiven π A, z ∈ A := by
    refine ae_mem_of_compl_null (lawGiven_null ?_)
    rw [Measure.restrict_apply hA.measurable.compl, compl_inter_self, measure_empty]
  have i1 : ∀ j : ℤ, Integrable (fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ (z.1 j : ℝ)) (lawGiven π A) :=
    fun j ↦ (hP.fst.integrable_apply j).comp_measurable measurable_fst
  have i2 : ∀ j : ℤ, Integrable (fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ (z.2 j : ℝ)) (lawGiven π A) :=
    fun j ↦ (hP.snd.integrable_apply j).comp_measurable measurable_snd
  -- the means are the same at all places
  have h1 : ∀ j : ℤ, ∫ z, (z.1 j : ℝ) ∂lawGiven π A = ∫ z, (z.2 j : ℝ) ∂lawGiven π A := by
    intro j
    have a1 : ∫ x, (x j : ℝ) ∂(lawGiven π A).map Prod.fst = ∫ z, (z.1 j : ℝ) ∂lawGiven π A :=
      integral_map measurable_fst.aemeasurable (measurable_entry j).aestronglyMeasurable
    have a2 : ∫ x, (x j : ℝ) ∂(lawGiven π A).map Prod.snd = ∫ z, (z.2 j : ℝ) ∂lawGiven π A :=
      integral_map measurable_snd.aemeasurable (measurable_entry j).aestronglyMeasurable
    rw [← a1, ← a2, e1, e2, h.fst.integral_apply j, h.snd.integral_apply j, hmean]
  have h2 : ∀ᵐ z ∂lawGiven π A, ∀ j, z.1 j = z.2 j := by
    rw [ae_all_iff]
    intro j
    have h3 : (fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ (z.1 j : ℝ)) =ᵐ[lawGiven π A]
        fun z ↦ (z.2 j : ℝ) := by
      rcases hord with ho | ho
      · exact (integral_eq_iff_of_ae_le (i1 j) (i2 j)
          (hmem.mono fun z hz ↦ Nat.cast_le.2 (ho z hz j))).1 (h1 j)
      · exact ((integral_eq_iff_of_ae_le (i2 j) (i1 j)
          (hmem.mono fun z hz ↦ Nat.cast_le.2 (ho z hz j))).1 (h1 j).symm).symm
    exact h3.mono fun z hz ↦ Nat.cast_injective hz
  rw [← e1, ← e2]
  exact Measure.map_congr (h2.mono fun z hz ↦ funext hz)

/-! ### Extremal laws -/

theorem StillPair.kept_le (h : StillPair K p q π) :
    Kept K p q π {z : (ℤ → ℕ) × (ℤ → ℕ) | z.1 ≤ z.2} := by
  refine h.kept_of_forall ?_ ?_ fun t z hz ω ↦ rowAfter_mono hz t ω
  · have e : {z : (ℤ → ℕ) × (ℤ → ℕ) | z.1 ≤ z.2} = ⋂ j, {z | z.1 j ≤ z.2 j} :=
      Set.ext fun z ↦ ⟨fun h ↦ mem_iInter.2 fun j ↦ h j, fun h j ↦ mem_iInter.1 h j⟩
    rw [e]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      ((measurable_pi_apply j).comp measurable_fst) ((measurable_pi_apply j).comp measurable_snd)
  · refine Set.ext fun z ↦ ⟨fun h j ↦ ?_, fun h j ↦ h (j + 1)⟩
    have h1 : z.1 (j - 1 + 1) ≤ z.2 (j - 1 + 1) := h (j - 1)
    rwa [sub_add_cancel] at h1

theorem StillPair.kept_ge (h : StillPair K p q π) :
    Kept K p q π {z : (ℤ → ℕ) × (ℤ → ℕ) | z.2 ≤ z.1} := by
  refine h.kept_of_forall ?_ ?_ fun t z hz ω ↦ rowAfter_mono hz t ω
  · have e : {z : (ℤ → ℕ) × (ℤ → ℕ) | z.2 ≤ z.1} = ⋂ j, {z | z.2 j ≤ z.1 j} :=
      Set.ext fun z ↦ ⟨fun h ↦ mem_iInter.2 fun j ↦ h j, fun h j ↦ mem_iInter.1 h j⟩
    rw [e]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      ((measurable_pi_apply j).comp measurable_snd) ((measurable_pi_apply j).comp measurable_fst)
  · refine Set.ext fun z ↦ ⟨fun h j ↦ ?_, fun h j ↦ h (j + 1)⟩
    have h1 : z.2 (j - 1 + 1) ≤ z.1 (j - 1 + 1) := h (j - 1)
    rwa [sub_add_cancel] at h1

/-- **An extremal law that stays has a density.** -/
theorem Still.exists_hasDensity (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q)
    (h : Still K p q ν)
    (hext : ∀ μ₁ μ₂, Still K p q μ₁ → Still K p q μ₂ → ν ∈ openSegment ℝ≥0∞ μ₁ μ₂ → μ₁ = ν) :
    ∃ ρ ∈ Icc (0 : ℝ) K, HasDensity ρ ν := by
  have hν := h.prob
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ∫ x, (x 0 : ℝ) ∂ν := ⟨_, rfl⟩
  have h0 : 0 ≤ ρ := by
    rw [hρ]
    exact integral_nonneg fun x ↦ Nat.cast_nonneg _
  have hK : ρ ≤ K := by
    rw [hρ]
    exact (le_abs_self _).trans (abs_integral_le_of_ae (h.abs_apply_le 0))
  obtain ⟨ν', h', hd⟩ := exists_still_even hp hq h0 hK
  obtain ⟨π, hπ, hQ, hS, hst, m₁, m₂, -⟩ := exists_coupling hp hq h h'
  have hP : StillPair K p q π := ⟨hπ, hQ, hS, hst⟩
  have hmean : ∫ x, (x 0 : ℝ) ∂π.map Prod.fst = ∫ x, (x 0 : ℝ) ∂π.map Prod.snd := by
    rw [m₁, m₂, h'.integral_eq hd, hρ]
  have hext' : ∀ μ₁ μ₂, Still K p q μ₁ → Still K p q μ₂ →
      π.map Prod.fst ∈ openSegment ℝ≥0∞ μ₁ μ₂ → μ₁ = π.map Prod.fst := by
    rw [m₁]
    exact hext
  have he : Ergodic shift (π.map Prod.snd) := by
    rw [m₂]
    exact h'.ergodic hp hq hpq hd
  have key : π.map Prod.fst = π.map Prod.snd := by
    by_cases hA : π {z | z.1 ≤ z.2} = 0
    · refine hP.marginals_eq hext' he hmean hP.kept_ge (fun hB ↦ ?_) (Or.inr fun _ hz ↦ hz)
      have h1 : ∀ᵐ z ∂π, False := by
        filter_upwards [ae_ordered hp hq hpq hQ hS (balanced_of_kept hp hq hst),
          measure_eq_zero_iff_ae_notMem.1 hA,
          measure_eq_zero_iff_ae_notMem.1 hB] with z a b c
        exact a.elim b c
      exact h1.exists.elim fun _ h2 ↦ h2
    · exact hP.marginals_eq hext' he hmean hP.kept_le hA (Or.inl fun _ hz ↦ hz)
  refine ⟨ρ, ⟨h0, hK⟩, ?_⟩
  rw [← m₁, key, m₂]
  exact hd

end GroupApproximation.KExclusion.Equilibrium.TwoWay
