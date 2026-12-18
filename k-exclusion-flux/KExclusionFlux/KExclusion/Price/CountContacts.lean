/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Recount
public import KExclusionFlux.KExclusion.Price.Cut
public import KExclusionFlux.KExclusion.Price.Later
public import KExclusionFlux.KExclusion.Price.Monge

/-!
# Last contacts are few

`NearlyLast` compares the probability of a contact at one time, at one place and for one handicap
with that of a last contact.  Here all times, places and handicaps are added up.  The result is
`FewContacts` (`NearlyLast.fewContacts`).

*Why last contacts are few.*  Fix a reading of the clocks, a handicap and an allowance `j`.  Look at
the times `k` that are contacts and after which there is no contact from `k + R` on.  All of them
lie within `R` of the last one, so there are at most `R` (`card_lastWith_le`).  And at a contact the
handicap lies in an interval of the length `2 * j + K` around the difference of the two least prices
(`Contact.mem_Icc`).  So the integral over all handicaps of the mean number of such times is at most
`R * (2 * j + K)` (`sum_lintegral_lastWith_le`).

*Places and handicaps.*  For each handicap there is at most one border, so the probabilities for the
places `z` add up to at most one probability (`tsum_border_le`).  There is no border unless the
handicap lies in an interval of the length `K * l` (`IsBorder.mem_Ioc`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {K p : ℝ} {l : ℤ}

/-! ### Sets that cover no point often -/

/-- If every point lies in at most `R` of the first `n` sets, then the sum of their measures is at
most `R` times the measure of any set that contains them. -/
theorem sum_measure_le_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {n R : ℕ}
    {U : ℕ → Set X} {V : Set X} (hU : ∀ k, MeasurableSet (U k)) (hV : MeasurableSet V)
    (hUV : ∀ k < n, U k ⊆ V)
    (h : ∀ (x : X) (s : Finset ℕ), (∀ k ∈ s, k < n ∧ x ∈ U k) → s.card ≤ R) :
    ∑ k ∈ Finset.range n, μ (U k) ≤ R * μ V := by
  classical
  have h1 : ∀ x, ∑ k ∈ Finset.range n, (U k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤
      V.indicator (fun _ ↦ (R : ℝ≥0∞)) x := by
    intro x
    have h2 : ∑ k ∈ Finset.range n, (U k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
        (((Finset.range n).filter fun k ↦ x ∈ U k).card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h3 : x ∈ U k
      · rw [Set.indicator_of_mem h3, if_pos h3, Nat.cast_one]
      · rw [Set.indicator_of_notMem h3, if_neg h3, Nat.cast_zero]
    have h4 : ∀ k ∈ ((Finset.range n).filter fun k ↦ x ∈ U k), k < n ∧ x ∈ U k := fun k hk ↦
      ⟨Finset.mem_range.1 (Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2⟩
    rw [h2]
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      exact Nat.cast_le.2 (h x _ h4)
    · have h5 : ((Finset.range n).filter fun k ↦ x ∈ U k) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun k hk ↦ hx (hUV k (h4 k hk).1 (h4 k hk).2)
      rw [Set.indicator_of_notMem hx, h5, Finset.card_empty, Nat.cast_zero]
  calc ∑ k ∈ Finset.range n, μ (U k)
      = ∑ k ∈ Finset.range n, ∫⁻ x, (U k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [lintegral_indicator_const (hU k), one_mul]
    _ = ∫⁻ x, ∑ k ∈ Finset.range n, (U k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ :=
        (lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hU k)).symm
    _ ≤ ∫⁻ x, V.indicator (fun _ ↦ (R : ℝ≥0∞)) x ∂μ := lintegral_mono h1
    _ = R * μ V := lintegral_indicator_const hV _

/-- The handicaps in an interval that moves with the reading of the clocks. -/
theorem measurableSet_strip {X : Blocks → ℝ} (hX : Measurable X) (r s : ℝ) :
    MeasurableSet {q : Blocks × ℝ | q.2 ∈ Set.Icc (X q.1 - r) (X q.1 + s)} :=
  (measurableSet_le ((hX.comp measurable_fst).sub measurable_const) measurable_snd).inter
    (measurableSet_le measurable_snd ((hX.comp measurable_fst).add measurable_const))

theorem prod_strip {X : Blocks → ℝ} (hX : Measurable X) (r s : ℝ) :
    (blockLaw.prod (volume : Measure ℝ))
      {q : Blocks × ℝ | q.2 ∈ Set.Icc (X q.1 - r) (X q.1 + s)} = ENNReal.ofReal (r + s) := by
  have h1 : ∀ ω, (volume : Measure ℝ)
      (Prod.mk ω ⁻¹' {q : Blocks × ℝ | q.2 ∈ Set.Icc (X q.1 - r) (X q.1 + s)}) =
        ENNReal.ofReal (r + s) := by
    intro ω
    have h2 : Prod.mk ω ⁻¹' {q : Blocks × ℝ | q.2 ∈ Set.Icc (X q.1 - r) (X q.1 + s)} =
        Set.Icc (X ω - r) (X ω + s) := rfl
    have h3 : X ω + s - (X ω - r) = r + s := by ring
    rw [h2, Real.volume_Icc, h3]
  refine (Measure.prod_apply (measurableSet_strip hX r s)).trans ((lintegral_congr h1).trans ?_)
  rw [lintegral_const, measure_univ, mul_one]

/-! ### Last contacts with one allowance -/

/-- The time `k` is a contact with the allowance `j`, and no time from `k + R` on and before `T₀` is
one. -/
def LastWith (K p : ℝ) (ω : Blocks) (l : ℤ) (c : ℝ) (N T₀ R : ℕ) (j : ℝ) (k : ℕ) : Prop :=
  Contact K p ω l c N j k ∧ ∀ k', k + R ≤ k' → k' < T₀ → ¬ Contact K p ω l c N j k'

theorem measurableSet_contact (K p : ℝ) (l : ℤ) (N : ℕ) (h : ℝ) (k : ℕ) :
    MeasurableSet {q : Blocks × ℝ | Contact K p q.1 l q.2 N h k} := by
  have h1 : MeasurableSet (⋃ z : ℤ, {q : Blocks × ℝ | IsBorder K p q.1 l q.2 k z} ∩
      {q : Blocks × ℝ | price (K - p) p Set.univ q.1 0 k 0 z + flat K p q.1 k (N - k) z ≤
        min (flat K p q.1 0 N 0) (flat K p q.1 0 N l + q.2) + h}) :=
    MeasurableSet.iUnion fun z ↦ (measurableSet_isBorder K p l k z).inter
      (measurableSet_le ((measurable_price_fst _ _ _ _ _ _).add (measurable_flat_fst _ _ _ _ _))
        (measurable_least_fst K p l N h))
  convert h1 using 1
  ext q
  exact ⟨fun h2 ↦ Set.mem_iUnion.2 h2, fun h2 ↦ Set.mem_iUnion.1 h2⟩

theorem measurableSet_lastWith (K p : ℝ) (l : ℤ) (N T₀ R : ℕ) (j : ℝ) (k : ℕ) :
    MeasurableSet {q : Blocks × ℝ | LastWith K p q.1 l q.2 N T₀ R j k} := by
  have h1 : MeasurableSet ({q : Blocks × ℝ | Contact K p q.1 l q.2 N j k} ∩
      ⋂ k' : ℕ, ⋂ _ : k + R ≤ k', ⋂ _ : k' < T₀,
        {q : Blocks × ℝ | Contact K p q.1 l q.2 N j k'}ᶜ) :=
    (measurableSet_contact K p l N j k).inter (MeasurableSet.iInter fun k' ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_contact K p l N j k').compl)
  convert h1 using 1
  ext q
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h2, Set.mem_iInter.2 fun k' ↦ Set.mem_iInter.2 fun h4 ↦ Set.mem_iInter.2 fun h5 ↦
      h3 k' h4 h5⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h2, fun k' h4 h5 ↦
      Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 h3 k') h4) h5⟩

/-- **Last contacts are few:** all of them lie within `R` of the last one. -/
theorem card_lastWith_le {ω : Blocks} {c j : ℝ} {N T₀ R : ℕ} {s : Finset ℕ}
    (hs : ∀ k ∈ s, k < T₀ ∧ LastWith K p ω l c N T₀ R j k) : s.card ≤ R := by
  rcases s.eq_empty_or_nonempty with h0 | h0
  · rw [h0, Finset.card_empty]
    exact Nat.zero_le R
  · obtain ⟨m, hm, hmax⟩ : ∃ m ∈ s, ∀ k ∈ s, k ≤ m :=
      ⟨s.max' h0, s.max'_mem h0, fun k hk ↦ s.le_max' k hk⟩
    have h1 : s ⊆ Finset.Ico (m + 1 - R) (m + 1) := by
      intro k hk
      have h2 := hmax k hk
      have h3 : m < k + R := by
        by_contra h4
        exact (hs k hk).2.2 m (not_lt.1 h4) (hs m hm).1 (hs m hm).2.1
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Ico] at h2
    omega

/-- **Last contacts with one allowance, for all times and handicaps together.** -/
theorem sum_lintegral_lastWith_le (hp : 0 < p) (hpK : p < K) {N T₀ : ℕ} (hT : T₀ ≤ N) (R : ℕ)
    (j : ℝ) : ∑ k ∈ Finset.range T₀, ∫⁻ c : ℝ, blockLaw {ω | LastWith K p ω l c N T₀ R j k} ≤
      R * ENNReal.ofReal (2 * j + K) := by
  obtain ⟨X, hX⟩ : ∃ X : Blocks → ℝ, X = fun ω ↦ flat K p ω 0 N 0 - flat K p ω 0 N l := ⟨_, rfl⟩
  have hXm : Measurable X := by
    rw [hX]
    exact (measurable_flat K p 0 N 0).sub (measurable_flat K p 0 N l)
  have h1 : ∀ k, ∫⁻ c : ℝ, blockLaw {ω | LastWith K p ω l c N T₀ R j k} =
      (blockLaw.prod (volume : Measure ℝ))
        {q : Blocks × ℝ | LastWith K p q.1 l q.2 N T₀ R j k} := fun k ↦
    (Measure.prod_apply_symm (measurableSet_lastWith K p l N T₀ R j k)).symm
  have h2 : ∀ k < T₀, {q : Blocks × ℝ | LastWith K p q.1 l q.2 N T₀ R j k} ⊆
      {q : Blocks × ℝ | q.2 ∈ Set.Icc (X q.1 - j) (X q.1 + (j + K))} := by
    rintro k hk q ⟨h3, -⟩
    have h4 := h3.mem_Icc hp hpK (hk.le.trans hT)
    have h5 : X q.1 = flat K p q.1 0 N 0 - flat K p q.1 0 N l := by rw [hX]
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have h3 : j + (j + K) = 2 * j + K := by ring
  refine (Finset.sum_congr rfl fun k _ ↦ h1 k).trans_le ?_
  rw [← h3, ← prod_strip hXm j (j + K)]
  exact sum_measure_le_mul (fun k ↦ measurableSet_lastWith K p l N T₀ R j k)
    (measurableSet_strip hXm j (j + K)) h2 fun _ _ hs ↦ card_lastWith_le hs

/-! ### All places together -/

/-- **Different places of the border exclude each other.** -/
theorem tsum_border_le (hp : 0 < p) (hpK : p < K) (hl : 0 ≤ l) (c : ℝ) (k : ℕ) {Q : Set Blocks}
    (hQ : MeasurableSet Q) : ∑' z, blockLaw ({ω | IsBorder K p ω l c k z} ∩ Q) ≤
      blockLaw ({ω | ∃ z, IsBorder K p ω l c k z} ∩ Q) := by
  have h1 : Pairwise (Function.onFun (AEDisjoint blockLaw)
      fun z ↦ {ω | IsBorder K p ω l c k z} ∩ Q) := by
    intro z z' hne
    change blockLaw ({ω | IsBorder K p ω l c k z} ∩ Q ∩ ({ω | IsBorder K p ω l c k z'} ∩ Q)) = 0
    refine measure_mono_null (fun _ hω ↦ ?_) (ae_iff.1 (ae_exchange (sub_pos.2 hpK) hp))
    exact fun hm ↦ hne (IsBorder.unique hm hl hω.1.1 hω.2.1)
  have h2 : ∀ z, MeasurableSet {ω | IsBorder K p ω l c k z} := fun z ↦
    measurable_prodMk_right (measurableSet_isBorder K p l k z)
  rw [← measure_iUnion₀ h1 fun z ↦ ((h2 z).inter hQ).nullMeasurableSet]
  exact measure_mono (Set.iUnion_subset fun z _ hω ↦ ⟨⟨z, hω.1⟩, hω.2⟩)

/-- One time and one handicap, all places of the border together. -/
theorem blockLaw_contact_le (hp : 0 < p) (hpK : p < K) (hl : 0 ≤ l) {c h : ℝ} {N T₀ J R k : ℕ}
    {D δ : ℝ≥0∞} (H : ∀ z, blockLaw {ω | IsBorder K p ω l c k z ∧ Contact K p ω l c N h k} ≤
      D * blockLaw {ω | IsBorder K p ω l c k z ∧ LastContact K p ω l c N T₀ J R k} +
        δ * blockLaw {ω | IsBorder K p ω l c k z}) :
    blockLaw {ω | Contact K p ω l c N h k} ≤
      D * ∑ j ∈ Finset.range (J + 1), blockLaw {ω | LastWith K p ω l c N T₀ R (j : ℝ) k} +
        δ * (Set.Ioc (-(p * l)) ((K - p) * l)).indicator (fun _ ↦ (1 : ℝ≥0∞)) c := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Set Blocks,
      Q = ⋃ j ∈ Finset.range (J + 1), {ω | LastWith K p ω l c N T₀ R ((j : ℕ) : ℝ) k} := ⟨_, rfl⟩
  have hQm : MeasurableSet Q := by
    rw [hQ]
    exact Finset.measurableSet_biUnion _ fun j _ ↦
      measurable_prodMk_right (measurableSet_lastWith K p l N T₀ R (j : ℝ) k)
  have hQ1 : blockLaw Q ≤
      ∑ j ∈ Finset.range (J + 1), blockLaw {ω | LastWith K p ω l c N T₀ R (j : ℝ) k} := by
    rw [hQ]
    exact measure_biUnion_finset_le _ _
  have h1 : {ω | Contact K p ω l c N h k} ⊆
      ⋃ z, {ω | IsBorder K p ω l c k z ∧ Contact K p ω l c N h k} := by
    intro ω hω
    have h2 := hω
    obtain ⟨z, hz, -⟩ := h2
    exact Set.mem_iUnion.2 ⟨z, hz, hω⟩
  have h2 : ∀ z, blockLaw {ω | IsBorder K p ω l c k z ∧ LastContact K p ω l c N T₀ J R k} ≤
      blockLaw ({ω | IsBorder K p ω l c k z} ∩ Q) := by
    intro z
    refine measure_mono ?_
    rintro ω ⟨hz, j, hj, hk⟩
    refine ⟨hz, ?_⟩
    rw [hQ]
    exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), hk⟩
  have h3 : ∑' z, blockLaw {ω | IsBorder K p ω l c k z} ≤
      (Set.Ioc (-(p * l)) ((K - p) * l)).indicator (fun _ ↦ (1 : ℝ≥0∞)) c := by
    by_cases hc : c ∈ Set.Ioc (-(p * (l : ℝ))) ((K - p) * l)
    · rw [Set.indicator_of_mem hc]
      have h4 := tsum_border_le hp hpK hl c k MeasurableSet.univ
      simp only [Set.inter_univ] at h4
      exact h4.trans prob_le_one
    · rw [Set.indicator_of_notMem hc]
      have h4 : ∀ z, blockLaw {ω | IsBorder K p ω l c k z} = 0 := fun z ↦ by
        have h5 : {ω | IsBorder K p ω l c k z} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hω ↦ hc (IsBorder.mem_Ioc hp.le hpK.le hl hω)
        rw [h5, measure_empty]
      exact (ENNReal.tsum_eq_zero.2 h4).le
  calc blockLaw {ω | Contact K p ω l c N h k}
      ≤ ∑' z, blockLaw {ω | IsBorder K p ω l c k z ∧ Contact K p ω l c N h k} :=
        (measure_mono h1).trans (measure_iUnion_le _)
    _ ≤ ∑' z, (D * blockLaw ({ω | IsBorder K p ω l c k z} ∩ Q) +
          δ * blockLaw {ω | IsBorder K p ω l c k z}) :=
        ENNReal.tsum_le_tsum fun z ↦ (H z).trans (add_le_add (mul_le_mul' le_rfl (h2 z)) le_rfl)
    _ = D * ∑' z, blockLaw ({ω | IsBorder K p ω l c k z} ∩ Q) +
          δ * ∑' z, blockLaw {ω | IsBorder K p ω l c k z} := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ D * ∑ j ∈ Finset.range (J + 1), blockLaw {ω | LastWith K p ω l c N T₀ R (j : ℝ) k} +
          δ * (Set.Ioc (-(p * l)) ((K - p) * l)).indicator (fun _ ↦ (1 : ℝ≥0∞)) c :=
        add_le_add (mul_le_mul' le_rfl (((tsum_border_le hp hpK hl c k hQm).trans
          (measure_mono Set.inter_subset_right)).trans hQ1)) (mul_le_mul' le_rfl h3)

/-! ### All times and handicaps together -/

/-- **The sum over all times and handicaps.** -/
theorem sum_lintegral_contact_le (hp : 0 < p) (hpK : p < K) (hl : 0 ≤ l) {h : ℝ} {N T₀ J R : ℕ}
    {D δ : ℝ≥0∞} (hT : T₀ ≤ N) (H : ∀ (c : ℝ) (k : ℕ) (z : ℤ), k < T₀ →
      blockLaw {ω | IsBorder K p ω l c k z ∧ Contact K p ω l c N h k} ≤
        D * blockLaw {ω | IsBorder K p ω l c k z ∧ LastContact K p ω l c N T₀ J R k} +
          δ * blockLaw {ω | IsBorder K p ω l c k z}) :
    ∑ k ∈ Finset.range T₀, ∫⁻ c : ℝ, blockLaw {ω | Contact K p ω l c N h k} ≤
      D * ∑ j ∈ Finset.range (J + 1), R * ENNReal.ofReal (2 * (j : ℝ) + K) +
        δ * (T₀ * ENNReal.ofReal (K * l)) := by
  have hI : ∫⁻ c : ℝ, (Set.Ioc (-(p * l)) ((K - p) * l)).indicator (fun _ ↦ (1 : ℝ≥0∞)) c =
      ENNReal.ofReal (K * l) := by
    have h1 : (K - p) * l - -(p * (l : ℝ)) = K * l := by ring
    rw [lintegral_indicator_const measurableSet_Ioc, one_mul, Real.volume_Ioc, h1]
  have h1 : ∀ k ∈ Finset.range T₀, ∫⁻ c : ℝ, blockLaw {ω | Contact K p ω l c N h k} ≤
      D * ∑ j ∈ Finset.range (J + 1),
        (∫⁻ c : ℝ, blockLaw {ω | LastWith K p ω l c N T₀ R (j : ℝ) k}) +
          δ * ENNReal.ofReal (K * l) := by
    intro k hk
    have m1 : ∀ j : ℕ, Measurable fun c : ℝ ↦
        blockLaw {ω | LastWith K p ω l c N T₀ R (j : ℝ) k} := fun j ↦
      measurable_measure_prodMk_right (measurableSet_lastWith K p l N T₀ R (j : ℝ) k)
    have m2 : Measurable fun c : ℝ ↦ ∑ j ∈ Finset.range (J + 1),
        blockLaw {ω | LastWith K p ω l c N T₀ R (j : ℝ) k} :=
      Finset.measurable_fun_sum _ fun j _ ↦ m1 j
    have m3 : Measurable fun c : ℝ ↦
        (Set.Ioc (-(p * l)) ((K - p) * l)).indicator (fun _ ↦ (1 : ℝ≥0∞)) c :=
      measurable_const.indicator measurableSet_Ioc
    have h2 : ∀ c : ℝ, blockLaw {ω | Contact K p ω l c N h k} ≤
        D * ∑ j ∈ Finset.range (J + 1), blockLaw {ω | LastWith K p ω l c N T₀ R (j : ℝ) k} +
          δ * (Set.Ioc (-(p * l)) ((K - p) * l)).indicator (fun _ ↦ (1 : ℝ≥0∞)) c := fun c ↦
      blockLaw_contact_le hp hpK hl fun z ↦ H c k z (Finset.mem_range.1 hk)
    refine (lintegral_mono h2).trans (le_of_eq ?_)
    rw [lintegral_add_left (m2.const_mul D), lintegral_const_mul D m2,
      lintegral_finsetSum _ fun j _ ↦ m1 j, lintegral_const_mul δ m3, hI]
  calc ∑ k ∈ Finset.range T₀, ∫⁻ c : ℝ, blockLaw {ω | Contact K p ω l c N h k}
      ≤ ∑ k ∈ Finset.range T₀, (D * ∑ j ∈ Finset.range (J + 1),
          (∫⁻ c : ℝ, blockLaw {ω | LastWith K p ω l c N T₀ R (j : ℝ) k}) +
            δ * ENNReal.ofReal (K * l)) := Finset.sum_le_sum h1
    _ = D * ∑ j ∈ Finset.range (J + 1), ∑ k ∈ Finset.range T₀,
          (∫⁻ c : ℝ, blockLaw {ω | LastWith K p ω l c N T₀ R (j : ℝ) k}) +
            δ * (T₀ * ENNReal.ofReal (K * l)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_left_comm]
    _ ≤ D * ∑ j ∈ Finset.range (J + 1), R * ENNReal.ofReal (2 * (j : ℝ) + K) +
          δ * (T₀ * ENNReal.ofReal (K * l)) :=
        add_le_add (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ ↦
          sum_lintegral_lastWith_le hp hpK hT R (j : ℝ))) le_rfl

/-! ### The result -/

/-- The numbers at the end of the count. -/
theorem count_le {x E J R K : ℝ} (hx : 1 ≤ x) (hE : 1 ≤ E) (hJ : 0 ≤ J) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hJx : J ≤ x) (hRx : R ≤ x) :
    x * E * ((J + 1) * (R * (2 * J + K))) + K ≤ (4 + 3 * K) * (x ^ 4 * E) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have h1 : 2 * J + K ≤ (2 + K) * x := by
    have h2 := mul_le_mul_of_nonneg_left hx hK
    linarith
  have h2 : 0 ≤ 2 * J + K := by linarith
  have h3 : R * (2 * J + K) ≤ x * ((2 + K) * x) := mul_le_mul hRx h1 h2 hx0
  have h4 : (J + 1) * (R * (2 * J + K)) ≤ 2 * x * (x * ((2 + K) * x)) :=
    mul_le_mul (by linarith) h3 (mul_nonneg hR h2) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hx0 hE0)
  have h6 : 1 ≤ x ^ 4 * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) hE
  have h7 := mul_le_mul_of_nonneg_left h6 hK
  have h8 : x * E * (2 * x * (x * ((2 + K) * x))) = (4 + 2 * K) * (x ^ 4 * E) := by ring
  have h9 : (4 + 3 * K) * (x ^ 4 * E) = (4 + 2 * K) * (x ^ 4 * E) + K * (x ^ 4 * E) := by ring
  rw [h8] at h5
  rw [h9]
  linarith

/-- **Contacts are few, if a contact is nearly a last one.** -/
theorem NearlyLast.fewContacts (H : NearlyLast K p) (hp : 0 < p) (hpK : p < K) :
    FewContacts K p := by
  intro A b ε B hb hε
  have hK : 0 < K := hp.trans hpK
  have hTN : ∀ m N : ℕ, 2 * m ≤ N → m ≤ N := by
    intro m N h
    omega
  rcases Nat.eq_zero_or_pos A with hA | hA
  · -- only the time `0`
    refine ⟨2 / b + K, 0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with L hL l _ N hN h h0 _
    have h1 : L ^ A = 1 := by rw [hA, pow_zero]
    rw [h1] at hN ⊢
    have h2 : ∑ k ∈ Finset.range 1, ∫⁻ c : ℝ, blockLaw {ω | Contact K p ω l c N h k} ≤
        ∑ k ∈ Finset.range 1, ∫⁻ c : ℝ, blockLaw {ω | LastWith K p ω l c N 1 1 h k} :=
      Finset.sum_le_sum fun _ _ ↦ lintegral_mono fun _ ↦ measure_mono fun _ hω ↦
        ⟨hω, fun _ h3 h4 ↦ absurd (h3.trans (Nat.le_of_lt_succ h4)) (Nat.not_succ_le_zero _)⟩
    refine (h2.trans (sum_lintegral_lastWith_le hp hpK (hTN 1 N hN) 1 h)).trans ?_
    rw [Nat.cast_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 ≤ (L : ℝ) ^ ε := Real.one_le_rpow (Nat.one_le_cast.2 hL) hε.le
    have h4 := Real.add_one_le_exp (b * h)
    have h5 : 0 ≤ b * h := mul_nonneg hb.le h0
    have h6 : 2 * h = 2 / b * (b * h) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']
    have h7 : 2 / b * (b * h) ≤ 2 / b * Real.exp (b * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_pos two_pos hb).le
    have h8 : K * 1 ≤ K * Real.exp (b * h) := mul_le_mul_of_nonneg_left (by linarith) hK.le
    have h9 : 0 ≤ 2 / b + K := (add_pos (div_pos two_pos hb) hK).le
    calc 2 * h + K ≤ (2 / b + K) * 1 * Real.exp (b * h) := by
          rw [h6, mul_one, add_mul]
          linarith
      _ ≤ (2 / b + K) * (L : ℝ) ^ ε * Real.exp (b * h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h9) (Real.exp_pos _).le
  · obtain ⟨h₁, h1⟩ := H A b (ε / 4) B hA hb (by linarith)
    refine ⟨4 + 3 * K, max h₁ 0, ?_⟩
    filter_upwards [h1, eventually_ge_atTop 1] with L h2 hL l hl N hN h hh hhB
    obtain ⟨J, R, hJ, hR, h3⟩ := h2 l hl N hN h ((le_max_left _ _).trans hh) hhB
    have h0 : 0 ≤ h := (le_max_right _ _).trans hh
    have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
    refine (sum_lintegral_contact_le hp hpK (Int.natCast_nonneg l) (hTN _ N hN) h3).trans ?_
    obtain ⟨x, hx⟩ : ∃ x, x = (L : ℝ) ^ (ε / 4) := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (b * h) := ⟨_, rfl⟩
    have hx1 : 1 ≤ x := by
      rw [hx]
      exact Real.one_le_rpow hL1 (by linarith)
    have hE1 : 1 ≤ E := by
      rw [hE]
      exact Real.one_le_exp (mul_nonneg hb.le h0)
    have hx4 : (L : ℝ) ^ ε = x ^ 4 := by
      have e : ε / 4 * ((4 : ℕ) : ℝ) = ε := by
        rw [Nat.cast_ofNat]
        ring
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, e]
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hxE : 0 ≤ x * E := mul_nonneg (zero_le_one.trans hx1) (zero_le_one.trans hE1)
    rw [← hx] at hJ hR
    rw [← hx, ← hE, hx4, Int.cast_natCast]
    -- the sum over the allowances
    have s1 : ∑ j ∈ Finset.range (J + 1), (R : ℝ≥0∞) * ENNReal.ofReal (2 * (j : ℝ) + K) ≤
        ENNReal.ofReal (((J : ℝ) + 1) * (R * (2 * J + K))) := by
      have s2 := Finset.sum_le_card_nsmul (Finset.range (J + 1))
        (fun j : ℕ ↦ (R : ℝ≥0∞) * ENNReal.ofReal (2 * (j : ℝ) + K))
        ((R : ℝ≥0∞) * ENNReal.ofReal (2 * (J : ℝ) + K)) fun j hj ↦ by
          have s3 : (j : ℝ) ≤ J := Nat.cast_le.2 (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
      refine s2.trans (le_of_eq ?_)
      have s4 : (J : ℝ) + 1 = ((J + 1 : ℕ) : ℝ) := (Nat.cast_succ J).symm
      rw [Finset.card_range, nsmul_eq_mul, s4, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_mul hR0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    -- the rare case
    have t1 : ENNReal.ofReal (1 / (L : ℝ) ^ (A + 1)) *
        (((L ^ A : ℕ) : ℝ≥0∞) * ENNReal.ofReal (K * l)) ≤ ENNReal.ofReal K := by
      have hLA : (0 : ℝ) < (L : ℝ) ^ (A + 1) := pow_pos hL0 _
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (one_div_pos.2 hLA).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hLA, Nat.cast_pow]
      have t2 : K * (l : ℝ) ≤ K * L := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hl) hK.le
      calc (L : ℝ) ^ A * (K * l) ≤ (L : ℝ) ^ A * (K * L) :=
            mul_le_mul_of_nonneg_left t2 (pow_pos hL0 A).le
        _ = K * (L : ℝ) ^ (A + 1) := by ring
    have u1 : 0 ≤ ((J : ℝ) + 1) * (R * (2 * J + K)) :=
      mul_nonneg (by linarith) (mul_nonneg hR0 (by linarith))
    refine (add_le_add (mul_le_mul' le_rfl s1) t1).trans ?_
    rw [← ENNReal.ofReal_mul hxE, ← ENNReal.ofReal_add (mul_nonneg hxE u1) hK.le]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (count_le hx1 hE1 hJ0 hR0 hK.le hJ hR).trans (le_of_eq (by ring))

end KExclusionFlux.KExclusion.Price
