/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Crossing
public import KExclusionFlux.KExclusion.Apart.Renew
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false

/-!
# Rare pictures at a meeting are counted by contacts

For every place `z` let `E z` be an event for the clocks in a region `V z` near `z`, between the
times `k` and `k + m`, with a probability of at most `e`.  It has to contain that no place of the
region rings more than `M` times.  How likely is it that the two families cross near some `z` for
which `E z` happens?  There may be very many places `z`, so the sum of the probabilities of all
`E z` is of no use.

Give the region `V z` new clocks.  Then `E z` costs its small factor, and a contact at the time `k`
remains (`Crosses.contactAt`) if the new clock of `z` rings at most `M'` times, which has at least
the probability one half.  If the crossing has the allowance `h`, the contacts are counted with the
allowance `h + M + M'`.  For each handicap there is at most one border, so the sum over all places
is the probability of a contact.

* `blockLaw_inter_crosses_le`: one place and one handicap.
* `tsum_contactAt_le`: contacts at different borders exclude each other.
* `blockLaw_exists_crosses_le`: the probability that the families cross near a place `z` with `E z`,
  for all handicaps in an interval of the length one, is at most `2 * e` times the number of
  possible distances from the border to `z`, times the integral over all handicaps of the
  probability of a contact.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {K p : ℝ} {l : ℤ} {c : ℝ} {k m r : ℕ}

/-! ### Measurability -/

theorem measurable_price_fst (a b : ℝ) (m n : ℕ) (x y : ℤ) :
    Measurable fun q : Blocks × ℝ ↦ price a b Set.univ q.1 m n x y :=
  (measurable_price a b Set.univ m n x y).comp measurable_fst

theorem measurable_flat_fst (K p : ℝ) (m n : ℕ) (x : ℤ) :
    Measurable fun q : Blocks × ℝ ↦ flat K p q.1 m n x :=
  (measurable_flat K p m n x).comp measurable_fst

theorem measurable_least_fst (K p : ℝ) (l : ℤ) (N : ℕ) (h : ℝ) : Measurable fun q : Blocks × ℝ ↦
    min (flat K p q.1 0 N 0) (flat K p q.1 0 N l + q.2) + h :=
  ((measurable_flat_fst K p 0 N 0).min
    ((measurable_flat_fst K p 0 N l).add measurable_snd)).add measurable_const

theorem measurableSet_isBorder (K p : ℝ) (l : ℤ) (k : ℕ) (β : ℤ) :
    MeasurableSet {q : Blocks × ℝ | IsBorder K p q.1 l q.2 k β} := by
  have h1 : MeasurableSet {q : Blocks × ℝ | price (K - p) p Set.univ q.1 0 k 0 β <
      price (K - p) p Set.univ q.1 0 k l β + q.2} :=
    measurableSet_lt (measurable_price_fst _ _ _ _ _ _)
      ((measurable_price_fst _ _ _ _ _ _).add measurable_snd)
  have h2 : MeasurableSet {q : Blocks × ℝ | price (K - p) p Set.univ q.1 0 k l (β + 1) + q.2 ≤
      price (K - p) p Set.univ q.1 0 k 0 (β + 1)} :=
    measurableSet_le ((measurable_price_fst _ _ _ _ _ _).add measurable_snd)
      (measurable_price_fst _ _ _ _ _ _)
  exact h1.inter h2

theorem measurableSet_crosses (K p : ℝ) (l : ℤ) (k m r : ℕ) (h : ℝ) (β z : ℤ) :
    MeasurableSet {q : Blocks × ℝ | Crosses K p q.1 l q.2 k m r h β z} := by
  have h1 : MeasurableSet (⋃ w : ℤ, {q : Blocks × ℝ |
      price (K - p) p Set.univ q.1 0 k 0 β + toll (K - p) p β z + toll (K - p) p z w +
          flat K p q.1 (k + m) r w ≤
        min (flat K p q.1 0 (k + (m + r)) 0) (flat K p q.1 0 (k + (m + r)) l + q.2) + h}) :=
    MeasurableSet.iUnion fun w ↦ measurableSet_le
      ((((measurable_price_fst _ _ _ _ _ _).add measurable_const).add measurable_const).add
        (measurable_flat_fst _ _ _ _ _)) (measurable_least_fst K p l (k + (m + r)) h)
  have h2 := (measurableSet_isBorder K p l k β).inter h1
  convert h2 using 1
  ext q
  refine ⟨fun h3 ↦ ⟨h3.1, Set.mem_iUnion.2 h3.2⟩, fun h3 ↦ ?_⟩
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 h3.2
  exact ⟨h3.1, w, hw⟩

theorem measurableSet_contactAt (K p : ℝ) (l : ℤ) (c : ℝ) (N : ℕ) (h : ℝ) (k : ℕ) (β : ℤ) :
    MeasurableSet {ω : Blocks | ContactAt K p ω l c N h k β} := by
  have h1 : MeasurableSet {q : Blocks × ℝ | price (K - p) p Set.univ q.1 0 k 0 β +
      flat K p q.1 k (N - k) β ≤ min (flat K p q.1 0 N 0) (flat K p q.1 0 N l + q.2) + h} :=
    measurableSet_le ((measurable_price_fst _ _ _ _ _ _).add (measurable_flat_fst _ _ _ _ _))
      (measurable_least_fst K p l N h)
  exact measurable_prodMk_right ((measurableSet_isBorder K p l k β).inter h1)

/-! ### One border for each handicap -/

theorem isBorder_unique {ω : Blocks}
    (hD : Monotone fun y ↦ price (K - p) p Set.univ ω 0 k 0 y - price (K - p) p Set.univ ω 0 k l y)
    {β β' : ℤ} (h : IsBorder K p ω l c k β) (h' : IsBorder K p ω l c k β') : β = β' := by
  have h1 : ∀ {β β' : ℤ}, IsBorder K p ω l c k β → IsBorder K p ω l c k β' → β ≤ β' := by
    intro β β' g1 g2
    by_contra g3
    have g4 : price (K - p) p Set.univ ω 0 k 0 (β' + 1) -
          price (K - p) p Set.univ ω 0 k l (β' + 1) ≤
        price (K - p) p Set.univ ω 0 k 0 β - price (K - p) p Set.univ ω 0 k l β :=
      hD (by omega)
    linarith [g1.1, g2.2]
  exact le_antisymm (h1 h h') (h1 h' h)

/-- **Contacts at different borders exclude each other.** -/
theorem tsum_contactAt_le (hD : ∀ᵐ ω ∂blockLaw, Monotone fun y ↦
      price (K - p) p Set.univ ω 0 k 0 y - price (K - p) p Set.univ ω 0 k l y) (N : ℕ) (h : ℝ) :
    ∑' β, blockLaw {ω | ContactAt K p ω l c N h k β} ≤ blockLaw {ω | Contact K p ω l c N h k} := by
  have h1 : Pairwise (Function.onFun (AEDisjoint blockLaw)
      fun β ↦ {ω | ContactAt K p ω l c N h k β}) := by
    intro β β' hne
    change blockLaw ({ω | ContactAt K p ω l c N h k β} ∩ {ω | ContactAt K p ω l c N h k β'}) = 0
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hD)
    exact fun hm ↦ hne (isBorder_unique hm hω.1.1 hω.2.1)
  rw [← measure_iUnion₀ h1 fun β ↦ (measurableSet_contactAt K p l c N h k β).nullMeasurableSet]
  exact measure_mono (Set.iUnion_subset fun β ω hω ↦ ⟨β, hω⟩)

/-! ### New clocks at the meeting -/

/-- **One place and one handicap.**  A crossing near `z`, together with an event `E` of the clocks
in the region `V`: up to the factor two this is at most the probability of `E` times that of a
contact. -/
theorem blockLaw_inter_crosses_le (hp : 0 < p) (hpK : p < K) {M M' : ℝ} (hM : 0 ≤ M)
    {V : Set (ℤ × ℕ)} (hV : ∀ e ∈ V, k ≤ e.2 ∧ e.2 < k + m) {E : Set Blocks}
    (hE : ∀ ω ω' : Blocks, (∀ e ∈ V, ω e = ω' e) → ω ∈ E → ω' ∈ E)
    (hEM : ∀ ω ∈ E, ∀ e ∈ V, heard ω e.1 k m ≤ M) {z : ℤ} (hz : ∀ i < m, (z, k + i) ∈ V)
    (hG : 2⁻¹ ≤ blockLaw {ω | heard ω z k m ≤ M'}) (h : ℝ) (β : ℤ) :
    blockLaw (E ∩ {ω | Crosses K p ω l c k m r h β z}) ≤
      2 * (blockLaw E * blockLaw {ω | ContactAt K p ω l c (k + (m + r)) (h + M + M') k β}) := by
  have h1 := blockLaw_inter_mul_le V (E := E) (F := {ω | Crosses K p ω l c k m r h β z})
    (G := {ω | heard ω z k m ≤ M'})
    (F' := {ω | ContactAt K p ω l c (k + (m + r)) (h + M + M') k β}) hE fun ω hω ω' hω' ↦ by
      have g1 : heard (renewOn V ω ω') z k m = heard ω' z k m :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [renewOn_of_mem (hz i (Finset.mem_range.1 hi))]
      have g2 : heard (renewOn V ω ω') z k m ≤ M' := g1.trans_le hω'
      exact Crosses.contactAt hp hpK hM (fun e he ↦ (renewOn_of_notMem he ω ω').symm) hV
        (hEM ω hω.1) g2 hω.2
  have h2 : ∀ x : ℝ≥0∞, x = 2 * (x * 2⁻¹) := fun x ↦ by
    rw [mul_comm x, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [h2 (blockLaw (E ∩ {ω | Crosses K p ω l c k m r h β z}))]
  exact mul_le_mul' le_rfl ((mul_le_mul' le_rfl hG).trans h1)

/-- **Rare pictures at a meeting are counted by contacts.** -/
theorem blockLaw_exists_crosses_le (hp : 0 < p) (hpK : p < K) {M M' : ℝ} (hM : 0 ≤ M)
    (hD : ∀ᵐ ω ∂blockLaw, Monotone fun y ↦
      price (K - p) p Set.univ ω 0 k 0 y - price (K - p) p Set.univ ω 0 k l y)
    {V : ℤ → Set (ℤ × ℕ)} (hV : ∀ z, ∀ e ∈ V z, k ≤ e.2 ∧ e.2 < k + m)
    (hz : ∀ z, ∀ i < m, (z, k + i) ∈ V z) {E : ℤ → Set Blocks} (hEm : ∀ z, MeasurableSet (E z))
    (hE : ∀ z, ∀ ω ω' : Blocks, (∀ e ∈ V z, ω e = ω' e) → ω ∈ E z → ω' ∈ E z)
    (hEM : ∀ z, ∀ ω ∈ E z, ∀ e ∈ V z, heard ω e.1 k m ≤ M) {e : ℝ≥0∞} (he : e ≠ ∞)
    (hEe : ∀ z, blockLaw (E z) ≤ e) (hG : ∀ z, 2⁻¹ ≤ blockLaw {ω | heard ω z k m ≤ M'}) (h : ℝ)
    (S : Finset ℤ) :
    blockLaw {ω | ∃ z, ω ∈ E z ∧ ∃ c₀ : ℝ, ∀ c, c₀ < c → c ≤ c₀ + 1 →
        ∃ β, z - β ∈ S ∧ Crosses K p ω l c k m r h β z} ≤
      S.card * (2 * e) *
        ∫⁻ c : ℝ, blockLaw {ω | Contact K p ω l c (k + (m + r)) (h + M + M') k} := by
  obtain ⟨U, hU⟩ : ∃ U : Set (Blocks × ℝ), U = ⋃ β : ℤ, ⋃ v ∈ S,
      Prod.fst ⁻¹' E (β + v) ∩ {q | Crosses K p q.1 l q.2 k m r h β (β + v)} := ⟨_, rfl⟩
  have hUm : MeasurableSet U := by
    rw [hU]
    exact MeasurableSet.iUnion fun β ↦ Finset.measurableSet_biUnion S fun v _ ↦
      (measurable_fst (hEm (β + v))).inter (measurableSet_crosses K p l k m r h β (β + v))
  have h1 : {ω | ∃ z, ω ∈ E z ∧ ∃ c₀ : ℝ, ∀ c, c₀ < c → c ≤ c₀ + 1 →
      ∃ β, z - β ∈ S ∧ Crosses K p ω l c k m r h β z} ⊆
        {ω | 1 ≤ (volume : Measure ℝ) (Prod.mk ω ⁻¹' U)} := by
    rintro ω ⟨z, hω, c₀, hc₀⟩
    have g1 : Set.Ioc c₀ (c₀ + 1) ⊆ Prod.mk ω ⁻¹' U := by
      intro c hc
      obtain ⟨β, hβ, g2⟩ := hc₀ c hc.1 hc.2
      have g3 : β + (z - β) = z := by ring
      change (ω, c) ∈ U
      rw [hU]
      refine Set.mem_iUnion.2 ⟨β, Set.mem_iUnion₂.2 ⟨z - β, hβ, ?_⟩⟩
      rw [g3]
      exact ⟨hω, g2⟩
    have g4 : (volume : Measure ℝ) (Set.Ioc c₀ (c₀ + 1)) = 1 := by
      rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one]
    exact g4.symm.le.trans (measure_mono g1)
  have h2 : blockLaw {ω | 1 ≤ (volume : Measure ℝ) (Prod.mk ω ⁻¹' U)} ≤
      ∫⁻ c : ℝ, blockLaw ((fun ω ↦ (ω, c)) ⁻¹' U) := by
    have g1 := mul_meas_ge_le_lintegral (μ := blockLaw)
      (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hUm) 1
    rw [one_mul, ← Measure.prod_apply hUm, Measure.prod_apply_symm hUm] at g1
    exact g1
  have h3 : ∀ c : ℝ, blockLaw ((fun ω ↦ (ω, c)) ⁻¹' U) ≤ S.card * (2 * e) *
      blockLaw {ω | Contact K p ω l c (k + (m + r)) (h + M + M') k} := by
    intro c
    have g1 : (fun ω ↦ (ω, c)) ⁻¹' U ⊆ ⋃ β : ℤ, ⋃ v ∈ S,
        E (β + v) ∩ {ω | Crosses K p ω l c k m r h β (β + v)} := by
      intro ω hω
      have g2 : (ω, c) ∈ U := hω
      rw [hU] at g2
      obtain ⟨β, g3⟩ := Set.mem_iUnion.1 g2
      obtain ⟨v, hv, g4⟩ := Set.mem_iUnion₂.1 g3
      exact Set.mem_iUnion.2 ⟨β, Set.mem_iUnion₂.2 ⟨v, hv, g4⟩⟩
    have g2 : ∀ β : ℤ, blockLaw (⋃ v ∈ S,
        E (β + v) ∩ {ω | Crosses K p ω l c k m r h β (β + v)}) ≤ S.card * (2 * e) *
          blockLaw {ω | ContactAt K p ω l c (k + (m + r)) (h + M + M') k β} := by
      intro β
      refine (measure_biUnion_finset_le S _).trans ((Finset.sum_le_card_nsmul S _ (2 * (e *
        blockLaw {ω | ContactAt K p ω l c (k + (m + r)) (h + M + M') k β})) fun v _ ↦ ?_).trans
          (le_of_eq ?_))
      · exact (blockLaw_inter_crosses_le hp hpK hM (hV (β + v)) (hE (β + v)) (hEM (β + v))
          (hz (β + v)) (hG (β + v)) h β).trans
            (mul_le_mul' le_rfl (mul_le_mul' (hEe (β + v)) le_rfl))
      · rw [nsmul_eq_mul]
        ring
    refine (measure_mono g1).trans ((measure_iUnion_le _).trans ?_)
    refine (ENNReal.tsum_le_tsum g2).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (tsum_contactAt_le hD (k + (m + r)) (h + M + M'))
  have h4 : (S.card * (2 * e) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top he)
  refine (measure_mono h1).trans (h2.trans ((lintegral_mono h3).trans (le_of_eq ?_)))
  exact lintegral_const_mul' _ _ h4

end KExclusionFlux.KExclusion.Price
