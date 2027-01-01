/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Atoms of mass at least one half, chosen measurably

A probability measure has at most two atoms of mass `≥ 1/2`.  For a measurable family of
probability measures on a standard Borel space these atoms are among the values of two measurable
functions (`exists_two_candidates`).

The proof is short: put the space into the real line.  An atom of mass `≥ 1/2` of a probability
measure on the line is its smallest or its largest median, and the medians depend measurably on the
measure.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

variable {T C : Type*} [MeasurableSpace T] [MeasurableSpace C]

theorem half_disjoint_half {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s t : Set α} (hd : Disjoint s t) (ht : MeasurableSet t)
    (h1 : 2⁻¹ < μ s) (h2 : 2⁻¹ ≤ μ t) : False := by
  have h : μ (s ∪ t) ≤ 1 := prob_le_one
  rw [measure_union hd ht] at h
  have h3 : (1 : ℝ≥0∞) < μ s + μ t := by
    rw [← ENNReal.inv_two_add_inv_two]
    exact ENNReal.add_lt_add_of_lt_of_le (by simp) h1 h2
  exact absurd h (not_le.2 h3)

/-- The smallest median of a measure on the line. -/
noncomputable def lowerMedian (κ : Kernel T ℝ) (t : T) : ℝ :=
  sInf {r : ℝ | 2⁻¹ ≤ κ t (Set.Iic r)}

theorem bddBelow_median (κ : Kernel T ℝ) [IsMarkovKernel κ] (t : T) :
    BddBelow {r : ℝ | 2⁻¹ ≤ κ t (Set.Iic r)} := by
  have h := tendsto_measure_Ici_atBot (κ t)
  rw [measure_univ] at h
  obtain ⟨r₀, hr₀⟩ := (h.eventually (lt_mem_nhds ENNReal.one_half_lt_one)).exists
  refine ⟨r₀, fun r hr => not_lt.1 fun hlt => ?_⟩
  exact half_disjoint_half (Set.disjoint_left.2 fun x h1 h2 =>
    absurd (lt_of_le_of_lt h2 hlt) (not_lt.2 h1)) measurableSet_Iic hr₀ hr

theorem lowerMedian_le (κ : Kernel T ℝ) [IsMarkovKernel κ] (t : T) {r : ℝ}
    (hr : 2⁻¹ ≤ κ t (Set.Iic r)) : lowerMedian κ t ≤ r :=
  csInf_le (bddBelow_median κ t) hr

theorem lowerMedian_lt_iff (κ : Kernel T ℝ) [IsMarkovKernel κ] (t : T) (x : ℝ) :
    lowerMedian κ t < x ↔ ∃ r : ℝ, 2⁻¹ ≤ κ t (Set.Iic r) ∧ r < x := by
  have hne : {r : ℝ | 2⁻¹ ≤ κ t (Set.Iic r)}.Nonempty := by
    have h := tendsto_measure_Iic_atTop (κ t)
    rw [measure_univ] at h
    obtain ⟨r, hr⟩ := (h.eventually (lt_mem_nhds ENNReal.one_half_lt_one)).exists
    exact ⟨r, hr.le⟩
  exact csInf_lt_iff (bddBelow_median κ t) hne

theorem measurable_lowerMedian (κ : Kernel T ℝ) [IsMarkovKernel κ] :
    Measurable (lowerMedian κ) := by
  refine measurable_of_Iio fun x => ?_
  have h : lowerMedian κ ⁻¹' Set.Iio x =
      ⋃ (r : ℚ) (_ : (r : ℝ) < x), {t | 2⁻¹ ≤ κ t (Set.Iic (r : ℝ))} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    rw [lowerMedian_lt_iff]
    constructor
    · rintro ⟨r, hr, hrx⟩
      obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hrx
      exact ⟨s, hs2, hr.trans (measure_mono (Set.Iic_subset_Iic.2 hs1.le))⟩
    · rintro ⟨r, hrx, hr⟩
      exact ⟨r, hr, hrx⟩
  rw [h]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (κ.measurable_coe measurableSet_Iic)

/-- An atom of mass at least `1/2` is the smallest or the largest median. -/
theorem eq_lower_or_upper (κ : Kernel T ℝ) [IsMarkovKernel κ] (t : T) {a : ℝ}
    (ha : 2⁻¹ ≤ κ t {a}) :
    a = lowerMedian κ t ∨ a = -lowerMedian (κ.map fun x : ℝ => -x) t := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have hneg : Measurable fun x : ℝ => -x := measurable_id.neg
  haveI : IsMarkovKernel (κ.map fun x : ℝ => -x) := Kernel.IsMarkovKernel.map κ hneg
  have hmap : ∀ r : ℝ, (κ.map fun x : ℝ => -x) t (Set.Iic r) = κ t (Set.Ici (-r)) := by
    intro r
    rw [Kernel.map_apply κ hneg, Measure.map_apply hneg measurableSet_Iic]
    congr 1
    ext x
    exact (neg_le : -x ≤ r ↔ -r ≤ x)
  have h3 : lowerMedian κ t < a :=
    lt_of_le_of_ne (lowerMedian_le κ t (ha.trans (measure_mono
      (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl))))) (Ne.symm h1)
  have h4 : lowerMedian (κ.map fun x : ℝ => -x) t < -a := by
    refine lt_of_le_of_ne (lowerMedian_le _ t ?_) fun h => h2 (by rw [h, neg_neg])
    rw [hmap, neg_neg]
    exact ha.trans (measure_mono (Set.singleton_subset_iff.2 (Set.mem_Ici.2 le_rfl)))
  obtain ⟨r, hr, hra⟩ := (lowerMedian_lt_iff _ t _).1 h3
  obtain ⟨s, hs, hsa⟩ := (lowerMedian_lt_iff _ t _).1 h4
  rw [hmap] at hs
  have hd : Disjoint (Set.Iic r) {a} :=
    Set.disjoint_singleton_right.2 fun h => absurd hra (not_lt.2 (Set.mem_Iic.1 h))
  have h5 : 2⁻¹ < κ t (Set.Iic r ∪ {a}) := by
    rw [measure_union hd (measurableSet_singleton a)]
    calc (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.one_half_lt_one
      _ = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
      _ ≤ κ t (Set.Iic r) + κ t {a} := add_le_add hr ha
  refine half_disjoint_half (Set.disjoint_left.2 ?_) measurableSet_Ici h5 hs
  rintro x (hx | hx) hx'
  · have h6 : x ≤ r := hx
    have h7 : -s ≤ x := hx'
    linarith
  · have h6 : x = a := hx
    have h7 : -s ≤ x := hx'
    linarith

/-- **Measurable choice of the large atoms.**  For a measurable family of probability measures
there are two measurable functions `u`, `v` such that every atom of mass at least `1/2` of the
measure at `t` is `u t` or `v t`. -/
theorem exists_two_candidates [StandardBorelSpace C] [Nonempty C] (q : Kernel T C)
    [IsMarkovKernel q] :
    ∃ u v : T → C, Measurable u ∧ Measurable v ∧
      ∀ t c, 2⁻¹ ≤ q t {c} → c = u t ∨ c = v t := by
  have he : MeasurableEmbedding (embeddingReal C) := measurableEmbedding_embeddingReal C
  have hneg : Measurable fun x : ℝ => -x := measurable_id.neg
  haveI : IsMarkovKernel (q.map (embeddingReal C)) := Kernel.IsMarkovKernel.map q he.measurable
  haveI : IsMarkovKernel ((q.map (embeddingReal C)).map fun x : ℝ => -x) :=
    Kernel.IsMarkovKernel.map _ hneg
  refine ⟨fun t => he.invFun (lowerMedian (q.map (embeddingReal C)) t),
    fun t => he.invFun (-lowerMedian ((q.map (embeddingReal C)).map fun x : ℝ => -x) t),
    he.measurable_invFun.comp (measurable_lowerMedian _),
    he.measurable_invFun.comp (measurable_lowerMedian _).neg, fun t c hc => ?_⟩
  have h : 2⁻¹ ≤ (q.map (embeddingReal C)) t {embeddingReal C c} := by
    rw [Kernel.map_apply q he.measurable, Measure.map_apply he.measurable
      (measurableSet_singleton _)]
    refine hc.trans (measure_mono ?_)
    rintro x rfl
    rfl
  rcases eq_lower_or_upper _ t h with h | h
  · exact Or.inl ((he.leftInverse_invFun c).symm.trans (congrArg he.invFun h))
  · exact Or.inr ((he.leftInverse_invFun c).symm.trans (congrArg he.invFun h))

/-- The mass of a point that depends measurably on the parameter. -/
theorem measurable_mass [MeasurableEq C] (q : Kernel T C) [IsMarkovKernel q] {w : T → C}
    (hw : Measurable w) : Measurable fun t => q t {w t} := by
  have h : MeasurableSet {x : T × C | x.2 = w x.1} :=
    measurableSet_eq_fun measurable_snd (hw.comp measurable_fst)
  exact Kernel.measurable_kernel_prodMk_left (κ := q) h

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
