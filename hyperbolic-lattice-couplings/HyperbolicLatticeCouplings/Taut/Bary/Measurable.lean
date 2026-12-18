/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Bary.Unique
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# The barycentre depends measurably on the measure

The barycentre lies in a compact set `K` if and only if the values on `K` of the mean of the
Busemann functions come as close as one likes to its values elsewhere. By continuity it is enough
to look at countably many points.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A sequence of points of `S` that comes close to every point of `S`. -/
theorem exists_seq {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {S : Set X}
    (hS : S.Nonempty) : ∃ a : ℕ → X, (∀ i, a i ∈ S) ∧ ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ i, a i ∈ U := by
  haveI : Nonempty S := hS.to_subtype
  refine ⟨fun i => (TopologicalSpace.denseSeq S i : X), fun i => Subtype.coe_prop _,
    fun x hx U hU => ?_⟩
  have h1 : (⟨x, hx⟩ : S) ∈ closure (range (TopologicalSpace.denseSeq S)) :=
    TopologicalSpace.denseRange_denseSeq S _
  obtain ⟨z, hz, ⟨i, rfl⟩⟩ := mem_closure_iff_nhds.1 h1 (Subtype.val ⁻¹' U)
    (continuous_subtypeVal.continuousAt.preimage_mem_nhds hU)
  exact ⟨i, hz⟩

variable [MeasurableSpace V] [BorelSpace V]

/-- The set of finite measures with small atoms is measurable. -/
theorem measurableSet_smallAtoms :
    MeasurableSet {μ : Measure (Boundary V) | IsFiniteMeasure μ ∧ SmallAtoms μ} := by
  rcases isEmpty_or_nonempty (Boundary V) with hempty | hne
  · have h : {μ : Measure (Boundary V) | IsFiniteMeasure μ ∧ SmallAtoms μ} = ∅ :=
      eq_empty_of_forall_notMem fun μ hμ => hμ.2.1 μ.eq_zero_of_isEmpty
    rw [h]
    exact MeasurableSet.empty
  obtain ⟨d, -, hd⟩ := exists_seq (univ_nonempty : (univ : Set (Boundary V)).Nonempty)
  have hset : {μ : Measure (Boundary V) | IsFiniteMeasure μ ∧ SmallAtoms μ} =
      ({μ | μ univ < ∞} ∩ {μ | μ univ ≠ 0}) ∩ ⋃ n : ℕ, ⋃ k : ℕ, ⋂ i : ℕ,
        {μ | μ (closedBall (d i) (1 / ((n : ℝ) + 1))) + (k : ℝ≥0∞)⁻¹ ≤ μ univ / 2} := by
    ext μ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨hfin, hμ⟩
      obtain ⟨δ, hδ, m, hm, hb⟩ := exists_small_balls hμ
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hm).ne'
      refine ⟨⟨measure_lt_top _ _, by simpa using hμ.1⟩, n, k, fun i => ?_⟩
      calc μ (closedBall (d i) (1 / ((n : ℝ) + 1))) + (k : ℝ≥0∞)⁻¹
          ≤ m + (μ univ / 2 - m) := add_le_add
            ((measure_mono (closedBall_subset_closedBall hn.le)).trans (hb _)) hk.le
        _ = μ univ / 2 := add_tsub_cancel_of_le hm.le
    · rintro ⟨⟨h1, h2⟩, n, k, h⟩
      haveI : IsFiniteMeasure μ := ⟨h1⟩
      refine ⟨inferInstance, fun h0 => h2 (by simp [h0]), fun ξ => ?_⟩
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      obtain ⟨i, hi⟩ := hd ξ (mem_univ _) _ (ball_mem_nhds ξ hn)
      have hsub : ({ξ} : Set (Boundary V)) ⊆ closedBall (d i) (1 / ((n : ℝ) + 1)) := by
        rw [singleton_subset_iff, mem_closedBall, dist_comm]
        exact (mem_ball.1 hi).le
      calc μ {ξ} < μ {ξ} + (k : ℝ≥0∞)⁻¹ :=
            ENNReal.lt_add_right (measure_ne_top _ _)
              (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
        _ ≤ μ (closedBall (d i) (1 / ((n : ℝ) + 1))) + (k : ℝ≥0∞)⁻¹ :=
            add_le_add (measure_mono hsub) le_rfl
        _ ≤ μ univ / 2 := h i
  rw [hset]
  have hu : Measurable fun μ : Measure (Boundary V) => μ univ :=
    Measure.measurable_coe MeasurableSet.univ
  refine (MeasurableSet.inter (measurableSet_lt hu measurable_const)
    (hu (measurableSet_singleton 0).compl)).inter ?_
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun i =>
    measurableSet_le ?_ (hu.div_const 2)
  exact (Measure.measurable_coe isClosed_closedBall.measurableSet).add_const _

namespace Lines

variable {L : Lines V}

/-- The mean of the Busemann functions at a point, as a measurable function of the measure. -/
theorem exists_measurable_energy (L : Lines V) {y : V} (hy : y ∈ ball (0 : V) 1) :
    ∃ e : Measure (Boundary V) → ℝ, Measurable e ∧ ∀ μ, IsFiniteMeasure μ → e μ = L.energy μ y := by
  have hc : Continuous fun ξ => L.busemann ξ y := continuous_left L.continuousOn_busemann hy
  refine ⟨fun μ => (∫⁻ ξ, ENNReal.ofReal (L.busemann ξ y) ∂μ).toReal -
    (∫⁻ ξ, ENNReal.ofReal (-L.busemann ξ y) ∂μ).toReal, ?_, fun μ hμ => ?_⟩
  · exact ((Measure.measurable_lintegral hc.measurable.ennreal_ofReal).ennreal_toReal).sub
      ((Measure.measurable_lintegral hc.measurable.neg.ennreal_ofReal).ennreal_toReal)
  · exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (L.integrable_busemann μ hy)).symm

/-- The barycentre lies in the compact set `K` if and only if the infimum over a dense sequence of
`K` is the infimum over a dense sequence of the ball. -/
theorem bar_mem_iff (hL : L.Homogeneous) {μ : Measure (Boundary V)} [IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) {K : Set V} (hK : IsCompact K) (hKb : K ⊆ ball 0 1) {a d : ℕ → V}
    (ha : ∀ i, a i ∈ K) (ha' : ∀ x ∈ K, ∀ U ∈ 𝓝 x, ∃ i, a i ∈ U) (hd : ∀ i, d i ∈ ball (0 : V) 1)
    (hd' : ∀ x ∈ ball (0 : V) 1, ∀ U ∈ 𝓝 x, ∃ i, d i ∈ U) :
    L.bar μ ∈ K ↔ ∀ j m : ℕ, ∃ i, L.energy μ (a i) < L.energy μ (d j) + 1 / ((m : ℝ) + 1) := by
  have hcont : ∀ y ∈ ball (0 : V) 1, ContinuousAt (L.energy μ) y := fun y hy =>
    (L.hasFDerivAt_energy μ hy).continuousAt
  constructor
  · intro h j m
    have hq := L.isBar_bar hμ
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hU := (hcont _ hq.1).eventually_lt_const
      (show L.energy μ (L.bar μ) < L.energy μ (L.bar μ) + 1 / ((m : ℝ) + 1) by linarith)
    obtain ⟨i, hi⟩ := ha' _ h _ hU
    have h1 := hq.2 (d j) (hd j)
    have h2 : L.energy μ (a i) < L.energy μ (L.bar μ) + 1 / ((m : ℝ) + 1) := hi
    exact ⟨i, by linarith⟩
  · intro h
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨a 0, ha 0⟩
      ((L.continuousOn_energy μ).mono hKb)
    have hle : ∀ j, L.energy μ x ≤ L.energy μ (d j) := by
      intro j
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨i, hi⟩ := h j m
      have h1 := isMinOn_iff.1 hmin (a i) (ha i)
      linarith
    have hbar : L.IsBar μ x := by
      refine ⟨hKb hx, fun y hy => ?_⟩
      by_contra hlt
      have hU := (hcont y hy).eventually_lt_const (not_le.1 hlt)
      obtain ⟨j, hj⟩ := hd' y hy _ hU
      exact absurd (hle j) (not_le.2 hj)
    rw [bar_eq hL hμ hbar]
    exact hx

theorem barMeasurable (hL : L.Homogeneous) : L.BarMeasurable := by
  set G : Set (Measure (Boundary V)) := {μ | IsFiniteMeasure μ ∧ SmallAtoms μ} with hG
  have hGm : MeasurableSet G := measurableSet_smallAtoms
  have hjunk : ∀ μ ∉ G, L.bar μ = 0 := by
    intro μ hμ
    rw [bar, dite_eq_right]
    rintro ⟨h1, h2, -⟩
    exact hμ ⟨h1, h2⟩
  refine measurable_of_isClosed fun C hC => ?_
  set K : ℕ → Set V := fun n => C ∩ closedBall 0 (1 - 1 / ((n : ℝ) + 1)) with hKdef
  have hKc : ∀ n, IsCompact (K n) := fun n => (isCompact_closedBall _ _).inter_left hC
  have hKb : ∀ n, K n ⊆ ball 0 1 := fun n x hx => by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    exact closedBall_subset_ball (by linarith) hx.2
  have hpre : L.bar ⁻¹' C =
      (⋃ n, G ∩ L.bar ⁻¹' K n) ∪ (Gᶜ ∩ {_μ : Measure (Boundary V) | (0 : V) ∈ C}) := by
    ext μ
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases hμ : μ ∈ G
    · constructor
      · intro h
        have hμ' : IsFiniteMeasure μ ∧ SmallAtoms μ := hμ
        haveI := hμ'.1
        have h1 := mem_ball_zero_iff.1 (L.bar_mem hμ'.2)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
        exact Or.inl ⟨n, hμ, h, mem_closedBall_zero_iff.2 (by linarith)⟩
      · rintro (⟨n, -, h, -⟩ | ⟨h, -⟩)
        · exact h
        · exact absurd hμ h
    · rw [hjunk μ hμ]
      constructor
      · exact fun h => Or.inr ⟨hμ, h⟩
      · rintro (⟨n, h, -⟩ | ⟨-, h⟩)
        · exact absurd h hμ
        · exact h
  rw [hpre]
  refine (MeasurableSet.iUnion fun n => ?_).union (hGm.compl.inter (MeasurableSet.const _))
  rcases (K n).eq_empty_or_nonempty with hempty | hne
  · rw [hempty, preimage_empty, inter_empty]
    exact MeasurableSet.empty
  obtain ⟨a, ha, ha'⟩ := exists_seq hne
  obtain ⟨d, hd, hd'⟩ := exists_seq (⟨0, zero_mem_ball⟩ : (ball (0 : V) 1).Nonempty)
  choose e he he' using fun y : ball (0 : V) 1 => L.exists_measurable_energy y.2
  have hset : G ∩ L.bar ⁻¹' K n = G ∩ ⋂ j : ℕ, ⋂ m : ℕ, ⋃ i : ℕ,
      {μ | e ⟨a i, hKb n (ha i)⟩ μ < e ⟨d j, hd j⟩ μ + 1 / ((m : ℝ) + 1)} := by
    ext μ
    simp only [mem_inter_iff, mem_preimage, mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine and_congr_right fun hμ => ?_
    have hμ' : IsFiniteMeasure μ ∧ SmallAtoms μ := hμ
    haveI := hμ'.1
    rw [bar_mem_iff hL hμ'.2 (hKc n) (hKb n) ha ha' hd hd']
    simp only [he' _ μ hμ'.1]
  rw [hset]
  exact hGm.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun i => measurableSet_lt (he _) ((he _).add_const _))

end Lines

end HyperbolicLatticeCouplings.Lib.Taut.Bary
