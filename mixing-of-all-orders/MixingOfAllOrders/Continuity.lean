module

public import MixingOfAllOrders.Time

/-!
# Continuous systems

`ContinuousTime t ν` says `ν (A ∩ (t g)⁻¹ A) → ν A` as `g → 1`, for each measurable set `A`. This
is the same as `ν (A \ (t g)⁻¹ A) → 0` (`tendsto_inter_iff_sdiff`), and in this form it is easy to
see that such sets form a σ-algebra: what a countable union loses is lost by finitely many of its
members, up to a small rest.

* `ContinuousTime.tendsto_integral_norm_sub`: a small time moves a bounded function only a little.
* `ContinuousTime.map`: a factor of a continuous system is continuous.
* `ContinuousTime.of_generate`: **if continuous factors generate the σ-algebra, the system is
  continuous.**
* `ContinuousTime.pi`, `ContinuousTime.subtype_pi`: products and inverse limits.
-/

@[expose] public section

namespace MixingOfAllOrders

open MeasureTheory Filter
open scoped Topology ENNReal

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {Y : Type*} [MeasurableSpace Y]
  {t : Γ → Y → Y} {ν : Measure Y} [IsProbabilityMeasure ν]

/-! ### Sets -/

/-- A set stays where it is in the limit if and only if it loses nothing in the limit. -/
lemma tendsto_inter_iff_sdiff (ht : ∀ g, Measurable (t g)) {A : Set Y} (hA : MeasurableSet A) :
    Tendsto (fun g => ν (A ∩ t g ⁻¹' A)) (𝓝 1) (𝓝 (ν A)) ↔
      Tendsto (fun g => ν (A \ t g ⁻¹' A)) (𝓝 1) (𝓝 0) := by
  have hc : Tendsto (fun _ : Γ => ν A) (𝓝 1) (𝓝 (ν A)) := tendsto_const_nhds
  constructor
  · intro h
    have h' := ENNReal.Tendsto.sub hc h (Or.inl (measure_ne_top ν A))
    rw [tsub_self] at h'
    exact h'.congr fun g => (ENNReal.eq_sub_of_add_eq (measure_ne_top ν _)
      (measure_sdiff_add_inter A (ht g hA))).symm
  · intro h
    have h' := ENNReal.Tendsto.sub hc h (Or.inl (measure_ne_top ν A))
    rw [tsub_zero] at h'
    exact h'.congr fun g => (ENNReal.eq_sub_of_add_eq (measure_ne_top ν _)
      (measure_inter_add_sdiff A (ht g hA))).symm

/-- The complement gains what the set loses, and time preserves the measure. -/
lemma tendsto_sdiff_compl (ht : ∀ g, MeasurePreserving (t g) ν ν) {A : Set Y}
    (hA : MeasurableSet A) (h : Tendsto (fun g => ν (A \ t g ⁻¹' A)) (𝓝 1) (𝓝 0)) :
    Tendsto (fun g => ν (Aᶜ \ t g ⁻¹' Aᶜ)) (𝓝 1) (𝓝 0) := by
  refine h.congr fun g => ?_
  have hs : Aᶜ \ t g ⁻¹' Aᶜ = t g ⁻¹' A \ A := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_preimage, not_not]
    exact and_comm
  rw [hs]
  exact measure_sdiff_symm hA.nullMeasurableSet ((ht g).measurable hA).nullMeasurableSet
    ((ht g).measure_preimage hA.nullMeasurableSet).symm (measure_ne_top ν _)

/-- What a countable union loses is lost by one of its first members, or it lies outside them. -/
lemma tendsto_sdiff_iUnion {A : ℕ → Set Y} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ n, Tendsto (fun g => ν (A n \ t g ⁻¹' A n)) (𝓝 1) (𝓝 0)) :
    Tendsto (fun g => ν ((⋃ n, A n) \ t g ⁻¹' (⋃ n, A n))) (𝓝 1) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N, hN⟩ : ∃ N, ν ((⋃ n, A n) \ Set.accumulate A N) ≤ ε / 2 := by
    have hc : Tendsto (fun _ : ℕ => ν (⋃ n, A n)) atTop (𝓝 (ν (⋃ n, A n))) := tendsto_const_nhds
    have ha : Tendsto (fun N => ν (Set.accumulate A N)) atTop (𝓝 (ν (⋃ n, A n))) :=
      tendsto_measure_iUnion_accumulate
    have hd := ENNReal.Tendsto.sub hc ha (Or.inl (measure_ne_top ν _))
    rw [tsub_self] at hd
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.1 hd (ε / 2) hε2).exists
    have hm : MeasurableSet (Set.accumulate A N) :=
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hA n
    refine ⟨N, ?_⟩
    rw [measure_sdiff (Set.accumulate_subset_iUnion N) hm.nullMeasurableSet (measure_ne_top ν _)]
    exact hN
  have hsum : Tendsto (fun g => ∑ n ∈ Finset.range (N + 1), ν (A n \ t g ⁻¹' A n)) (𝓝 1)
      (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (N + 1)) fun n _ => h n
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsum (ε / 2) hε2] with g hg
  have hsub : (⋃ n, A n) \ t g ⁻¹' (⋃ n, A n) ⊆
      ((⋃ n, A n) \ Set.accumulate A N) ∪
        ⋃ n ∈ Finset.range (N + 1), (A n \ t g ⁻¹' A n) := by
    intro y hy
    have hy' := (Set.mem_sdiff y).1 hy
    by_cases hya : y ∈ Set.accumulate A N
    · obtain ⟨n, hnN, hyn⟩ := Set.mem_accumulate.1 hya
      refine Set.mem_union_right _ (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2
        ⟨Finset.mem_range.2 (by omega), (Set.mem_sdiff y).2 ⟨hyn, fun h' => ?_⟩⟩⟩)
      exact hy'.2 (Set.mem_preimage.2 (Set.mem_iUnion.2 ⟨n, Set.mem_preimage.1 h'⟩))
    · exact Set.mem_union_left _ ((Set.mem_sdiff y).2 ⟨hy'.1, hya⟩)
  calc ν ((⋃ n, A n) \ t g ⁻¹' (⋃ n, A n))
      ≤ ν ((⋃ n, A n) \ Set.accumulate A N) +
          ν (⋃ n ∈ Finset.range (N + 1), (A n \ t g ⁻¹' A n)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add hN ((measure_biUnion_finset_le _ _).trans hg)
    _ = ε := ENNReal.add_halves ε

/-! ### Functions -/

/-- A small time moves a function with finitely many values only a little, in the mean: where it
changes, one of its level sets is left. -/
lemma ContinuousTime.tendsto_lintegral_simpleFunc (h : ContinuousTime t ν)
    (ht : ∀ g, Measurable (t g)) (φ : SimpleFunc Y ℂ) :
    Tendsto (fun g => ∫⁻ y, ‖φ (t g y) - φ y‖ₑ ∂ν) (𝓝 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := φ.exists_forall_norm_le
  have hA : ∀ c, MeasurableSet (φ ⁻¹' {c}) := φ.measurableSet_fiber
  have hsum : Tendsto (fun g => ∑ c ∈ φ.range,
      ENNReal.ofReal (C + C) * ν (φ ⁻¹' {c} \ t g ⁻¹' (φ ⁻¹' {c}))) (𝓝 1) (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum φ.range fun c _ => ENNReal.Tendsto.const_mul
        ((tendsto_inter_iff_sdiff ht (hA c)).1 (h _ (hA c)))
        (Or.inr (ENNReal.ofReal_ne_top (r := C + C)))
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsum ε hε] with g hg
  have hp : ∀ y, ‖φ (t g y) - φ y‖ₑ ≤ ∑ c ∈ φ.range,
      (φ ⁻¹' {c} \ t g ⁻¹' (φ ⁻¹' {c})).indicator (fun _ => ENNReal.ofReal (C + C)) y := by
    intro y
    by_cases hy : φ (t g y) = φ y
    · rw [hy, sub_self, eNorm_zero]
      exact zero_le
    · have hm : y ∈ φ ⁻¹' {φ y} \ t g ⁻¹' (φ ⁻¹' {φ y}) :=
        (Set.mem_sdiff y).2 ⟨Set.mem_preimage.2 (Set.mem_singleton _), fun h' =>
          hy (Set.mem_singleton_iff.1 (Set.mem_preimage.1 (Set.mem_preimage.1 h')))⟩
      have hs := Finset.single_le_sum_of_canonicallyOrdered
        (f := fun c => (φ ⁻¹' {c} \ t g ⁻¹' (φ ⁻¹' {c})).indicator
          (fun _ => ENNReal.ofReal (C + C)) y) (φ.mem_range_self y)
      calc ‖φ (t g y) - φ y‖ₑ ≤ ENNReal.ofReal (C + C) := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal
              ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _)))
        _ = (φ ⁻¹' {φ y} \ t g ⁻¹' (φ ⁻¹' {φ y})).indicator
              (fun _ => ENNReal.ofReal (C + C)) y :=
            (Set.indicator_of_mem hm fun _ => ENNReal.ofReal (C + C)).symm
        _ ≤ _ := hs
  have hm : ∀ c, MeasurableSet (φ ⁻¹' {c} \ t g ⁻¹' (φ ⁻¹' {c})) := fun c =>
    (hA c).diff (ht g (hA c))
  have hmi : ∀ c ∈ φ.range, Measurable ((φ ⁻¹' {c} \ t g ⁻¹' (φ ⁻¹' {c})).indicator
      fun _ => ENNReal.ofReal (C + C)) := fun c _ => measurable_const.indicator (hm c)
  have hi : ∫⁻ y, ∑ c ∈ φ.range, (φ ⁻¹' {c} \ t g ⁻¹' (φ ⁻¹' {c})).indicator
      (fun _ => ENNReal.ofReal (C + C)) y ∂ν = ∑ c ∈ φ.range,
        ENNReal.ofReal (C + C) * ν (φ ⁻¹' {c} \ t g ⁻¹' (φ ⁻¹' {c})) :=
    (lintegral_finsetSum φ.range hmi).trans
      (Finset.sum_congr rfl fun c _ => lintegral_indicator_const (hm c) _)
  exact (lintegral_mono hp).trans (hi.le.trans hg)

/-- A small time moves a bounded function only a little, in the mean. -/
theorem ContinuousTime.tendsto_integral_norm_sub (h : ContinuousTime t ν)
    (ht : ∀ g, MeasurePreserving (t g) ν ν) {f : Y → ℂ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) :
    Tendsto (fun g => ∫ y, ‖f (t g y) - f y‖ ∂ν) (𝓝 1) (𝓝 0) := by
  have key : Tendsto (fun g => ∫⁻ y, ‖f (t g y) - f y‖ₑ ∂ν) (𝓝 1) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have h4 : 0 < ε / 2 / 2 := ENNReal.half_pos h2.ne'
    have hfL : MemLp f 1 ν :=
      MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hb)
    obtain ⟨φ, hφ, -⟩ := hfL.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top h4.ne'
    have hs : AEStronglyMeasurable (f - ⇑φ) ν := (hf.sub φ.measurable).aestronglyMeasurable
    have hφ' : ∫⁻ y, ‖f y - φ y‖ₑ ∂ν ≤ ε / 2 / 2 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hs] at hφ
      exact hφ.le
    have hm1 : Measurable fun y => ‖f y - φ y‖ₑ := (hf.sub φ.measurable).eNorm
    filter_upwards [ENNReal.tendsto_nhds_zero.1
      (h.tendsto_lintegral_simpleFunc (fun g => (ht g).measurable) φ) (ε / 2) h2] with g hg
    have hm2 : Measurable fun y => ‖f (t g y) - φ (t g y)‖ₑ := hm1.comp (ht g).measurable
    have hc : ∫⁻ y, ‖f (t g y) - φ (t g y)‖ₑ ∂ν = ∫⁻ y, ‖f y - φ y‖ₑ ∂ν :=
      (ht g).lintegral_comp hm1
    have hp : ∀ y, ‖f (t g y) - f y‖ₑ ≤
        ‖f y - φ y‖ₑ + ‖f (t g y) - φ (t g y)‖ₑ + ‖φ (t g y) - φ y‖ₑ := by
      intro y
      have e : f (t g y) - f y =
          (f (t g y) - φ (t g y)) + (φ (t g y) - φ y) + (φ y - f y) := by ring
      have e' : ‖φ y - f y‖ₑ = ‖f y - φ y‖ₑ := eNorm_sub_rev _ _
      calc ‖f (t g y) - f y‖ₑ
          = ‖(f (t g y) - φ (t g y)) + (φ (t g y) - φ y) + (φ y - f y)‖ₑ :=
            congrArg (fun z => ‖z‖ₑ) e
        _ ≤ ‖f (t g y) - φ (t g y)‖ₑ + ‖φ (t g y) - φ y‖ₑ + ‖φ y - f y‖ₑ := eNorm_add₃_le
        _ = ‖f y - φ y‖ₑ + ‖f (t g y) - φ (t g y)‖ₑ + ‖φ (t g y) - φ y‖ₑ := by
            rw [e']
            ring
    have h3 : ∫⁻ y, (‖f y - φ y‖ₑ + ‖f (t g y) - φ (t g y)‖ₑ + ‖φ (t g y) - φ y‖ₑ) ∂ν =
        ∫⁻ y, (‖f y - φ y‖ₑ + ‖f (t g y) - φ (t g y)‖ₑ) ∂ν +
          ∫⁻ y, ‖φ (t g y) - φ y‖ₑ ∂ν := lintegral_add_left (hm1.add hm2) _
    have h3' : ∫⁻ y, (‖f y - φ y‖ₑ + ‖f (t g y) - φ (t g y)‖ₑ) ∂ν =
        ∫⁻ y, ‖f y - φ y‖ₑ ∂ν + ∫⁻ y, ‖f (t g y) - φ (t g y)‖ₑ ∂ν := lintegral_add_left hm1 _
    calc ∫⁻ y, ‖f (t g y) - f y‖ₑ ∂ν
        ≤ ∫⁻ y, (‖f y - φ y‖ₑ + ‖f (t g y) - φ (t g y)‖ₑ + ‖φ (t g y) - φ y‖ₑ) ∂ν :=
          lintegral_mono hp
      _ = ∫⁻ y, ‖f y - φ y‖ₑ ∂ν + ∫⁻ y, ‖f (t g y) - φ (t g y)‖ₑ ∂ν +
            ∫⁻ y, ‖φ (t g y) - φ y‖ₑ ∂ν := by rw [h3, h3']
      _ ≤ ε / 2 / 2 + ε / 2 / 2 + ε / 2 :=
          add_le_add (add_le_add hφ' (hc.le.trans hφ')) hg
      _ = ε := by rw [ENNReal.add_halves, ENNReal.add_halves]
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp key
  rw [ENNReal.toReal_zero] at hr
  exact hr.congr fun g => (integral_norm_eq_lintegral_eNorm
    ((hf.comp (ht g).measurable).sub hf).aestronglyMeasurable).symm

/-! ### Factors -/

omit [IsProbabilityMeasure ν] in
/-- A set in a factor and its preimage lose the same. -/
lemma map_inter_preimage {Z : Type*} [MeasurableSpace Z] {π : Y → Z} (hπ : Measurable π)
    {T : Y → Y} {S : Z → Z} (hS : Measurable S) (h : π ∘ T = S ∘ π) {B : Set Z}
    (hB : MeasurableSet B) :
    ν.map π (B ∩ S ⁻¹' B) = ν (π ⁻¹' B ∩ T ⁻¹' (π ⁻¹' B)) := by
  have e : π ⁻¹' (S ⁻¹' B) = T ⁻¹' (π ⁻¹' B) := by
    ext y
    have hy : π (T y) = S (π y) := congrFun h y
    simp only [Set.mem_preimage, hy]
  rw [Measure.map_apply hπ (hB.inter (hS hB)), Set.preimage_inter, e]

/-- A factor of a continuous system is continuous. -/
theorem ContinuousTime.map (h : ContinuousTime t ν) {Z : Type*} [MeasurableSpace Z]
    {π : Y → Z} (hπ : Measurable π) {s : Γ → Z → Z} (hsm : ∀ g, Measurable (s g))
    (hs : ∀ g, π ∘ t g = s g ∘ π) : ContinuousTime s (ν.map π) := by
  intro B hB
  have h' := h _ (hπ hB)
  rw [Measure.map_apply hπ hB]
  exact h'.congr fun g => (map_inter_preimage hπ (hsm g) (hs g) hB).symm

/-- If factors that are continuous generate the σ-algebra, the system is continuous.
The sets `A` with `ν (A ∩ (t g)⁻¹ A) → ν A` form a σ-algebra. -/
theorem ContinuousTime.of_generate (ht : ∀ g, MeasurePreserving (t g) ν ν)
    {J : Type*} {Z : J → Type*} [∀ j, MeasurableSpace (Z j)] {π : ∀ j, Y → Z j}
    (hπ : ∀ j, Measurable (π j)) {s : ∀ j, Γ → Z j → Z j}
    (hsm : ∀ j g, Measurable (s j g)) (hs : ∀ j g, π j ∘ t g = s j g ∘ π j)
    (hc : ∀ j, ContinuousTime (s j) (ν.map (π j)))
    (hgen : (⨆ j, MeasurableSpace.comap (π j) inferInstance) = ‹MeasurableSpace Y›) :
    ContinuousTime t ν := by
  have htm : ∀ g, Measurable (t g) := fun g => (ht g).measurable
  have key : ∀ A, MeasurableSet A →
      MeasurableSet A ∧ Tendsto (fun g => ν (A \ t g ⁻¹' A)) (𝓝 1) (𝓝 0) := by
    have hgen' : MeasurableSpace.generateFrom
        {B | ∃ j, MeasurableSet[MeasurableSpace.comap (π j) inferInstance] B} =
        ‹MeasurableSpace Y› :=
      (MeasurableSpace.measurableSpace_iSup_eq
        fun j => MeasurableSpace.comap (π j) inferInstance).symm.trans hgen
    intro A hA
    have hA' : MeasurableSet[MeasurableSpace.generateFrom
        {B | ∃ j, MeasurableSet[MeasurableSpace.comap (π j) inferInstance] B}] A :=
      hgen'.symm.le A hA
    refine MeasurableSpace.generateFrom_induction _
      (fun A _ => MeasurableSet A ∧ Tendsto (fun g => ν (A \ t g ⁻¹' A)) (𝓝 1) (𝓝 0))
      ?_ ?_ ?_ ?_ A hA'
    · intro B hB _
      obtain ⟨j, hj⟩ := Set.mem_ofPred.1 hB
      obtain ⟨B', hB', rfl⟩ := MeasurableSpace.measurableSet_comap.1 hj
      refine ⟨hπ j hB', (tendsto_inter_iff_sdiff htm (hπ j hB')).1 ?_⟩
      have h' := hc j B' hB'
      rw [Measure.map_apply (hπ j) hB'] at h'
      exact h'.congr fun g => map_inter_preimage (hπ j) (hsm j g) (hs j g) hB'
    · refine ⟨MeasurableSet.empty, tendsto_const_nhds.congr fun g => ?_⟩
      exact (measure_mono_null (fun y hy => ((Set.mem_sdiff y).1 hy).1) measure_empty).symm
    · intro B _ hB
      exact ⟨hB.1.compl, tendsto_sdiff_compl ht hB.1 hB.2⟩
    · intro B _ hB
      exact ⟨MeasurableSet.iUnion fun n => (hB n).1,
        tendsto_sdiff_iUnion (fun n => (hB n).1) fun n => (hB n).2⟩
  intro A hA
  exact (tendsto_inter_iff_sdiff htm hA).2 (key A hA).2

/-! ### Products and inverse limits -/

/-- The same time in every coordinate; used for the rolled object. -/
theorem ContinuousTime.pi {I : Type*} {ρ : Measure (I → Y)} [IsProbabilityMeasure ρ]
    (h : ContinuousTime t ν) (htm : ∀ g, Measurable (t g)) (hρ : ∀ i, ρ.map (Function.eval i) = ν)
    (ht : ∀ g, MeasurePreserving (fun (y : I → Y) i => t g (y i)) ρ ρ) :
    ContinuousTime (fun g (y : I → Y) i => t g (y i)) ρ := by
  have hc : ∀ i, ContinuousTime t (ρ.map (Function.eval i)) := fun i => by
    rw [hρ i]
    exact h
  exact ContinuousTime.of_generate (π := fun (i : I) (y : I → Y) => y i) (s := fun _ => t) ht
    (fun i => measurable_pi_apply i) (fun _ => htm) (fun _ _ => rfl) hc rfl

/-- A system inside a product, with its own time in every coordinate; used for inverse
limits. -/
theorem ContinuousTime.subtype_pi {J : Type*} {Z : J → Type*} [∀ j, MeasurableSpace (Z j)]
    {P : (∀ j, Z j) → Prop} {ρ : Measure {z // P z}} [IsProbabilityMeasure ρ]
    {t : Γ → {z // P z} → {z // P z}} (ht : ∀ g, MeasurePreserving (t g) ρ ρ)
    {s : ∀ j, Γ → Z j → Z j} (hsm : ∀ j g, Measurable (s j g))
    (hs : ∀ j g z, (t g z).1 j = s j g (z.1 j))
    (hc : ∀ j, ContinuousTime (s j) (ρ.map fun z => z.1 j)) : ContinuousTime t ρ := by
  have h1 : MeasurableSpace.comap (Subtype.val : {z // P z} → ∀ j, Z j)
      (⨆ j, MeasurableSpace.comap (fun z : ∀ j, Z j => z j) inferInstance) =
      ⨆ j, MeasurableSpace.comap (Subtype.val : {z // P z} → ∀ j, Z j)
        (MeasurableSpace.comap (fun z : ∀ j, Z j => z j) inferInstance) :=
    MeasurableSpace.comap_iSup
  have h2 : ∀ j, MeasurableSpace.comap (Subtype.val : {z // P z} → ∀ j, Z j)
      (MeasurableSpace.comap (fun z : ∀ j, Z j => z j) inferInstance) =
      MeasurableSpace.comap (fun z : {z // P z} => z.1 j) inferInstance := fun _ =>
    MeasurableSpace.comap_comp
  exact ContinuousTime.of_generate (π := fun j (z : {z // P z}) => z.1 j) ht
    (fun j => (measurable_pi_apply j).comp measurable_subtypeVal) hsm
    (fun j g => funext fun z => hs j g z) hc ((iSup_congr fun j => (h2 j).symm).trans h1.symm)

end MixingOfAllOrders
