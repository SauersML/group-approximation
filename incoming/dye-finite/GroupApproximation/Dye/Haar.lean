import GroupApproximation.Dye.Tower

/-!
# The odometer and the translations of the `2`-adic integers

* `ergodic_odometer`: the odometer is ergodic.
* `nullSingletonClass_of_tower`: an extension of the odometer has no atoms.
* `exists_forall_measureReal_ne_le`: a translation by a number that is divisible by a high power of
  `2` changes a given colouring only on a small set.
* `exists_measureReal_eq_le`: some translation by a multiple of `2 ^ n` moves most points to a point
  of another colour, if every colour is rare and most tiles of size `2 ^ n` have only one colour.
-/

open Filter Finset MeasureTheory TopologicalSpace
open scoped ENNReal Topology symmDiff

namespace NoQuantitativeDye

theorem haar_univ : haar Set.univ = 1 := by
  rw [← PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

instance : IsProbabilityMeasure haar := ⟨haar_univ⟩

instance : haar.IsAddHaarMeasure := by
  unfold haar
  infer_instance

instance : haar.Regular := by
  unfold haar
  infer_instance

theorem measurePreserving_add (w : ℤ_[2]) : MeasurePreserving (fun x ↦ x + w) haar haar :=
  measurePreserving_add_right haar w

theorem measurePreserving_odometer : MeasurePreserving odometer haar haar :=
  measurePreserving_add 1

theorem odometer_apply (x : ℤ_[2]) : odometer x = x + 1 := rfl

theorem odometer_iterate (q : ℕ) (x : ℤ_[2]) : odometer^[q] x = x + q :=
  map_iterate odometer (π := id) odometer_apply q x

theorem odometer_zpow (a : ℤ) (x : ℤ_[2]) : (odometer.toEquiv ^ a) x = x + a :=
  map_zpow odometer (π := id) odometer_apply a x

theorem ergodic_odometer : Ergodic odometer haar := by
  have h1 : DenseRange fun n : ℕ ↦ n • (1 : ℤ_[2]) := by
    simpa only [nsmul_one] using PadicInt.denseRange_natCast (p := 2)
  have h2 : Ergodic (fun x : ℤ_[2] ↦ 1 + x) haar := ergodic_add_left_of_denseRange_nsmul h1 haar
  have h3 : ⇑odometer = fun x : ℤ_[2] ↦ 1 + x := funext fun x ↦ by
    rw [odometer_apply, add_comm]
  rwa [h3]

/-- The tower lemma for the odometer itself. -/
theorem haar_le_of_tiles (n : ℕ) {E E' : Set ℤ_[2]} (hE : MeasurableSet E)
    (hE' : MeasurableSet E') {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ z ∂haar, pos n z = 0 →
      (cnt (2 ^ n) (fun q ↦ z + q ∈ E) : ℝ) ≤ c * cnt (2 ^ n) (fun q ↦ z + q ∈ E')) :
    haar.real E ≤ c * haar.real E' := by
  refine measureReal_le_of_tower measurePreserving_odometer (π := id) measurable_id odometer_apply n
    hE hE' hc (h.mono fun z hz h0 ↦ ?_)
  simp only [odometer_iterate]
  exact hz h0

/-- An inclusion up to a null set is enough for the measures. -/
theorem measureReal_le_of_ae {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [IsFiniteMeasure m]
    {E E' : Set Z} (h : ∀ᵐ z ∂m, z ∈ E → z ∈ E') : m.real E ≤ m.real E' := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top m E') (measure_mono_ae h)

/-! ## No atoms -/

section Atoms

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [IsProbabilityMeasure m] {T : Z ≃ᵐ Z}
  (hT : MeasurePreserving T m m) {π : Z → ℤ_[2]} (hπ : Measurable π)
  (hπT : ∀ z, π (T z) = π z + 1)

include hT hπ hπT

theorem measureReal_pos_eq_le (n p : ℕ) : m.real {z | pos n (π z) = p} ≤ (1 / 2) ^ n := by
  have hms : MeasurableSet {z | pos n (π z) = p} :=
    ((measurable_pos n).comp hπ) (measurableSet_singleton p)
  have h1 := measureReal_le_of_tower hT hπ hπT n hms (E' := Set.univ) MeasurableSet.univ
    (c := (1 / 2) ^ n) (by positivity) (Eventually.of_forall fun z h0 ↦ by
      rw [cnt_of_forall (P := fun q ↦ T^[q] z ∈ Set.univ) fun q _ ↦ Set.mem_univ _]
      push_cast
      rw [← mul_pow, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), one_pow]
      have h2 : cnt (2 ^ n) (fun q ↦ T^[q] z ∈ {z | pos n (π z) = p}) ≤ 1 := by
        refine card_le_one.2 fun q hq q' hq' ↦ ?_
        have h3 := mem_filter.1 hq
        have h4 := mem_filter.1 hq'
        have h5 : pos n (π (T^[q] z)) = p := h3.2
        have h6 : pos n (π (T^[q'] z)) = p := h4.2
        rw [map_iterate T hπT, pos_add_of_base h0 (mem_range.1 h3.1)] at h5
        rw [map_iterate T hπT, pos_add_of_base h0 (mem_range.1 h4.1)] at h6
        rw [h5, h6]
      exact_mod_cast h2)
  rwa [probReal_univ, mul_one] at h1

theorem nullSingletonClass_of_tower : NullSingletonClass m := by
  refine ⟨fun z ↦ ?_⟩
  have h1 : ∀ n : ℕ, m.real {z} ≤ (1 / 2) ^ n := fun n ↦
    (measureReal_mono (s₂ := {w | pos n (π w) = pos n (π z)})
      (Set.singleton_subset_iff.2 rfl)).trans
      (measureReal_pos_eq_le hT hπ hπT n (pos n (π z)))
  have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 : m.real {z} = 0 :=
    le_antisymm (ge_of_tendsto' h2 h1) measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 h3

end Atoms

instance : NullSingletonClass haar :=
  nullSingletonClass_of_tower measurePreserving_odometer (π := id) measurable_id odometer_apply

/-! ## Translations by small elements -/

/-- Translations by small elements change a colouring only on a small set. -/
theorem exists_forall_measureReal_ne_le {L : ℤ_[2] → ℕ} (hL : Measurable L) {N : ℕ}
    (hN : ∀ x, L x < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀, ∀ w : ℤ_[2], pos n w = 0 → haar.real {x | L x ≠ L (x + w)} ≤ ε := by
  let f : C(ℤ_[2] × ℤ_[2], ℤ_[2]) := ⟨fun p ↦ p.2 + p.1, by fun_prop⟩
  have hf : ∀ w : ℤ_[2], ⇑(f.curry w) = fun x ↦ x + w := fun w ↦ rfl
  have h1 : ∀ l, Tendsto (fun w : ℤ_[2] ↦ haar (((fun x ↦ x + w) ⁻¹' (L ⁻¹' {l})) ∆
      ((fun x ↦ x + 0) ⁻¹' (L ⁻¹' {l})))) (𝓝 0) (𝓝 0) := by
    intro l
    have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := haar) (ν := haar)
      (l := 𝓝 (0 : ℤ_[2])) (f := ⇑f.curry) (g := f.curry 0) (s := L ⁻¹' {l})
      (f.curry.continuous.tendsto 0)
      (Eventually.of_forall fun w ↦ by rw [hf]; exact measurePreserving_add w)
      (by rw [hf]; exact measurePreserving_add 0)
      (hL (measurableSet_singleton l)).nullMeasurableSet (measure_ne_top _ _)
    simpa only [hf] using h
  have h2 : Tendsto (fun w : ℤ_[2] ↦ ∑ l ∈ range N, haar (((fun x ↦ x + w) ⁻¹' (L ⁻¹' {l})) ∆
      ((fun x ↦ x + 0) ⁻¹' (L ⁻¹' {l})))) (𝓝 0) (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (range N) fun l _ ↦ h1 l
  have h3 := h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ (y := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨n₀, fun n hn w hw ↦ ?_⟩
  have h5 : dist w 0 < δ := by
    have h6 := dist_le_of_pos_eq (n := n) (x := w) (y := 0) (by
      rw [hw, eq_comm, pos_eq_zero_iff, map_zero])
    refine (h6.trans ?_).trans_lt hn₀
    rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h4' : ∑ l ∈ range N, haar (((fun x ↦ x + w) ⁻¹' (L ⁻¹' {l})) ∆
      ((fun x ↦ x + 0) ⁻¹' (L ⁻¹' {l}))) < ENNReal.ofReal ε := h4 h5
  have h7 : haar {x | L x ≠ L (x + w)} ≤ ENNReal.ofReal ε := by
    refine le_trans ?_ h4'.le
    refine le_trans (measure_mono fun x (hx : L x ≠ L (x + w)) ↦ ?_)
      (measure_biUnion_finset_le (range N) _)
    refine Set.mem_iUnion₂.2 ⟨L x, mem_range.2 (hN x),
      Set.mem_symmDiff.2 (Or.inr ⟨?_, fun h ↦ hx (Eq.symm h)⟩)⟩
    change L (x + 0) = L x
    rw [add_zero]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε.le h7

/-! ## Averaging over the multiples of `2 ^ n` -/

/-- If every colour is rare and most points have the colour of the first point of their tile of size
`2 ^ n`, then some translation by a multiple of `2 ^ n` moves most points to another colour. -/
theorem exists_measureReal_eq_le {L : ℤ_[2] → ℕ} (hL : Measurable L) (n : ℕ) {η κ : ℝ}
    (hη : ∀ l, haar.real {x | L x = l} ≤ η)
    (hκ : haar.real {x | L (base n x) ≠ L x} ≤ κ) :
    ∃ w : ℤ_[2], pos n w = 0 ∧ haar.real {x | L x = L (x + w)} ≤ η + 3 * κ := by
  have hη0 : 0 ≤ η := measureReal_nonneg.trans (hη 0)
  have hκ0 : 0 ≤ κ := measureReal_nonneg.trans hκ
  -- the colour of the first point of the tile
  set L' : ℤ_[2] → ℕ := fun x ↦ L (base n x)
  have hL'm : Measurable L' := hL.comp (measurable_base n)
  have hshift : Measurable fun p : ℤ_[2] × ℤ_[2] ↦ p.1 + 2 ^ n * p.2 := by
    have h : Continuous fun p : ℤ_[2] × ℤ_[2] ↦ p.1 + 2 ^ n * p.2 := by fun_prop
    exact h.measurable
  have hL'le : ∀ l, haar {x | L' x = l} ≤ ENNReal.ofReal (η + κ) := by
    intro l
    have h1 : haar.real {x | L' x = l} ≤ η + κ := by
      refine le_trans (measureReal_mono (s₂ := {x | L x = l} ∪ {x | L (base n x) ≠ L x}) ?_)
        ((measureReal_union_le _ _).trans (add_le_add (hη l) hκ))
      intro x (hx : L (base n x) = l)
      by_cases h : L (base n x) = L x
      · exact Or.inl (h.symm.trans hx)
      · exact Or.inr h
    rw [← ENNReal.ofReal_toReal (measure_ne_top haar {x | L' x = l})]
    exact ENNReal.ofReal_le_ofReal h1
  -- the colour of a random tile
  have hrow : ∀ l x, haar {z | L' (x + 2 ^ n * z) = l} = haar {z | L (2 ^ n * z) = l} := by
    intro l x
    obtain ⟨y, hy⟩ := exists_eq_two_pow_mul (pos_base n x)
    have h1 : {z | L' (x + 2 ^ n * z) = l} = (fun z ↦ z + y) ⁻¹' {z | L (2 ^ n * z) = l} := by
      ext z
      have h2 : base n (x + 2 ^ n * z) = 2 ^ n * (z + y) := by
        rw [base_add_of_pos_eq_zero x (pos_two_pow_mul n z), hy]
        ring
      change L (base n (x + 2 ^ n * z)) = l ↔ L (2 ^ n * (z + y)) = l
      rw [h2]
    have h3 : MeasurableSet {z : ℤ_[2] | L (2 ^ n * z) = l} := by
      have h : Continuous fun z : ℤ_[2] ↦ 2 ^ n * z := by fun_prop
      exact (hL.comp h.measurable) (measurableSet_singleton l)
    rw [h1, (measurePreserving_add y).measure_preimage h3.nullMeasurableSet]
  have hcol : ∀ l, haar {z | L (2 ^ n * z) = l} ≤ ENNReal.ofReal (η + κ) := by
    intro l
    have hP : MeasurableSet {p : ℤ_[2] × ℤ_[2] | L' (p.1 + 2 ^ n * p.2) = l} :=
      (hL'm.comp hshift) (measurableSet_singleton l)
    have h1 := Measure.prod_apply (μ := haar) (ν := haar) hP
    have h2 := Measure.prod_apply_symm (μ := haar) (ν := haar) hP
    have h3 : ∀ x : ℤ_[2], haar (Prod.mk x ⁻¹' {p : ℤ_[2] × ℤ_[2] |
        L' (p.1 + 2 ^ n * p.2) = l}) = haar {z | L (2 ^ n * z) = l} := hrow l
    have h4 : ∀ z : ℤ_[2], haar ((fun x ↦ (x, z)) ⁻¹' {p : ℤ_[2] × ℤ_[2] |
        L' (p.1 + 2 ^ n * p.2) = l}) = haar {x | L' x = l} := fun z ↦
      (measurePreserving_add (2 ^ n * z)).measure_preimage
        (s := {x | L' x = l}) (hL'm (measurableSet_singleton l)).nullMeasurableSet
    rw [lintegral_congr h3, lintegral_const, measure_univ, mul_one] at h1
    rw [lintegral_congr h4, lintegral_const, measure_univ, mul_one] at h2
    rw [← h1, h2]
    exact hL'le l
  -- the pairs of points with the same colour
  have hA : MeasurableSet {p : ℤ_[2] × ℤ_[2] | L' p.1 = L' (p.1 + 2 ^ n * p.2)} :=
    measurableSet_eq_fun (hL'm.comp measurable_fst) (hL'm.comp hshift)
  have h1 := Measure.prod_apply (μ := haar) (ν := haar) hA
  have h2 := Measure.prod_apply_symm (μ := haar) (ν := haar) hA
  have h3 : haar.prod haar {p : ℤ_[2] × ℤ_[2] | L' p.1 = L' (p.1 + 2 ^ n * p.2)} ≤
      ENNReal.ofReal (η + κ) := by
    rw [h1]
    calc ∫⁻ x, haar (Prod.mk x ⁻¹' {p : ℤ_[2] × ℤ_[2] | L' p.1 = L' (p.1 + 2 ^ n * p.2)}) ∂haar
        ≤ ∫⁻ _, ENNReal.ofReal (η + κ) ∂haar := by
          refine lintegral_mono fun x ↦ ?_
          have h4 : Prod.mk x ⁻¹' {p : ℤ_[2] × ℤ_[2] | L' p.1 = L' (p.1 + 2 ^ n * p.2)} =
              {z | L' (x + 2 ^ n * z) = L' x} := by
            ext z
            exact eq_comm
          change haar (Prod.mk x ⁻¹' _) ≤ _
          rw [h4, hrow]
          exact hcol _
      _ = ENNReal.ofReal (η + κ) := by rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨z, hz⟩ := exists_le_lintegral (μ := haar) (f := fun z ↦ haar ((fun x ↦ (x, z)) ⁻¹'
    {p : ℤ_[2] × ℤ_[2] | L' p.1 = L' (p.1 + 2 ^ n * p.2)}))
    (measurable_measure_prodMk_right hA).aemeasurable
  rw [← h2] at hz
  have h5 : haar.real {x | L' x = L' (x + 2 ^ n * z)} ≤ η + κ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hη0 hκ0) (hz.trans h3)
  refine ⟨2 ^ n * z, pos_two_pow_mul n z, ?_⟩
  have hB : MeasurableSet {x | L (base n x) ≠ L x} :=
    (measurableSet_eq_fun hL'm hL).compl
  have h6 : haar.real ((fun x ↦ x + 2 ^ n * z) ⁻¹' {x | L (base n x) ≠ L x}) ≤ κ := by
    rw [(measurePreserving_add (2 ^ n * z)).measureReal_preimage hB.nullMeasurableSet]
    exact hκ
  have h7 : haar.real {x | L x = L (x + 2 ^ n * z)} ≤
      haar.real (({x | L' x = L' (x + 2 ^ n * z)} ∪ {x | L (base n x) ≠ L x}) ∪
        (fun x ↦ x + 2 ^ n * z) ⁻¹' {x | L (base n x) ≠ L x}) := by
    refine measureReal_mono fun x (hx : L x = L (x + 2 ^ n * z)) ↦ ?_
    by_cases h8 : L (base n x) = L x
    · by_cases h9 : L (base n (x + 2 ^ n * z)) = L (x + 2 ^ n * z)
      · exact Or.inl (Or.inl ((h8.trans hx).trans h9.symm))
      · exact Or.inr h9
    · exact Or.inl (Or.inr h8)
  have h8 := measureReal_union_le (μ := haar) ({x | L' x = L' (x + 2 ^ n * z)} ∪
    {x | L (base n x) ≠ L x}) ((fun x ↦ x + 2 ^ n * z) ⁻¹' {x | L (base n x) ≠ L x})
  have h9 := measureReal_union_le (μ := haar) {x | L' x = L' (x + 2 ^ n * z)}
    {x | L (base n x) ≠ L x}
  linarith

end NoQuantitativeDye
