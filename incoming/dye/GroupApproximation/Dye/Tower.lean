import GroupApproximation.Dye.Position

/-!
# Averages over the tiles of an extension of the odometer

Let `T` be a measure-preserving transformation of `(Z, m)` and `π : Z → ℤ_[2]` a measurable map with
`π (T z) = π z + 1`.  Then `Z` is the disjoint union of the sets `T ^ q (B)`, `0 ≤ q < 2 ^ n`, where
`B` is the set of all `z` such that `π z` is the first point of its tile of size `2 ^ n`.  So a set
that is seen `c` times as often as another one along every tile has at most `c` times its measure
(`measureReal_le_of_tower`).  This is the only use of the measure in most of the proof.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace NoQuantitativeDye

/-! ## Counting along a tile -/

open scoped Classical in
/-- The number of the `q < n` with the property `P`. -/
noncomputable def cnt (n : ℕ) (P : ℕ → Prop) : ℕ :=
  #{q ∈ range n | P q}

/-- The number of elements of a filtered range, with any way to decide `P`. -/
theorem card_eq_cnt {n : ℕ} {P : ℕ → Prop} {_ : DecidablePred P} :
    #{q ∈ range n | P q} = cnt n P := by
  unfold cnt
  congr

theorem cnt_eq_card (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : cnt n P = #{q ∈ range n | P q} :=
  card_eq_cnt.symm

theorem cnt_le_card {n : ℕ} {P : ℕ → Prop} {s : Finset ℕ} (h : ∀ q < n, P q → q ∈ s) :
    cnt n P ≤ #s := by
  classical
  rw [cnt_eq_card]
  refine card_le_card fun q hq ↦ ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hq
  exact h q (mem_range.1 h1) h2

theorem cnt_mono {n : ℕ} {P Q : ℕ → Prop} (h : ∀ q < n, P q → Q q) : cnt n P ≤ cnt n Q := by
  classical
  rw [cnt_eq_card n Q]
  exact cnt_le_card fun q hq hP ↦ mem_filter.2 ⟨mem_range.2 hq, h q hq hP⟩

theorem cnt_congr {n : ℕ} {P Q : ℕ → Prop} (h : ∀ q < n, P q ↔ Q q) : cnt n P = cnt n Q :=
  le_antisymm (cnt_mono fun q hq ↦ (h q hq).1) (cnt_mono fun q hq ↦ (h q hq).2)

theorem cnt_le (n : ℕ) (P : ℕ → Prop) : cnt n P ≤ n :=
  (cnt_le_card fun _ hq _ ↦ mem_range.2 hq).trans_eq (card_range n)

theorem cnt_le_one {n : ℕ} {P : ℕ → Prop} (h : ∀ q < n, ∀ q' < n, P q → P q' → q = q') :
    cnt n P ≤ 1 := by
  classical
  rw [cnt_eq_card]
  refine card_le_one.2 fun q hq q' hq' ↦ ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hq
  obtain ⟨h3, h4⟩ := mem_filter.1 hq'
  exact h q (mem_range.1 h1) q' (mem_range.1 h3) h2 h4

theorem cnt_of_forall {n : ℕ} {P : ℕ → Prop} (h : ∀ q < n, P q) : cnt n P = n := by
  classical
  rw [cnt_eq_card, filter_true_of_mem fun q hq ↦ h q (mem_range.1 hq), card_range]

theorem cnt_of_forall_not {n : ℕ} {P : ℕ → Prop} (h : ∀ q < n, ¬ P q) : cnt n P = 0 := by
  classical
  rw [cnt_eq_card, filter_false_of_mem fun q hq ↦ h q (mem_range.1 hq), card_empty]

theorem cnt_pos {n q : ℕ} {P : ℕ → Prop} (hq : q < n) (h : P q) : 0 < cnt n P := by
  classical
  rw [cnt_eq_card]
  exact card_pos.2 ⟨q, mem_filter.2 ⟨mem_range.2 hq, h⟩⟩

/-! ## Powers of a measurable equivalence -/

section Powers

variable {Z : Type*} [MeasurableSpace Z] (T : Z ≃ᵐ Z)

theorem coe_zpow_natCast (n : ℕ) : ⇑(T.toEquiv ^ (n : ℤ)) = T^[n] := by
  rw [zpow_natCast]
  exact (Equiv.Perm.iterate_eq_pow T.toEquiv n).symm

theorem coe_zpow_neg_natCast (n : ℕ) : ⇑(T.toEquiv ^ (-(n : ℤ))) = T.symm^[n] := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact (Equiv.Perm.iterate_eq_pow T.toEquiv⁻¹ n).symm

theorem measurable_zpow (a : ℤ) : Measurable ⇑(T.toEquiv ^ a) := by
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [coe_zpow_natCast]
    exact T.measurable.iterate n
  · rw [coe_zpow_neg_natCast]
    exact T.symm.measurable.iterate n

theorem measurePreserving_zpow {m : Measure Z} (hT : MeasurePreserving T m m) (a : ℤ) :
    MeasurePreserving ⇑(T.toEquiv ^ a) m m := by
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [coe_zpow_natCast]
    exact hT.iterate n
  · rw [coe_zpow_neg_natCast]
    exact (hT.symm T).iterate n

theorem zpow_add_apply (a b : ℤ) (z : Z) :
    (T.toEquiv ^ (a + b)) z = (T.toEquiv ^ a) ((T.toEquiv ^ b) z) := by
  rw [zpow_add, Equiv.Perm.mul_apply]

theorem zpow_one_apply (z : Z) : (T.toEquiv ^ (1 : ℤ)) z = T z :=
  congrArg (fun e : Equiv.Perm Z ↦ e z) (zpow_one T.toEquiv)

theorem zpow_zero_apply (z : Z) : (T.toEquiv ^ (0 : ℤ)) z = z :=
  congrArg (fun e : Equiv.Perm Z ↦ e z) (zpow_zero T.toEquiv)

/-- Along the orbit of `z` the map `π` moves by the odometer. -/
theorem map_zpow {π : Z → ℤ_[2]} (hπT : ∀ z, π (T z) = π z + 1) (a : ℤ) (z : Z) :
    π ((T.toEquiv ^ a) z) = π z + a := by
  induction a using Int.induction_on with
  | zero => rw [zpow_zero_apply, Int.cast_zero, add_zero]
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add_apply, zpow_one_apply, hπT, ih]
    push_cast
    ring
  | pred n ih =>
    have h := hπT ((T.toEquiv ^ (-(n : ℤ) - 1)) z)
    rw [← zpow_one_apply T ((T.toEquiv ^ (-(n : ℤ) - 1)) z), ← zpow_add_apply T, add_sub_cancel,
      ih] at h
    rw [← add_left_inj (1 : ℤ_[2]), ← h]
    push_cast
    ring

theorem map_iterate {π : Z → ℤ_[2]} (hπT : ∀ z, π (T z) = π z + 1) (q : ℕ) (z : Z) :
    π (T^[q] z) = π z + q := by
  rw [← coe_zpow_natCast, map_zpow T hπT, Int.cast_natCast]

end Powers

/-! ## The comparison along tiles -/

section Tower

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {T : Z ≃ᵐ Z}
  (hT : MeasurePreserving T m m) {π : Z → ℤ_[2]} (hπ : Measurable π)
  (hπT : ∀ z, π (T z) = π z + 1)

include hT hπ hπT

/-- An integral is the integral, over the first points of the tiles, of the sums over the tiles. -/
theorem lintegral_eq_tower (n : ℕ) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂m =
      ∫⁻ z in {z | pos n (π z) = 0}, ∑ q ∈ range (2 ^ n), f (T^[q] z) ∂m := by
  have hms : ∀ p, MeasurableSet {z | pos n (π z) = p} := fun p ↦
    ((measurable_pos n).comp hπ) (measurableSet_singleton p)
  have hunion : (⋃ q ∈ range (2 ^ n), {z | pos n (π z) = q}) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦
      Set.mem_iUnion₂.2 ⟨pos n (π z), mem_range.2 (pos_lt n (π z)), rfl⟩
  have hdis : Set.PairwiseDisjoint (↑(range (2 ^ n))) fun q ↦ {z | pos n (π z) = q} :=
    fun q _ q' _ hne ↦ Set.disjoint_left.2 fun z (h : pos n (π z) = q)
      (h' : pos n (π z) = q') ↦ hne (h.symm.trans h')
  calc ∫⁻ z, f z ∂m = ∫⁻ z in ⋃ q ∈ range (2 ^ n), {z | pos n (π z) = q}, f z ∂m := by
        rw [hunion, setLIntegral_univ]
    _ = ∑ q ∈ range (2 ^ n), ∫⁻ z in {z | pos n (π z) = q}, f z ∂m :=
        lintegral_biUnion_finset hdis (fun q _ ↦ hms q) f
    _ = ∑ q ∈ range (2 ^ n), ∫⁻ z in {z | pos n (π z) = 0}, f (T^[q] z) ∂m := by
        refine sum_congr rfl fun q hq ↦ ?_
        have hpre : T^[q] ⁻¹' {z | pos n (π z) = q} = {z | pos n (π z) = 0} := by
          ext z
          rw [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_setOf_eq, map_iterate T hπT,
            pos_add_natCast]
          have h1 := pos_lt n (π z)
          have h2 := mem_range.1 hq
          constructor
          · intro h
            rcases lt_or_ge (pos n (π z) + q) (2 ^ n) with h3 | h3
            · rw [Nat.mod_eq_of_lt h3] at h
              omega
            · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h
              omega
          · intro h
            rw [h, zero_add, Nat.mod_eq_of_lt h2]
        rw [← hpre, (hT.iterate q).setLIntegral_comp_preimage (hms q) hf]
    _ = _ := (lintegral_finsetSum _ fun q _ ↦ hf.comp (hT.iterate q).measurable).symm

/-- **Comparison along tiles.**  If on almost every tile of size `2 ^ n` there are at most `c` times
as many points of `E` as points of `E'`, then `m E ≤ c * m E'`. -/
theorem measureReal_le_of_tower [IsFiniteMeasure m] (n : ℕ) {E E' : Set Z} (hE : MeasurableSet E)
    (hE' : MeasurableSet E') {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ z ∂m, pos n (π z) = 0 →
      (cnt (2 ^ n) (fun q ↦ T^[q] z ∈ E) : ℝ) ≤ c * cnt (2 ^ n) (fun q ↦ T^[q] z ∈ E')) :
    m.real E ≤ c * m.real E' := by
  have key : ∀ (E : Set Z) (z : Z), ∑ q ∈ range (2 ^ n), E.indicator (1 : Z → ℝ≥0∞) (T^[q] z) =
      (cnt (2 ^ n) (fun q ↦ T^[q] z ∈ E) : ℝ≥0∞) := by
    classical
    intro E z
    rw [cnt_eq_card, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    by_cases hq : T^[q] z ∈ E
    · rw [Set.indicator_of_mem hq, if_pos hq, Pi.one_apply, Nat.cast_one]
    · rw [Set.indicator_of_notMem hq, if_neg hq, Nat.cast_zero]
  have hm : Measurable (E'.indicator (1 : Z → ℝ≥0∞)) := measurable_one.indicator hE'
  have hle : m E ≤ ENNReal.ofReal c * m E' := by
    calc m E = ∫⁻ z, E.indicator (1 : Z → ℝ≥0∞) z ∂m := (lintegral_indicator_one hE).symm
      _ = ∫⁻ z in {z | pos n (π z) = 0},
            ∑ q ∈ range (2 ^ n), E.indicator (1 : Z → ℝ≥0∞) (T^[q] z) ∂m :=
          lintegral_eq_tower hT hπ hπT n (measurable_one.indicator hE)
      _ ≤ ∫⁻ z in {z | pos n (π z) = 0},
            ∑ q ∈ range (2 ^ n), ENNReal.ofReal c * E'.indicator (1 : Z → ℝ≥0∞) (T^[q] z) ∂m := by
          refine setLIntegral_mono_ae ?_ ?_
          · exact (Finset.measurable_fun_sum _ fun q _ ↦
              (hm.comp (hT.iterate q).measurable).const_mul _).aemeasurable
          · filter_upwards [h] with z hz h0
            rw [← mul_sum, key, key]
            have h2 := ENNReal.ofReal_le_ofReal (hz h0)
            rwa [ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h2
      _ = ∫⁻ z, ENNReal.ofReal c * E'.indicator (1 : Z → ℝ≥0∞) z ∂m :=
          (lintegral_eq_tower hT hπ hπT n
            (f := fun z ↦ ENNReal.ofReal c * E'.indicator (1 : Z → ℝ≥0∞) z)
            (hm.const_mul _)).symm
      _ = ENNReal.ofReal c * m E' := by
          rw [lintegral_const_mul _ hm, lintegral_indicator_one hE']
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top m E')) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2
  rw [measureReal_def, measureReal_def]
  exact h2

/-- Equal proportions along tiles give the same proportion of the measures. -/
theorem measureReal_eq_of_tower [IsFiniteMeasure m] (n : ℕ) {E E' : Set Z} (hE : MeasurableSet E)
    (hE' : MeasurableSet E') {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ z ∂m, pos n (π z) = 0 →
      (cnt (2 ^ n) (fun q ↦ T^[q] z ∈ E) : ℝ) = c * cnt (2 ^ n) (fun q ↦ T^[q] z ∈ E')) :
    m.real E = c * m.real E' := by
  refine le_antisymm (measureReal_le_of_tower hT hπ hπT n hE hE' hc.le
    (h.mono fun z hz h0 ↦ (hz h0).le)) ?_
  have h1 := measureReal_le_of_tower hT hπ hπT n hE' hE (inv_nonneg.2 hc.le)
    (h.mono fun z hz h0 ↦ by rw [hz h0, inv_mul_cancel_left₀ hc.ne'])
  calc c * m.real E' ≤ c * (c⁻¹ * m.real E) := mul_le_mul_of_nonneg_left h1 hc.le
    _ = m.real E := mul_inv_cancel_left₀ hc.ne' _

/-- The first `a` positions of the tiles of size `2 ^ n` have measure at most `a / 2 ^ n`. -/
theorem measureReal_pos_lt_le [IsProbabilityMeasure m] (n a : ℕ) :
    m.real {z | pos n (π z) < a} ≤ a / 2 ^ n := by
  have h1 := measureReal_le_of_tower hT hπ hπT n (E := {z | pos n (π z) < a}) (E' := Set.univ)
    (((measurable_pos n).comp hπ) (measurableSet_Iio (a := a))) MeasurableSet.univ
    (c := a / 2 ^ n) (by positivity) (Filter.Eventually.of_forall fun z h0 ↦ by
      rw [cnt_of_forall (P := fun q ↦ T^[q] z ∈ Set.univ) fun q _ ↦ Set.mem_univ _]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity)]
      have h2 : cnt (2 ^ n) (fun q ↦ T^[q] z ∈ {z | pos n (π z) < a}) ≤ #(range a) := by
        refine cnt_le_card fun q hq hmem ↦ ?_
        have h3 : pos n (π (T^[q] z)) < a := hmem
        rw [map_iterate T hπT, pos_add_of_base h0 hq] at h3
        exact mem_range.2 h3
      rw [card_range] at h2
      exact_mod_cast h2)
  rwa [probReal_univ, mul_one] at h1

/-- The last `a` positions of the tiles of size `2 ^ n` have measure at most `a / 2 ^ n`. -/
theorem measureReal_le_pos_add_le [IsProbabilityMeasure m] (n a : ℕ) :
    m.real {z | 2 ^ n ≤ pos n (π z) + a} ≤ a / 2 ^ n := by
  have hms : MeasurableSet {z | 2 ^ n ≤ pos n (π z) + a} :=
    ((measurable_pos n).comp hπ) (MeasurableSet.of_discrete (s := {p : ℕ | 2 ^ n ≤ p + a}))
  have h1 := measureReal_le_of_tower hT hπ hπT n hms (E' := Set.univ) MeasurableSet.univ
    (c := a / 2 ^ n) (by positivity) (Filter.Eventually.of_forall fun z h0 ↦ by
      rw [cnt_of_forall (P := fun q ↦ T^[q] z ∈ Set.univ) fun q _ ↦ Set.mem_univ _]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity)]
      have h2 : cnt (2 ^ n) (fun q ↦ T^[q] z ∈ {z | 2 ^ n ≤ pos n (π z) + a}) ≤
          #(Ico (2 ^ n - a) (2 ^ n)) := by
        refine cnt_le_card fun q hq hmem ↦ ?_
        have h3 : 2 ^ n ≤ pos n (π (T^[q] z)) + a := hmem
        rw [map_iterate T hπT, pos_add_of_base h0 hq] at h3
        exact mem_Ico.2 ⟨by omega, hq⟩
      rw [Nat.card_Ico] at h2
      have h5 : cnt (2 ^ n) (fun q ↦ T^[q] z ∈ {z | 2 ^ n ≤ pos n (π z) + a}) ≤ a := by omega
      exact_mod_cast h5)
  rwa [probReal_univ, mul_one] at h1

end Tower

end NoQuantitativeDye
