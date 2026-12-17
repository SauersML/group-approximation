/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Cost

/-!
# Sizes of classes, complete sets, and pushing edges

A countable group `G` acts on a space with a finite measure and preserves it. `S : Z → G → Prop` is a
measurable relation inside the orbits (`IsSubrel`).

* `size S z` is the number of elements in the class of `z`, and `kappa μ S` is the integral of
  `1 / size S`. If all classes are finite, it is the measure of a set with one point in each class.
* `kappa_le_of_complete`: a set that meets every class has measure at least `kappa μ S`;
  `measure_le_kappa`: a set that meets every class in at most one point has measure at most
  `kappa μ S`.
* `exists_complete`: there are sets that meet every class and whose measure is nearly `kappa μ S`.
  Take the points whose value under an injective function is nearly minimal in their class.
* `push E m`: the graph `E` after every point `z` was moved to `m z • z`; it does not cost more than
  `E`.

These are the first steps of the compression lemma in OpenAI, *A group without fixed price* (2026),
Section 3; the ideas are due to G. Levitt and D. Gaboriau.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory Filter
open scoped ENNReal Topology

variable {G : Type*} [Group G] {Z : Type*} [MulAction G Z]

/-! ### Relations inside the orbits -/

theorem IsSubrel.smul_iff {S : Z → G → Prop} (hS : IsSubrel S) {z : Z} {h : G} (h1 : S z h) (g : G) :
    S (h • z) g ↔ S z (g * h) := by
  constructor
  · exact fun h2 => hS.mul h1 h2
  · intro h2
    have h3 : S (h⁻¹ • h • z) (g * h) := by rwa [inv_smul_smul]
    have h4 := hS.mul (hS.inv h1) h3
    rwa [mul_inv_cancel_right] at h4

theorem IsSubrel.symm_iff {S : Z → G → Prop} (hS : IsSubrel S) (z : Z) (h : G) :
    S (h⁻¹ • z) h ↔ S z h⁻¹ := by
  constructor
  · intro h1
    have h2 := hS.inv h1
    rwa [smul_inv_smul] at h2
  · intro h1
    have h2 := hS.inv h1
    rwa [inv_inv] at h2

/-- A relation after every point `z` was moved to `m z • z`. -/
theorem IsSubrel.conj {P : Z → G → Prop} (hP : IsSubrel P) (m : Z → G) :
    IsSubrel fun z g => P (m z • z) (m (g • z) * g * (m z)⁻¹) where
  one z := by
    have h : m ((1 : G) • z) * 1 * (m z)⁻¹ = 1 := by rw [one_smul, mul_one, mul_inv_cancel]
    rw [h]
    exact hP.one _
  mul := by
    intro z g h h1 h2
    have e1 : (m (h • z) * h * (m z)⁻¹) • m z • z = m (h • z) • h • z := by
      rw [mul_smul, inv_smul_smul, mul_smul]
    have h3 := hP.mul h1 (by rw [e1]; exact h2)
    have e2 : m (g • h • z) * g * (m (h • z))⁻¹ * (m (h • z) * h * (m z)⁻¹)
        = m ((g * h) • z) * (g * h) * (m z)⁻¹ := by
      rw [mul_smul]
      group
    rwa [e2] at h3
  inv := by
    intro z h h1
    have e1 : (m (h • z) * h * (m z)⁻¹) • m z • z = m (h • z) • h • z := by
      rw [mul_smul, inv_smul_smul, mul_smul]
    have h2 := hP.inv h1
    have e2 : (m (h • z) * h * (m z)⁻¹)⁻¹ = m (h⁻¹ • h • z) * h⁻¹ * (m (h • z))⁻¹ := by
      rw [inv_smul_smul]
      group
    rwa [e1, e2] at h2

/-! ### Sizes -/

/-- The number of elements of the class of `z`. -/
noncomputable def size (S : Z → G → Prop) (z : Z) : ℝ≥0∞ := ((({g | S z g} : Set G).encard : ℕ∞))

omit [Group G] [MulAction G Z] in
theorem size_eq_tsum (S : Z → G → Prop) (z : Z) :
    size S z = ∑' g, Set.indicator {z | S z g} (1 : Z → ℝ≥0∞) z := encard_eq_tsum S z

theorem size_smul {S : Z → G → Prop} (hS : IsSubrel S) {z : Z} {h : G} (h1 : S z h) :
    size S (h • z) = size S z := by
  have e : ({g | S (h • z) g} : Set G) = (fun g => g * h) ⁻¹' {g | S z g} := by
    ext g
    exact hS.smul_iff h1 g
  have h2 : (({g | S (h • z) g} : Set G).encard) = ({g | S z g} : Set G).encard := by
    rw [e]
    exact Set.encard_preimage_of_bijective (Equiv.mulRight h).bijective _
  rw [size, h2, size]

theorem one_le_size {S : Z → G → Prop} (hS : IsSubrel S) (z : Z) : 1 ≤ size S z := by
  rw [size_eq_tsum]
  have h1 : Set.indicator {z | S z 1} (1 : Z → ℝ≥0∞) z = 1 := by
    rw [Set.indicator_of_mem (show z ∈ {z | S z 1} from hS.one z), Pi.one_apply]
  exact h1.symm.le.trans (ENNReal.le_tsum (f := fun g => Set.indicator {z | S z g} (1 : Z → ℝ≥0∞) z) 1)

theorem size_ne_zero {S : Z → G → Prop} (hS : IsSubrel S) (z : Z) : size S z ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (one_le_size hS z)).ne'

variable [Countable G] [MeasurableSpace Z] {μ : Measure Z}

omit [Group G] [MulAction G Z] in
theorem measurable_size {S : Z → G → Prop} (hS : ∀ g, Meas fun z => S z g) : Measurable (size S) :=
  measurable_encard hS

/-- The integral of the reciprocal sizes of the classes. -/
noncomputable def kappa (μ : Measure Z) (S : Z → G → Prop) : ℝ≥0∞ := ∫⁻ z, (size S z)⁻¹ ∂μ

omit [Countable G] in
theorem kappa_le {S : Z → G → Prop} (hS : IsSubrel S) : kappa μ S ≤ μ Set.univ := by
  have h1 : kappa μ S ≤ ∫⁻ _, 1 ∂μ :=
    lintegral_mono fun z => ENNReal.inv_le_one.2 (one_le_size hS z)
  rwa [lintegral_one] at h1

/-- Mass transport inside the classes. -/
theorem transport_class (hμ : Invariant G μ) {S : Z → G → Prop} (hS : IsSubrel S)
    (hSm : ∀ g, Meas fun z => S z g) {b c : Z → ℝ≥0∞} (hb : Measurable b) (hc : Measurable c)
    (hc' : ∀ z h, S z h → c (h • z) = c z) :
    ∫⁻ z, ∑' h : G, Set.indicator {z | S z h} (1 : Z → ℝ≥0∞) z * (b (h • z) * c z) ∂μ
      = ∫⁻ z, size S z * (b z * c z) ∂μ := by
  rw [mass_transport hμ (f := fun z h => Set.indicator {z | S z h} (1 : Z → ℝ≥0∞) z *
    (b (h • z) * c z)) fun h => (measurable_one.indicator (hSm h).measurableSet).mul
      ((hb.comp (hμ.measurable h)).mul hc)]
  refine lintegral_congr fun z => ?_
  have h1 : ∀ h : G, Set.indicator {z | S z h} (1 : Z → ℝ≥0∞) (h⁻¹ • z) *
      (b (h • h⁻¹ • z) * c (h⁻¹ • z))
        = Set.indicator {z | S z h⁻¹} (1 : Z → ℝ≥0∞) z * (b z * c z) := by
    intro h
    rw [smul_inv_smul]
    by_cases h2 : S z h⁻¹
    · have h3 : S (h⁻¹ • z) h := (hS.symm_iff z h).2 h2
      rw [Set.indicator_of_mem (show h⁻¹ • z ∈ {z | S z h} from h3),
        Set.indicator_of_mem (show z ∈ {z | S z h⁻¹} from h2), hc' z h⁻¹ h2, Pi.one_apply,
        Pi.one_apply]
    · have h3 : ¬ S (h⁻¹ • z) h := fun h3 => h2 ((hS.symm_iff z h).1 h3)
      rw [Set.indicator_of_notMem (show h⁻¹ • z ∉ {z | S z h} from h3),
        Set.indicator_of_notMem (show z ∉ {z | S z h⁻¹} from h2), zero_mul, zero_mul]
  refine (?_ : ∑' h : G, Set.indicator {z | S z h} (1 : Z → ℝ≥0∞) (h⁻¹ • z) *
      (b (h • h⁻¹ • z) * c (h⁻¹ • z)) = size S z * (b z * c z))
  rw [tsum_congr h1, ENNReal.tsum_mul_right, size_eq_tsum]
  congr 1
  exact (Equiv.inv G).tsum_eq fun h => Set.indicator {z | S z h} (1 : Z → ℝ≥0∞) z

omit [Countable G] [MeasurableSpace Z] in
theorem size_inv_smul {S : Z → G → Prop} (hS : IsSubrel S) (z : Z) (h : G) (h1 : S z h) :
    (size S (h • z))⁻¹ = (size S z)⁻¹ := by rw [size_smul hS h1]

/-- A set that meets the classes of the points at which `φ` does not vanish has measure at least the
integral of `φ`, if `φ` is at most the reciprocal size of the class. -/
theorem lintegral_le_of_complete (hμ : Invariant G μ) {S : Z → G → Prop} (hS : IsSubrel S)
    (hSm : ∀ g, Meas fun z => S z g) {M : Z → Prop} (hM : Meas M) {φ : Z → ℝ≥0∞}
    (hφ : ∀ z, φ z ≤ (size S z)⁻¹) (hφ' : ∀ z, φ z ≠ 0 → ∃ h, S z h ∧ M (h • z)) :
    ∫⁻ z, φ z ∂μ ≤ μ {z | M z} := by
  have hb : Measurable (Set.indicator {z | M z} (1 : Z → ℝ≥0∞)) :=
    measurable_one.indicator hM.measurableSet
  have h1 := transport_class hμ hS hSm hb (measurable_size hSm).inv (size_inv_smul hS)
  have h2 : ∫⁻ z, φ z ∂μ ≤ ∫⁻ z, ∑' h : G, Set.indicator {z | S z h} (1 : Z → ℝ≥0∞) z *
      (Set.indicator {z | M z} (1 : Z → ℝ≥0∞) (h • z) * (size S z)⁻¹) ∂μ := by
    refine lintegral_mono fun z => ?_
    by_cases h3 : φ z = 0
    · rw [h3]
      exact zero_le
    · obtain ⟨h, h4, h5⟩ := hφ' z h3
      refine le_trans ?_ (ENNReal.le_tsum h)
      rw [Set.indicator_of_mem (show z ∈ {z | S z h} from h4),
        Set.indicator_of_mem (show h • z ∈ {z | M z} from h5), Pi.one_apply, Pi.one_apply, one_mul,
        one_mul]
      exact hφ z
  refine (h2.trans h1.le).trans ?_
  rw [← lintegral_indicator_one hM.measurableSet]
  refine lintegral_mono fun z => ?_
  calc size S z * (Set.indicator {z | M z} (1 : Z → ℝ≥0∞) z * (size S z)⁻¹)
      = Set.indicator {z | M z} (1 : Z → ℝ≥0∞) z * (size S z * (size S z)⁻¹) := by ring
    _ ≤ Set.indicator {z | M z} (1 : Z → ℝ≥0∞) z * 1 := by
        gcongr
        exact ENNReal.mul_inv_le_one _
    _ = Set.indicator {z | M z} (1 : Z → ℝ≥0∞) z := mul_one _

theorem kappa_le_of_complete (hμ : Invariant G μ) {S : Z → G → Prop} (hS : IsSubrel S)
    (hSm : ∀ g, Meas fun z => S z g) {M : Z → Prop} (hM : Meas M)
    (h : ∀ z, ∃ h, S z h ∧ M (h • z)) : kappa μ S ≤ μ {z | M z} :=
  lintegral_le_of_complete hμ hS hSm hM (fun _ => le_rfl) fun z _ => h z

/-- A set that meets every class in at most one point has measure at most `kappa μ S`. -/
theorem measure_le_kappa [IsFiniteMeasure μ] (hμ : Invariant G μ) {S : Z → G → Prop}
    (hS : IsSubrel S) (hSm : ∀ g, Meas fun z => S z g) {B : Z → Prop} (hB : Meas B)
    (h : ∀ z g, B z → S z g → B (g • z) → g = 1) : μ {z | B z} ≤ kappa μ S := by
  have hb : Measurable (Set.indicator {z | B z} (1 : Z → ℝ≥0∞)) :=
    measurable_one.indicator hB.measurableSet
  have hsize := measurable_size hSm
  -- each class receives mass at most once
  have key : ∀ (c : Z → ℝ≥0∞) (z : Z), ∑' h : G, Set.indicator {z | S z h} (1 : Z → ℝ≥0∞) z *
      (Set.indicator {z | B z} (1 : Z → ℝ≥0∞) (h • z) * c z) ≤ c z := by
    intro c z
    have hzero : ∀ g : G, ¬ (S z g ∧ B (g • z)) → Set.indicator {z | S z g} (1 : Z → ℝ≥0∞) z *
        (Set.indicator {z | B z} (1 : Z → ℝ≥0∞) (g • z) * c z) = 0 := by
      intro g hg
      by_cases h1 : S z g
      · have h2 : g • z ∉ {z | B z} := fun h2 => hg ⟨h1, h2⟩
        rw [Set.indicator_of_notMem h2, zero_mul, mul_zero]
      · rw [Set.indicator_of_notMem (show z ∉ {z | S z g} from h1), zero_mul]
    by_cases h1 : ∃ g, S z g ∧ B (g • z)
    · obtain ⟨g, h2, h3⟩ := h1
      rw [tsum_eq_single g fun g' hg' => hzero g' fun h4 => hg' ?_]
      · rw [Set.indicator_of_mem (show z ∈ {z | S z g} from h2),
          Set.indicator_of_mem (show g • z ∈ {z | B z} from h3), Pi.one_apply, Pi.one_apply, one_mul,
          one_mul]
      · have h5 : S (g • z) (g' * g⁻¹) := by
          rw [hS.smul_iff h2, inv_mul_cancel_right]
          exact h4.1
        have h6 : (g' * g⁻¹) • g • z = g' • z := by rw [mul_smul, inv_smul_smul]
        have h7 := h (g • z) (g' * g⁻¹) h3 h5 (by rw [h6]; exact h4.2)
        exact mul_inv_eq_one.1 h7
    · rw [tsum_congr fun g => hzero g fun h2 => h1 ⟨g, h2⟩, tsum_zero]
      exact zero_le
  -- the infinite classes do not matter
  have h1 := transport_class hμ hS hSm hb (measurable_const (a := (1 : ℝ≥0∞))) fun _ _ _ => rfl
  have h2 : ∫⁻ z, size S z * (Set.indicator {z | B z} (1 : Z → ℝ≥0∞) z * 1) ∂μ ≠ ∞ := by
    rw [← h1]
    refine ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_
    rw [← lintegral_one]
    exact lintegral_mono fun z => key (fun _ => 1) z
  have h3 := ae_lt_top (hsize.mul (hb.mul measurable_const)) h2
  have h4 := transport_class hμ hS hSm hb hsize.inv (size_inv_smul hS)
  rw [← lintegral_indicator_one hB.measurableSet]
  calc ∫⁻ z, Set.indicator {z | B z} (1 : Z → ℝ≥0∞) z ∂μ
      ≤ ∫⁻ z, size S z * (Set.indicator {z | B z} (1 : Z → ℝ≥0∞) z * (size S z)⁻¹) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h3] with z hz
        have hz' : size S z * (Set.indicator {z | B z} (1 : Z → ℝ≥0∞) z * 1) < ∞ := hz
        by_cases h5 : z ∈ {z | B z}
        · rw [Set.indicator_of_mem h5, Pi.one_apply, one_mul]
          rw [Set.indicator_of_mem h5, Pi.one_apply, mul_one, mul_one] at hz'
          rw [ENNReal.mul_inv_cancel (size_ne_zero hS z) hz'.ne]
        · rw [Set.indicator_of_notMem h5]
          exact zero_le
    _ = _ := h4.symm
    _ ≤ kappa μ S := lintegral_mono fun z => key (fun z => (size S z)⁻¹) z

/-- **Small complete sets.** The points that are nearly minimal in their class. -/
theorem exists_complete [IsFiniteMeasure μ] (hμ : Invariant G μ) {r : Z → ℝ} (hr : Measurable r)
    (hr' : Function.Injective r) (hr0 : ∀ z, 0 ≤ r z) (hfree : ∀ (z : Z) (g : G), g • z = z → g = 1)
    {S : Z → G → Prop} (hS : IsSubrel S) (hSm : ∀ g, Meas fun z => S z g) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : Z → Prop, Meas M ∧ (∀ z, ∃ h, S z h ∧ M (h • z)) ∧ μ {z | M z} ≤ kappa μ S + ε := by
  have hact := hμ.measurable
  let M : ℕ → Z → Prop := fun n z => ∀ h, S z h → r z ≤ r (h • z) + 1 / ((n : ℝ) + 1)
  have hM : ∀ n, Meas (M n) := fun n => Meas.forall fun h => (hSm h).imp
    (meas_iff_measurableSet.2 (measurableSet_le hr ((hr.comp (hact h)).add_const _)))
  have hcomplete : ∀ n z, ∃ h, S z h ∧ M n (h • z) := by
    intro n z
    let A : Set ℝ := {t | ∃ h, S z h ∧ r (h • z) = t}
    have hA : A.Nonempty := ⟨_, 1, hS.one z, rfl⟩
    have hA' : BddBelow A := ⟨0, by
      rintro _ ⟨h, _, rfl⟩
      exact hr0 _⟩
    obtain ⟨_, ⟨h, h1, rfl⟩, h2⟩ := Real.lt_sInf_add_pos hA (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    refine ⟨h, h1, fun k hk => ?_⟩
    have h3 : r (k • h • z) ∈ A := ⟨k * h, hS.mul h1 hk, by rw [mul_smul]⟩
    have h4 := csInf_le hA' h3
    linarith
  let B : Z → Prop := fun z => ∀ h, S z h → r z ≤ r (h • z)
  have hB : Meas B := Meas.forall fun h => (hSm h).imp
    (meas_iff_measurableSet.2 (measurableSet_le hr (hr.comp (hact h))))
  have hBle : μ {z | B z} ≤ kappa μ S := by
    refine measure_le_kappa hμ hS hSm hB fun z g h1 h2 h3 => hfree z g (hr' ?_)
    have h4 := h3 g⁻¹ (hS.inv h2)
    rw [inv_smul_smul] at h4
    exact le_antisymm h4 (h1 g h2)
  have hinter : ⋂ n, {z | M n z} = {z | B z} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h1 h h2
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have h3 := h1 n h h2
      linarith
    · intro h1 n h h2
      have h3 := h1 h h2
      have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
  have hanti : Antitone fun n => {z | M n z} := by
    intro i j hij z hz h h1
    have h2 := hz h h1
    have h3 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := Nat.one_div_le_one_div hij
    linarith
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hM n).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter] at hlim
  have hk : kappa μ S ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ _) (kappa_le hS)
  have h1 : μ {z | B z} < kappa μ S + ε := lt_of_le_of_lt hBle (ENNReal.lt_add_right hk hε.ne')
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const h1).exists
  exact ⟨M n, hM n, hcomplete n, hn.le⟩

/-! ### Pushing edges -/

omit [Group G] [MulAction G Z] [Countable G] in
theorem tsum_fiber {α : Type*} [Countable α] {p : Z → Prop} (hp : Meas p) {f : Z → α}
    (hf : Meas f) : ∑' a, μ {z | p z ∧ f z = a} = μ {z | p z} := by
  have e : {z | p z} = ⋃ a, {z | p z ∧ f z = a} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_and_left, exists_eq', and_true]
  rw [e]
  refine (measure_iUnion ?_ fun a => hp.measurableSet.inter (hf a)).symm
  intro a b hab
  exact Set.disjoint_left.2 fun z hz hz' => hab (hz.2.symm.trans hz'.2)

/-- The graph `E` after every point `z` was moved to `m z • z`. -/
def push (E : Z → G → Prop) (m : Z → G) (z : Z) (g : G) : Prop :=
  ∃ a k : G, (E (a⁻¹ • z) k ∧ m (a⁻¹ • z) = a) ∧ m (k • a⁻¹ • z) * k * a⁻¹ = g

omit [Countable G] [MeasurableSpace Z] in
theorem push_edge {E : Z → G → Prop} (m : Z → G) {z : Z} {k : G} (h : E z k) :
    push E m (m z • z) (m (k • z) * k * (m z)⁻¹) :=
  ⟨m z, k, ⟨by rwa [inv_smul_smul], by rw [inv_smul_smul]⟩, by rw [inv_smul_smul]⟩

theorem meas_push (hact : ∀ g : G, Measurable fun z : Z => g • z) {E : Z → G → Prop}
    (hE : ∀ g, Meas fun z => E z g) {m : Z → G} (hm : Meas m) (g : G) :
    Meas fun z => push E m z g :=
  Meas.exists fun a => Meas.exists fun k =>
    (((hE k).comp (hact a⁻¹)).and ((hm.comp (hact a⁻¹)).eq (meas_const a))).and
      (((hm.comp ((hact k).comp (hact a⁻¹))).map fun b => b * k * a⁻¹).eq (meas_const g))

theorem wordCost_push_le (hμ : Invariant G μ) {E : Z → G → Prop} (hE : ∀ g, Meas fun z => E z g)
    {m : Z → G} (hm : Meas m) : wordCost μ (push E m) ≤ wordCost μ E := by
  have hact := hμ.measurable
  have h1 : ∀ g, μ {z | push E m z g} ≤
      ∑' a : G, ∑' k : G, μ {z | (E z k ∧ m z = a) ∧ m (k • z) * k * a⁻¹ = g} := by
    intro g
    have e : {z | push E m z g} = ⋃ a : G, ⋃ k : G,
        {z | (E (a⁻¹ • z) k ∧ m (a⁻¹ • z) = a) ∧ m (k • a⁻¹ • z) * k * a⁻¹ = g} := by
      ext z
      simp only [push, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [e]
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun a => ?_)
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
    have h2 : Meas fun z => (E z k ∧ m z = a) ∧ m (k • z) * k * a⁻¹ = g :=
      ((hE k).and (hm.eq (meas_const a))).and
        (((hm.comp (hact k)).map fun b => b * k * a⁻¹).eq (meas_const g))
    exact ((hμ a⁻¹).measure_preimage h2.measurableSet.nullMeasurableSet).le
  calc wordCost μ (push E m)
      ≤ ∑' g : G, ∑' a : G, ∑' k : G, μ {z | (E z k ∧ m z = a) ∧ m (k • z) * k * a⁻¹ = g} :=
        tsum_le_tsum h1
    _ = ∑' a : G, ∑' k : G, ∑' g : G, μ {z | (E z k ∧ m z = a) ∧ m (k • z) * k * a⁻¹ = g} := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun a => ENNReal.tsum_comm
    _ = ∑' a : G, ∑' k : G, μ {z | E z k ∧ m z = a} :=
        tsum_congr fun a => tsum_congr fun k => tsum_fiber ((hE k).and (hm.eq (meas_const a)))
          ((hm.comp (hact k)).map fun b => b * k * a⁻¹)
    _ = ∑' k : G, ∑' a : G, μ {z | E z k ∧ m z = a} := ENNReal.tsum_comm
    _ = wordCost μ E := tsum_congr fun k => tsum_fiber (hE k) hm

end TreeableNotStronglyTreeable
