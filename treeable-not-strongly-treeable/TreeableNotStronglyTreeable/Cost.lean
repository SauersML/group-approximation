/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Graphs

/-!
# The cost of a graph in the sense of words

`wordCost μ D` is the sum over the labels `g` of the measures of the sets `{x | D x g}`. For a free
action it is the cost of the graph, in the sense of G. Levitt and D. Gaboriau:

* `graphCost_eq_wordCost_orient`: the cost of a graphing is the cost of its orientation;
* `graphCost_graphOf_le`: the cost of the graph of `D` is at most the cost of `D`.

`mass_transport` is the mass transport principle for an action that preserves the measure.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory
open scoped ENNReal

variable {G : Type*} [Group G] [Countable G] {X : Type*} [MulAction G X] [MeasurableSpace X]
  {μ : Measure X}

/-- The cost of a graph on a measure space: half of the integral of the number of neighbours. -/
noncomputable def graphCost {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : SimpleGraph X) :
    ℝ≥0∞ :=
  (∫⁻ x, ((K.neighborSet x).encard : ℝ≥0∞) ∂μ) / 2

/-- The cost of a graph in the sense of words: the sum of the measures of its sets of edges. -/
noncomputable def wordCost {G X : Type*} [MeasurableSpace X] (μ : Measure X) (D : X → G → Prop) :
    ℝ≥0∞ := ∑' g, μ {x | D x g}

/-- **Mass transport.** The mass sent out is the mass received. -/
theorem mass_transport (hμ : Invariant G μ) {f : X → G → ℝ≥0∞} (hf : ∀ g, Measurable fun x => f x g) :
    ∫⁻ x, ∑' g, f x g ∂μ = ∫⁻ x, ∑' g, f (g⁻¹ • x) g ∂μ := by
  have h : ∀ g : G, Measurable fun x => f (g⁻¹ • x) g := fun g => (hf g).comp (hμ.measurable g⁻¹)
  rw [lintegral_tsum fun g => (hf g).aemeasurable, lintegral_tsum fun g => (h g).aemeasurable]
  exact tsum_congr fun g => ((hμ g⁻¹).lintegral_comp (hf g)).symm

omit [Group G] [Countable G] [MulAction G X] [MeasurableSpace X] in
theorem encard_eq_tsum (D : X → G → Prop) (x : X) :
    ((({g | D x g} : Set G).encard : ℕ∞) : ℝ≥0∞) =
      ∑' g, Set.indicator {x | D x g} (1 : X → ℝ≥0∞) x := by
  classical
  rw [← ENNReal.tsum_set_one, tsum_subtype {g | D x g} fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun g => ?_
  by_cases h : D x g
  · rw [Set.indicator_of_mem (show g ∈ {g | D x g} from h),
      Set.indicator_of_mem (show x ∈ {x | D x g} from h), Pi.one_apply]
  · rw [Set.indicator_of_notMem (show g ∉ {g | D x g} from h),
      Set.indicator_of_notMem (show x ∉ {x | D x g} from h)]

omit [Group G] [MulAction G X] in
theorem measurable_encard {D : X → G → Prop} (hD : ∀ g, Meas fun x => D x g) :
    Measurable fun x => ((({g | D x g} : Set G).encard : ℕ∞) : ℝ≥0∞) := by
  have e : (fun x => ((({g | D x g} : Set G).encard : ℕ∞) : ℝ≥0∞))
      = fun x => ∑' g, Set.indicator {x | D x g} (1 : X → ℝ≥0∞) x := funext (encard_eq_tsum D)
  rw [e]
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun g _ =>
    measurable_one.indicator (hD g).measurableSet

omit [Group G] [MulAction G X] in
theorem lintegral_encard {D : X → G → Prop} (hD : ∀ g, Meas fun x => D x g) :
    ∫⁻ x, ((({g | D x g} : Set G).encard : ℕ∞) : ℝ≥0∞) ∂μ = wordCost μ D := by
  rw [lintegral_congr (encard_eq_tsum D),
    lintegral_tsum fun g => (measurable_one.indicator (hD g).measurableSet).aemeasurable]
  exact tsum_congr fun g => lintegral_indicator_one (hD g).measurableSet

omit [Countable G] in
/-- The edges that arrive cost as much as the edges that leave. -/
theorem wordCost_in (hμ : Invariant G μ) {D : X → G → Prop} (hD : ∀ g, Meas fun x => D x g) :
    wordCost μ (fun x g => D (g⁻¹ • x) g) = wordCost μ D :=
  tsum_congr fun g => (hμ g⁻¹).measure_preimage (hD g).measurableSet.nullMeasurableSet

omit [Countable G] in
theorem wordCost_inv (hμ : Invariant G μ) {D : X → G → Prop} (hD : ∀ g, Meas fun x => D x g) :
    wordCost μ (fun x g => D (g • x) g⁻¹) = wordCost μ D := by
  have h1 : wordCost μ (fun x g => D (g • x) g⁻¹) = ∑' g : G, μ {x | D x g⁻¹} :=
    tsum_congr fun g => (hμ g).measure_preimage (hD g⁻¹).measurableSet.nullMeasurableSet
  rw [h1]
  exact (Equiv.inv G).tsum_eq fun g => μ {x | D x g}

omit [Group G] [Countable G] [MulAction G X] in
theorem wordCost_mono {D E : X → G → Prop} (h : ∀ x g, D x g → E x g) :
    wordCost μ D ≤ wordCost μ E :=
  tsum_le_tsum fun g => measure_mono fun x hx => h x g hx

omit [Group G] [Countable G] [MulAction G X] in
theorem wordCost_congr {D E : X → G → Prop} (h : ∀ᵐ x ∂μ, ∀ g, D x g ↔ E x g) :
    wordCost μ D = wordCost μ E :=
  tsum_congr fun g => measure_congr (by
    filter_upwards [h] with x hx
    exact propext (hx g))

/-! ### Comparison with graphs -/

theorem graphCost_graphOf_le (hμ : Invariant G μ) {T : X → G → Prop}
    (hT : ∀ g, Meas fun x => T x g) : graphCost μ (graphOf T) ≤ wordCost μ T := by
  have h1 : ∀ x, ((((graphOf T).neighborSet x).encard : ℕ∞) : ℝ≥0∞) ≤
      ((({g | T x g} : Set G).encard : ℕ∞) : ℝ≥0∞)
        + ((({g | T (g⁻¹ • x) g} : Set G).encard : ℕ∞) : ℝ≥0∞) := by
    intro x
    rw [← ENat.toENNReal_add]
    refine ENat.toENNReal_le.2 ?_
    have h2 : (graphOf T).neighborSet x ⊆
        (fun g : G => g • x) '' {g | T x g} ∪ (fun g : G => g⁻¹ • x) '' {g | T (g⁻¹ • x) g} := by
      intro y hy
      rcases ((graphOf_adj T x y).1 hy).2 with ⟨g, hg, h⟩ | ⟨g, hg, h⟩
      · exact Or.inl ⟨g, hg, h⟩
      · have h3 : g⁻¹ • x = y := by rw [← h, inv_smul_smul]
        refine Or.inr ⟨g, ?_, h3⟩
        change T (g⁻¹ • x) g
        rw [h3]
        exact hg
    exact (Set.encard_le_encard h2).trans ((Set.encard_union_le _ _).trans
      (add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _)))
  have hin : ∀ g, Meas fun x => T (g⁻¹ • x) g := fun g => (hT g).comp (hμ.measurable g⁻¹)
  have h2 : ∫⁻ x, ((((graphOf T).neighborSet x).encard : ℕ∞) : ℝ≥0∞) ∂μ ≤
      wordCost μ T + wordCost μ T := by
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left (measurable_encard hT), lintegral_encard hT,
      lintegral_encard (D := fun x g => T (g⁻¹ • x) g) hin, wordCost_in hμ hT]
  refine (ENNReal.div_le_div_right h2 2).trans ?_
  rw [ENNReal.add_div, ENNReal.add_halves]

theorem graphCost_eq_wordCost_orient (hμ : Invariant G μ) {r : X → ℝ} (hr : Measurable r)
    (hr' : Function.Injective r) (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) {K : SimpleGraph X}
    (hK : MeasurableSet {p : X × X | K.Adj p.1 p.2})
    (hreach : ∀ᵐ x ∂μ, ∀ y, K.Reachable x y ↔ ∃ g : G, g • x = y) :
    graphCost μ K = wordCost μ (orient G r K) := by
  have hD := meas_orient (G := G) hμ.measurable hr hK
  have h1 : ∀ᵐ x ∂μ, (((K.neighborSet x).encard : ℕ∞) : ℝ≥0∞) =
      ((({g | orient G r K x g} : Set G).encard : ℕ∞) : ℝ≥0∞)
        + ((({g | orient G r K (g • x) g⁻¹} : Set G).encard : ℕ∞) : ℝ≥0∞) := by
    filter_upwards [hfree, hreach] with x h2 h3
    have h4 : K.neighborSet x = (fun g : G => g • x) '' {g | K.Adj x (g • x)} := by
      ext y
      constructor
      · intro hy
        have hy' : K.Adj x y := hy
        obtain ⟨g, rfl⟩ := (h3 y).1 hy'.reachable
        exact ⟨g, hy', rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact hg
    have h5 : ({g | K.Adj x (g • x)} : Set G)
        = {g | orient G r K x g} ∪ {g | orient G r K (g • x) g⁻¹} := by
      ext g
      constructor
      · intro hg
        have hg' : K.Adj x (g • x) := hg
        rcases lt_trichotomy (r x) (r (g • x)) with h | h | h
        · exact Or.inl ⟨hg', h⟩
        · exact absurd (hr' h) hg'.ne
        · refine Or.inr ?_
          change K.Adj (g • x) (g⁻¹ • g • x) ∧ r (g • x) < r (g⁻¹ • g • x)
          rw [inv_smul_smul]
          exact ⟨hg'.symm, h⟩
      · rintro (h | h)
        · exact h.1
        · have h' : K.Adj (g • x) (g⁻¹ • g • x) := h.1
          rw [inv_smul_smul] at h'
          exact h'.symm
    have h6 : Disjoint ({g | orient G r K x g} : Set G) {g | orient G r K (g • x) g⁻¹} :=
      Set.disjoint_left.2 fun g hg hg' => orient_antisymm x g hg hg'
    have h7 : Set.InjOn (fun g : G => g • x) {g | K.Adj x (g • x)} :=
      fun g _ h _ e => eq_of_smul_eq h2 e
    rw [h4, h7.encard_image, h5, Set.encard_union_eq h6, ENat.toENNReal_add]
  have h2 : ∫⁻ x, (((K.neighborSet x).encard : ℕ∞) : ℝ≥0∞) ∂μ =
      wordCost μ (orient G r K) + wordCost μ (orient G r K) := by
    rw [lintegral_congr_ae h1, lintegral_add_left (measurable_encard hD), lintegral_encard hD,
      lintegral_encard (D := fun x g => orient G r K (g • x) g⁻¹)
        (fun g => (hD g⁻¹).comp (hμ.measurable g)), wordCost_inv hμ hD]
  rw [graphCost, h2, ENNReal.add_div, ENNReal.add_halves]

end TreeableNotStronglyTreeable
