/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# A measurable choice of functions that are unique up to null sets

For every `t` let `θ t` be a finite measure on `X`, and let `P t` be a property of maps `X → G` that
determines the map up to `θ t`-null sets. If the maps exist and `P` is measurable in a suitable
sense, then they can be chosen measurably in `t` (`exists_measurable_choice`).

The idea: fix a sequence of sets `A i` that is dense in measure for every finite measure. A map
`X → G` is a sequence of sets, one for each binary digit of its values, and each of these sets is a
limit of sets `A i`. Taking the smallest possible `i` at every step, one gets a sequence of integers,
the *code* of the map, which depends only on the map up to null sets. So the pairs `(t, c)`, where
`c` is the code of a map with the property `P t`, form a measurable set that is the graph of a
function, and the function is measurable by the theorem of Lusin and Souslin on injective images.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal symmDiff

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

/-- Codes of maps: the entry `c (k, n)` is the index of the `n`-th approximation of the `k`-th
digit. -/
abbrev Code : Type := ℕ × ℕ → ℕ

/-- One sequence of sets is dense in measure for all finite measures. -/
theorem exists_dense_seq (X : Type*) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] :
    ∃ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) ∧ ∀ (θ : Measure X) [IsFiniteMeasure θ] (E : Set X),
      MeasurableSet E → ∀ ε : ℝ≥0, 0 < ε → ∃ i, θ (E ∆ A i) < ε := by
  have hc : (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)).Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom
      (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)) := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  obtain ⟨A, hA⟩ := hc.exists_eq_range ⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩
  have hd : ∀ (θ : Measure X) [IsFiniteMeasure θ],
      θ.MeasureDense (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)) := fun θ _ =>
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite θ isSetAlgebra_generateSetAlgebra hgen
  refine ⟨A, fun i => (hd 0).measurable _ ?_, fun θ hθ E hE ε hε => ?_⟩
  · rw [hA]
    exact mem_range_self i
  · obtain ⟨t, ht, hlt⟩ := (hd θ).approx E hE (measure_ne_top θ E) ε (NNReal.coe_pos.2 hε)
    rw [hA] at ht
    obtain ⟨i, rfl⟩ := ht
    exact ⟨i, by rwa [ENNReal.ofReal_coe_nnreal] at hlt⟩

variable {T X G : Type*} [MeasurableSpace X] [MeasurableSpace G]

section Digits

variable [MeasurableSpace.CountablyGenerated G]

/-- The set where the `k`-th binary digit of the value of `f` is `1`. -/
def digitSet (f : X → G) (k : ℕ) : Set X := {x | MeasurableSpace.mapNatBool G (f x) k = true}

/-- `c` is the code of `f`: at every step the first set `A i` that is close enough is taken. -/
def IsCode (A : ℕ → Set X) (δ : ℕ → ℝ≥0) (θ : Measure X) (f : X → G) (c : Code) : Prop :=
  ∀ k n : ℕ, θ (digitSet f k ∆ A (c (k, n))) < δ n ∧
    ∀ i : ℕ, i < c (k, n) → ¬ θ (digitSet f k ∆ A i) < δ n

/-- The set that has the code `c k`. -/
def limSet (A : ℕ → Set X) (c : Code) (k : ℕ) : Set X :=
  {x | ∃ N : ℕ, ∀ i : ℕ, N ≤ i → x ∈ A (c (k, i))}

variable {A : ℕ → Set X} {δ : ℕ → ℝ≥0} {θ : Measure X} {f f' : X → G} {c c' : Code}

theorem IsCode.congr (h : f =ᵐ[θ] f') (hc : IsCode A δ θ f c) : IsCode A δ θ f' c := by
  have e : ∀ k i : ℕ, θ (digitSet f k ∆ A i) = θ (digitSet f' k ∆ A i) := by
    intro k i
    refine measure_congr ?_
    filter_upwards [h] with x hx
    change (x ∈ digitSet f k ∆ A i) ↔ (x ∈ digitSet f' k ∆ A i)
    simp only [mem_symmDiff, digitSet, mem_ofPred_eq, hx]
  intro k n
  rw [← e]
  refine ⟨(hc k n).1, fun i hi => ?_⟩
  rw [← e]
  exact (hc k n).2 i hi

theorem IsCode.unique (hc : IsCode A δ θ f c) (hc' : IsCode A δ θ f c') : c = c' := by
  funext p
  obtain ⟨k, n⟩ := p
  exact le_antisymm (not_lt.1 fun h => (hc k n).2 _ h (hc' k n).1)
    (not_lt.1 fun h => (hc' k n).2 _ h (hc k n).1)

/-- Every measurable map has a code. -/
theorem exists_isCode [IsFiniteMeasure θ] (hA : ∀ (E : Set X), MeasurableSet E → ∀ ε : ℝ≥0, 0 < ε →
    ∃ i, θ (E ∆ A i) < ε) (hδ : ∀ n, 0 < δ n) (hf : Measurable f) :
    ∃ c : Code, IsCode A δ θ f c := by
  classical
  have hm : ∀ k, MeasurableSet (digitSet f k) := fun k =>
    ((measurable_pi_apply k).comp ((MeasurableSpace.measurable_mapNatBool G).comp hf))
      (measurableSet_singleton true)
  have hex : ∀ p : ℕ × ℕ, ∃ i, θ (digitSet f p.1 ∆ A i) < δ p.2 := fun p =>
    hA _ (hm p.1) _ (hδ p.2)
  exact ⟨fun p => Nat.find (hex p), fun k n => ⟨Nat.find_spec (hex (k, n)),
    fun i hi => Nat.find_min (hex (k, n)) hi⟩⟩

/-- The digits of a map can be recovered from its code. -/
theorem IsCode.ae_mem_limSet (hδ : ∑' n, (δ n : ℝ≥0∞) ≠ ∞) (hc : IsCode A δ θ f c) :
    ∀ᵐ x ∂θ, ∀ k, x ∈ limSet A c k ↔ x ∈ digitSet f k := by
  rw [ae_all_iff]
  intro k
  have h1 : ∑' n, θ (digitSet f k ∆ A (c (k, n))) ≠ ∞ :=
    ne_top_of_le_ne_top hδ (ENNReal.tsum_le_tsum fun n => (hc k n).1.le)
  filter_upwards [ae_eventually_notMem h1] with x hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hx
  constructor
  · rintro ⟨M, hM⟩
    by_contra hcon
    exact hN (max N M) (le_max_left _ _)
      (mem_symmDiff.2 (Or.inr ⟨hM _ (le_max_right _ _), hcon⟩))
  · intro h
    refine ⟨N, fun i hi => ?_⟩
    by_contra hcon
    exact hN i hi (mem_symmDiff.2 (Or.inl ⟨h, hcon⟩))

omit [MeasurableSpace G] [MeasurableSpace.CountablyGenerated G] in
theorem measurableSet_limSet (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) :
    MeasurableSet {p : Code × X | p.2 ∈ limSet A p.1 k} := by
  have h : {p : Code × X | p.2 ∈ limSet A p.1 k} = ⋃ N : ℕ, ⋂ i : ℕ, ⋂ _ : N ≤ i, ⋃ m : ℕ,
      ({p : Code × X | p.1 (k, i) = m} ∩ {p : Code × X | p.2 ∈ A m}) := by
    ext p
    simp only [limSet, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff, exists_eq_left']
  rw [h]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun m =>
      (measurableSet_eq_fun ((measurable_pi_apply (k, i)).comp measurable_fst)
        measurable_const).inter (measurable_snd (hA m))

/-- Being the code of a map is a measurable condition. -/
theorem measurableSet_isCode [MeasurableSpace T] (hA : ∀ i, MeasurableSet (A i)) (κ : Kernel T X)
    [IsFiniteKernel κ] {L : Code × X → G} (hL : Measurable L) :
    MeasurableSet {p : T × Code | IsCode A δ (κ p.1) (fun x => L (p.2, x)) p.2} := by
  have hu : ∀ k i : ℕ, Measurable fun p : T × Code =>
      κ p.1 (digitSet (fun x => L (p.2, x)) k ∆ A i) := by
    intro k i
    have h1 : Measurable fun q : (T × Code) × X =>
        MeasurableSpace.mapNatBool G (L (q.1.2, q.2)) k :=
      (measurable_pi_apply k).comp ((MeasurableSpace.measurable_mapNatBool G).comp
        (hL.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hS : MeasurableSet
        ({q : (T × Code) × X | MeasurableSpace.mapNatBool G (L (q.1.2, q.2)) k = true} ∆
          {q : (T × Code) × X | q.2 ∈ A i}) :=
      (h1 (measurableSet_singleton true)).symmDiff (measurable_snd (hA i))
    exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.prodMkRight Code κ) hS
  have h : {p : T × Code | IsCode A δ (κ p.1) (fun x => L (p.2, x)) p.2} =
      ⋂ k : ℕ, ⋂ n : ℕ, ⋃ m : ℕ, ({p : T × Code | p.2 (k, n) = m} ∩
        ({p : T × Code | κ p.1 (digitSet (fun x => L (p.2, x)) k ∆ A m) < δ n} ∩
          ⋂ i : ℕ, ⋂ _ : i < m,
            {p : T × Code | κ p.1 (digitSet (fun x => L (p.2, x)) k ∆ A i) < δ n}ᶜ)) := by
    ext p
    simp only [IsCode, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, mem_compl_iff,
      exists_eq_left']
  rw [h]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    (measurableSet_eq_fun ((measurable_pi_apply (k, n)).comp measurable_snd)
      measurable_const).inter ((measurableSet_lt (hu k m) measurable_const).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          (measurableSet_lt (hu k i) measurable_const).compl))

end Digits

/-- One measurable map `L` decodes the codes of all maps, for all measures. -/
theorem exists_decode [StandardBorelSpace G] [Nonempty G] {A : ℕ → Set X}
    (hA : ∀ i, MeasurableSet (A i)) :
    ∃ L : Code × X → G, Measurable L ∧ ∀ (δ : ℕ → ℝ≥0) (θ : Measure X) (f : X → G) (c : Code),
      ∑' n, (δ n : ℝ≥0∞) ≠ ∞ → IsCode A δ θ f c → f =ᵐ[θ] fun x => L (c, x) := by
  classical
  obtain ⟨dec, hdec, hdec'⟩ := ((MeasurableSpace.measurable_mapNatBool G).measurableEmbedding
    (MeasurableSpace.injective_mapNatBool G)).exists_measurable_extend measurable_id
      fun _ => inferInstance
  refine ⟨fun p => dec fun k => decide (p.2 ∈ limSet A p.1 k),
    hdec.comp (measurable_pi_iff.2 fun k => measurable_to_bool ?_), fun δ θ f c hδ hc => ?_⟩
  · have h : (fun p : Code × X => decide (p.2 ∈ limSet A p.1 k)) ⁻¹' {true} =
        {p : Code × X | p.2 ∈ limSet A p.1 k} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
    rw [h]
    exact measurableSet_limSet hA k
  · filter_upwards [hc.ae_mem_limSet hδ] with x hx
    have e : (fun k => decide (x ∈ limSet A c k)) = MeasurableSpace.mapNatBool G (f x) :=
      funext fun k => by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact hx k
    change f x = dec fun k => decide (x ∈ limSet A c k)
    rw [e]
    exact (congrFun hdec' (f x)).symm

/-- **Measurable choice.** For `t ∈ T₀` let the property `P t` determine a map `X → G` up to null sets
of `θ t`, and let such a map exist. Then the maps can be chosen as `L (c t, ·)` with measurable `L`
and `c`, and `c t` depends only on `θ t` and `P t`. -/
theorem exists_measurable_choice [MeasurableSpace T] [StandardBorelSpace T]
    [MeasurableSpace.CountablyGenerated X] [StandardBorelSpace G] [Nonempty G] (θ : Kernel T X)
    [IsFiniteKernel θ] {T₀ : Set T} (hT₀ : MeasurableSet T₀) (P : T → (X → G) → Prop)
    (hP : ∀ L : Code × X → G, Measurable L →
      MeasurableSet {p : T × Code | P p.1 fun x => L (p.2, x)})
    (huniq : ∀ t ∈ T₀, ∀ f f' : X → G, Measurable f → Measurable f' → P t f → P t f' →
      f =ᵐ[θ t] f')
    (hex : ∀ t ∈ T₀, ∃ f : X → G, Measurable f ∧ P t f ∧
      ∀ f' : X → G, Measurable f' → f =ᵐ[θ t] f' → P t f') :
    ∃ (L : Code × X → G) (c : T → Code), Measurable L ∧ Measurable c ∧
      (∀ t ∈ T₀, P t fun x => L (c t, x)) ∧
      ∀ t ∈ T₀, ∀ t' ∈ T₀, θ t = θ t' → (∀ f, P t f ↔ P t' f) → c t = c t' := by
  classical
  obtain ⟨A, hA, hAd⟩ := exists_dense_seq X
  obtain ⟨δ, hδ, hδs⟩ := ENNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero ℕ
  obtain ⟨L, hL, hdec⟩ := exists_decode (G := G) hA
  have hδs' : ∑' n, (δ n : ℝ≥0∞) ≠ ∞ := ne_top_of_lt hδs
  have hLc : ∀ c : Code, Measurable fun x => L (c, x) := fun c => hL.comp measurable_prodMk_left
  let R : Set (T × Code) := {p | p.1 ∈ T₀ ∧ (P p.1 fun x => L (p.2, x)) ∧
    IsCode A δ (θ p.1) (fun x => L (p.2, x)) p.2}
  have hR : MeasurableSet R := (measurable_fst hT₀).inter
    ((hP L hL).inter (measurableSet_isCode hA θ hL))
  have hRu : ∀ (t : T) (c c' : Code), (t, c) ∈ R → (t, c') ∈ R → c = c' := by
    rintro t c c' ⟨ht, h1, h2⟩ ⟨-, h1', h2'⟩
    exact (h2.congr (huniq t ht _ _ (hLc c) (hLc c') h1 h1')).unique h2'
  have hRe : ∀ t ∈ T₀, ∃ c, (t, c) ∈ R := by
    intro t ht
    obtain ⟨f, hf, hPf, hPf'⟩ := hex t ht
    obtain ⟨c, hc⟩ := exists_isCode (hAd (θ t)) hδ hf
    have h1 := hdec δ (θ t) f c hδs' hc
    exact ⟨c, ht, hPf' _ (hLc c) h1, hc.congr h1⟩
  let c : T → Code := fun t => if h : t ∈ T₀ then (hRe t h).choose else 0
  have hcR : ∀ t ∈ T₀, (t, c t) ∈ R := by
    intro t ht
    have h1 : c t = (hRe t ht).choose := dite_eq_left ht
    rw [h1]
    exact (hRe t ht).choose_spec
  have hc0 : ∀ t ∉ T₀, c t = 0 := fun t ht => dite_eq_right ht
  refine ⟨L, c, hL, fun S hS => ?_, fun t ht => (hcR t ht).2.1, fun t ht t' ht' h1 h2 => ?_⟩
  · have h1 : c ⁻¹' S = Prod.fst '' (R ∩ Prod.snd ⁻¹' S) ∪ (T₀ᶜ ∩ {_t | (0 : Code) ∈ S}) := by
      ext t
      constructor
      · intro ht
        by_cases h : t ∈ T₀
        · exact Or.inl ⟨(t, c t), ⟨hcR t h, ht⟩, rfl⟩
        · refine Or.inr ⟨h, ?_⟩
          have h2 : c t ∈ S := ht
          rwa [hc0 t h] at h2
      · rintro (⟨⟨t', c'⟩, ⟨h2, h3⟩, rfl⟩ | ⟨h, h2⟩)
        · change c t' ∈ S
          rw [hRu t' _ c' (hcR t' h2.1) h2]
          exact h3
        · change c t ∈ S
          rw [hc0 t h]
          exact h2
    rw [h1]
    refine ((hR.inter (measurable_snd hS)).image_of_measurable_injOn measurable_fst ?_).union
      (hT₀.compl.inter (MeasurableSet.const _))
    rintro ⟨t, c₁⟩ ⟨h2, -⟩ ⟨t', c₂⟩ ⟨h3, -⟩ h4
    have h5 : t = t' := h4
    subst h5
    rw [hRu t _ _ h2 h3]
  · refine hRu t' _ _ ⟨ht', (h2 _).1 (hcR t ht).2.1, ?_⟩ (hcR t' ht')
    have h3 : IsCode A δ (θ t) (fun x => L (c t, x)) (c t) := (hcR t ht).2.2
    rwa [h1] at h3

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
