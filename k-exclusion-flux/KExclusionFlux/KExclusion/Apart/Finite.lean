/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.UpperLower.Basic

set_option autoImplicit false

/-!
# Two events that happen at disjoint places

`ω : I → X` has independent coordinates. A finite set `J` of coordinates *forces* an event `A` at
`ω`, if every `ω'` that agrees with `ω` on `J` is in `A` (`Forces`). Two events happen *apart* at
`ω`, if disjoint sets of coordinates force them (`Apart`). For two events that both prefer small
values the probability that they happen apart is at most the product of their probabilities
(`measure_apart_le`). This is the inequality of J. van den Berg and H. Kesten, *Inequalities with
applications to percolation and reliability*, J. Appl. Probab. 22 (1985), 556-569.

## The proof

It is the splitting method of van den Berg and Kesten: one coordinate after the other is exchanged.
Give every coordinate two independent values.
The first event always reads the first value. The second event reads the second value at the
coordinates of a set `S` and the first value elsewhere, and the two forcing sets may meet in `S`
(`Halfway`). For the empty set `S` this is the event that both happen apart, and for the full set
`S` the two events are independent. So it is enough that the probability does not fall if one
coordinate `i` is added to `S`.

Fix all values except the two at `i`. For each pair of forcing sets the event is a lower set of the
first value at `i` alone, and of two lower sets of a line one contains the other. So the union over
all pairs has the probability of a single pair, up to a limit (`Directed.measure_iUnion`). For one
pair at most one of the two sets contains `i`. If it is the first one, or none, nothing changes when
`i` is added to `S`. If it is the second one, the two values at `i` change their roles.
-/

@[expose] public section

open MeasureTheory Set Function

namespace KExclusionFlux.KExclusion

variable {I X : Type*}

/-! ### Forcing sets -/

/-- The values of `ω` at the coordinates `J` force the event `A`. -/
def Forces (A : Set (I → X)) (J : Finset I) (ω : I → X) : Prop :=
  ∀ ω' : I → X, (∀ i ∈ J, ω' i = ω i) → ω' ∈ A

/-- The events `A` and `B` happen *apart*: disjoint finite sets of coordinates force them. -/
def Apart (A B : Set (I → X)) : Set (I → X) :=
  {ω | ∃ J J' : Finset I, Disjoint J J' ∧ Forces A J ω ∧ Forces B J' ω}

theorem Forces.mem {A : Set (I → X)} {J : Finset I} {ω : I → X} (h : Forces A J ω) : ω ∈ A :=
  h ω fun _ _ => rfl

theorem Forces.congr {A : Set (I → X)} {J : Finset I} {ω ω' : I → X} (h : Forces A J ω)
    (e : ∀ i ∈ J, ω' i = ω i) : Forces A J ω' :=
  fun η hη => h η fun i hi => (hη i hi).trans (e i hi)

/-- Smaller values force a lower set as well. -/
theorem Forces.of_le [Preorder X] {A : Set (I → X)} (hA : IsLowerSet A) {J : Finset I}
    {ω ω' : I → X} (h : Forces A J ω) (hle : ∀ i ∈ J, ω' i ≤ ω i) : Forces A J ω' := by
  classical
  intro η hη
  have h1 : (fun i => if i ∈ J then ω i else η i) ∈ A := h _ fun i hi => if_pos hi
  have h2 : ∀ i, η i ≤ if i ∈ J then ω i else η i := fun i => by
    by_cases hi : i ∈ J
    · rw [if_pos hi]
      exact (hη i hi).trans_le (hle i hi)
    · rw [if_neg hi]
  exact hA h2 h1

/-! ### A new value at one coordinate -/

/-- If one coordinate gets a new independent value, the product law stays the same. -/
theorem measurePreserving_update [Fintype I] [DecidableEq I] {Y : Type*} [MeasurableSpace Y]
    (P : I → Measure Y) [∀ i, IsProbabilityMeasure (P i)] (i : I) :
    MeasurePreserving (fun p : (I → Y) × Y => update p.1 i p.2) ((Measure.pi P).prod (P i))
      (Measure.pi P) := by
  have hm : Measurable fun p : (I → Y) × Y => update p.1 i p.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [update_self]
      exact measurable_snd
    · simp only [update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : (fun p : (I → Y) × Y => update p.1 i p.2) ⁻¹' pi univ s =
      pi univ (update s i univ) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj
          rw [update_self]
          exact mem_univ _
        · have h1 := h j
          rw [update_of_ne hj] at h1 ⊢
          exact h1
      · have h1 := h i
        rwa [update_self] at h1
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj
        rw [update_self]
        exact h2
      · have h3 := h1 j
        rw [update_of_ne hj] at h3 ⊢
        exact h3
  have h1 : ∏ j, P j (update s i univ j) = ∏ j ∈ Finset.univ.erase i, P j (s j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => P j (update s i univ j)) (Finset.mem_univ i),
      update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi, h1,
    mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun j => P j (s j)) (Finset.mem_univ i)

/-! ### The events between the two ends -/

section Halfway

variable [DecidableEq I]

/-- The second value at the coordinates in `S`, and the first value elsewhere. -/
def mix (S : Finset I) (σ : I → X × X) (i : I) : X := if i ∈ S then (σ i).2 else (σ i).1

theorem mix_update_of_ne (S : Finset I) (σ : I → X × X) {i j : I} (hj : j ≠ i) (p : X × X) :
    mix S (update σ i p) j = mix S σ j := by
  unfold mix
  rw [update_of_ne hj]

theorem mix_insert_of_ne (S : Finset I) (σ : I → X × X) {i j : I} (hj : j ≠ i) :
    mix (insert i S) σ j = mix S σ j := by
  unfold mix
  simp only [Finset.mem_insert, hj, false_or]

theorem mix_update_self {S : Finset I} (σ : I → X × X) {i : I} (hi : i ∉ S) (p : X × X) :
    mix S (update σ i p) i = p.1 := by
  unfold mix
  rw [if_neg hi, update_self]

theorem mix_insert_update_self (S : Finset I) (σ : I → X × X) (i : I) (p : X × X) :
    mix (insert i S) (update σ i p) i = p.2 := by
  unfold mix
  rw [if_pos (Finset.mem_insert_self i S), update_self]

/-- The first event reads the first values, the second event reads the second values in `S` and the
first values elsewhere, and the forcing sets may meet in `S` only. -/
def Halfway (A B : Set (I → X)) (S : Finset I) : Set (I → X × X) :=
  {σ | ∃ J J' : Finset I, (∀ i ∈ J, i ∈ J' → i ∈ S) ∧ Forces A J (fun i => (σ i).1) ∧
    Forces B J' (mix S σ)}

variable [LinearOrder X] [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {A B : Set (I → X)}

/-- **The step.** All values are fixed except the two at the coordinate `i`. -/
theorem measure_section_le [Countable I] (hA : IsLowerSet A) (hB : IsLowerSet B) {S : Finset I}
    {i : I} (hi : i ∉ S) (σ : I → X × X) (P : Measure X) [SFinite P] :
    P.prod P {p | update σ i p ∈ Halfway A B S} ≤
      P.prod P {p | update σ i p ∈ Halfway A B (insert i S)} := by
  obtain ⟨V, hV⟩ : ∃ V : {t : Finset I × Finset I // ∀ j ∈ t.1, j ∈ t.2 → j ∈ S} → Set (X × X),
      ∀ t p, p ∈ V t ↔ Forces A t.1.1 (fun j => (update σ i p j).1) ∧
        Forces B t.1.2 (mix S (update σ i p)) :=
    ⟨fun t => {p | Forces A t.1.1 (fun j => (update σ i p j).1) ∧
      Forces B t.1.2 (mix S (update σ i p))}, fun t p => Iff.rfl⟩
  have hU : {p | update σ i p ∈ Halfway A B S} = ⋃ t, V t := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨J, J', h1, h2⟩
      exact ⟨⟨(J, J'), h1⟩, (hV _ _).2 h2⟩
    · rintro ⟨⟨⟨J, J'⟩, h1⟩, h2⟩
      exact ⟨J, J', h1, (hV _ _).1 h2⟩
  have hlow : ∀ t (p q : X × X), q.1 ≤ p.1 → p ∈ V t → q ∈ V t := fun t p q hq hp => by
    have h1 := (hV t p).1 hp
    have h2 : ∀ j, (update σ i q j).1 ≤ (update σ i p j).1 := fun j => by
      by_cases hj : j = i
      · subst hj
        rw [update_self, update_self]
        exact hq
      · rw [update_of_ne hj, update_of_ne hj]
    have h3 : ∀ j, mix S (update σ i q) j ≤ mix S (update σ i p) j := fun j => by
      by_cases hj : j = i
      · subst hj
        rw [mix_update_self σ hi, mix_update_self σ hi]
        exact hq
      · rw [mix_update_of_ne S σ hj, mix_update_of_ne S σ hj]
    exact (hV t q).2 ⟨h1.1.of_le hA fun j _ => h2 j, h1.2.of_le hB fun j _ => h3 j⟩
  have hdir : Directed (· ⊆ ·) V := fun t t' => by
    by_cases h : V t ⊆ V t'
    · exact ⟨t', h, Subset.rfl⟩
    · obtain ⟨p, hp, hp'⟩ := not_subset.1 h
      refine ⟨t, Subset.rfl, fun q hq => hlow t p q ?_ hp⟩
      exact (le_total p.1 q.1).resolve_left fun hle => hp' (hlow t' q p hle hq)
  rw [hU, hdir.measure_iUnion]
  refine iSup_le fun t => ?_
  obtain ⟨⟨J, J'⟩, hJ⟩ := t
  have hJ1 : ∀ j ∈ J, j ∈ J' → j ∈ insert i S := fun j hj hj' =>
    Finset.mem_insert_of_mem (hJ j hj hj')
  by_cases hiJ : i ∈ J'
  · have hne : ∀ j ∈ J, j ≠ i := fun j hj hji => hi (hJ i (hji ▸ hj) hiJ)
    refine (Measure.measurePreserving_swap.measure_preimage
      (Set.to_countable (V ⟨(J, J'), hJ⟩)).measurableSet.nullMeasurableSet).symm.le.trans
        (measure_mono fun p hp => ?_)
    have hp' : Prod.swap p ∈ V ⟨(J, J'), hJ⟩ := hp
    have h1 := (hV _ _).1 hp'
    have h2 : ∀ j ∈ J, (update σ i p j).1 = (update σ i (Prod.swap p) j).1 := fun j hj => by
      rw [update_of_ne (hne j hj), update_of_ne (hne j hj)]
    have h3 : ∀ j, mix (insert i S) (update σ i p) j = mix S (update σ i (Prod.swap p)) j :=
      fun j => by
        by_cases hj : j = i
        · subst hj
          exact (mix_insert_update_self S σ j p).trans (mix_update_self σ hi (Prod.swap p)).symm
        · rw [mix_insert_of_ne S _ hj, mix_update_of_ne S σ hj, mix_update_of_ne S σ hj]
    exact ⟨J, J', hJ1, h1.1.congr h2, h1.2.congr fun j _ => h3 j⟩
  · refine measure_mono fun p hp => ?_
    have h1 := (hV _ _).1 hp
    refine ⟨J, J', hJ1, h1.1, h1.2.congr fun j hj => ?_⟩
    exact mix_insert_of_ne S _ fun hji => hiJ (hji ▸ hj)

variable [Fintype I] (P : I → Measure X) [∀ i, IsProbabilityMeasure (P i)]

theorem measure_halfway_insert (hA : IsLowerSet A) (hB : IsLowerSet B) {S : Finset I} {i : I}
    (hi : i ∉ S) : Measure.pi (fun i => (P i).prod (P i)) (Halfway A B S) ≤
      Measure.pi (fun i => (P i).prod (P i)) (Halfway A B (insert i S)) := by
  have key : ∀ E : Set (I → X × X), Measure.pi (fun i => (P i).prod (P i)) E =
      ∫⁻ σ, (P i).prod (P i) {p | update σ i p ∈ E} ∂Measure.pi fun i => (P i).prod (P i) :=
    fun E => by
      have h1 := (measurePreserving_update (fun i => (P i).prod (P i)) i).measure_preimage
        (Set.to_countable E).measurableSet.nullMeasurableSet
      rw [Measure.prod_apply (s := (fun p : (I → X × X) × X × X => update p.1 i p.2) ⁻¹' E)
        (Set.to_countable _).measurableSet] at h1
      exact h1.symm
  rw [key, key]
  exact lintegral_mono fun σ => measure_section_le hA hB hi σ (P i)

theorem measure_halfway_le (hA : IsLowerSet A) (hB : IsLowerSet B) (S : Finset I) :
    Measure.pi (fun i => (P i).prod (P i)) (Halfway A B ∅) ≤
      Measure.pi (fun i => (P i).prod (P i)) (Halfway A B S) := by
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | insert i S hi ih => exact ih.trans (measure_halfway_insert P hA hB hi)

end Halfway

/-- **The inequality of van den Berg and Kesten.** The coordinates are independent, and `A` and `B`
are events that prefer small values. Then the probability that they happen apart is at most the
product of their probabilities. -/
theorem measure_apart_le [Fintype I] [LinearOrder X] [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : I → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {A B : Set (I → X)} (hA : IsLowerSet A) (hB : IsLowerSet B) :
    Measure.pi P (Apart A B) ≤ Measure.pi P A * Measure.pi P B := by
  classical
  have h := measurePreserving_arrowProdEquivProdArrow X X I P P
  calc Measure.pi P (Apart A B)
      = (Measure.pi P).prod (Measure.pi P) (Apart A B ×ˢ univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ = Measure.pi (fun i => (P i).prod (P i))
          (MeasurableEquiv.arrowProdEquivProdArrow X X I ⁻¹' (Apart A B ×ˢ univ)) :=
        (h.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet).symm
    _ ≤ Measure.pi (fun i => (P i).prod (P i)) (Halfway A B ∅) := by
        refine measure_mono ?_
        rintro σ ⟨⟨J, J', h1, h2, h3⟩, -⟩
        refine ⟨J, J', fun i hi hi' => absurd hi' (Finset.disjoint_left.1 h1 hi), h2,
          h3.congr fun i _ => ?_⟩
        exact if_neg (Finset.notMem_empty i)
    _ ≤ Measure.pi (fun i => (P i).prod (P i)) (Halfway A B Finset.univ) :=
        measure_halfway_le P hA hB Finset.univ
    _ ≤ Measure.pi (fun i => (P i).prod (P i))
          (MeasurableEquiv.arrowProdEquivProdArrow X X I ⁻¹' (A ×ˢ B)) := by
        refine measure_mono ?_
        rintro σ ⟨J, J', -, h2, h3⟩
        refine ⟨h2.mem, (h3.congr fun i _ => ?_ : Forces B J' fun i => (σ i).2).mem⟩
        exact (if_pos (Finset.mem_univ i)).symm
    _ = (Measure.pi P).prod (Measure.pi P) (A ×ˢ B) :=
        h.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet
    _ = Measure.pi P A * Measure.pi P B := Measure.prod_prod A B

end KExclusionFlux.KExclusion
