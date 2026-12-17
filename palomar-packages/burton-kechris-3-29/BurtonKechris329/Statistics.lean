/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BurtonKechris329.Stability

/-!
# Events that look at finitely many places

An event that depends only on the truth values at the places in a finite set `W` is a disjoint union
of *atoms*: for a subset `A` of `W`, the atom `IsAtom W A` says that among the places in `W` exactly
those in `A` are true. From this follow

* `setAlgebra_event`, `meas_event`: such events belong to every algebra of sets that contains the
  single places; in particular they are measurable;
* `statClose_of_atoms`: families are `StatClose` if the atoms have nearly the same probabilities;
* `statClose_of_close`: families of sets that are close to each other are `StatClose`.

`pair D E` puts two families together; it is used to compare joint statistics.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris329

open MeasureTheory

/-! ### Atoms -/

section Atoms

variable {β : Type*} {W : Finset β}

/-- Among the places in `W`, exactly those in `A` are true. -/
def IsAtom (W A : Finset β) (ω : β → Prop) : Prop := ∀ p ∈ W, (ω p ↔ p ∈ A)

theorem IsAtom.unique {A A' : Finset β} {ω : β → Prop} (hA : A ⊆ W) (hA' : A' ⊆ W)
    (h : IsAtom W A ω) (h' : IsAtom W A' ω) : A = A' := by
  ext p
  constructor
  · intro hp
    exact (h' p (hA hp)).1 ((h p (hA hp)).2 hp)
  · intro hp
    exact (h p (hA' hp)).1 ((h' p (hA' hp)).2 hp)

theorem event_iff {q : (β → Prop) → Prop} (hq : DependsOn q (W : Set β)) (ω : β → Prop) :
    q ω ↔ ∃ A ∈ W.powerset, (q fun p => p ∈ A) ∧ IsAtom W A ω := by
  classical
  have h : ∀ A : Finset β, IsAtom W A ω → q ω = q fun p => p ∈ A :=
    fun A hA => hq fun p hp => propext (hA p (Finset.mem_coe.1 hp))
  constructor
  · intro h1
    have h2 : IsAtom W (W.filter fun p => ω p) ω := fun p hp =>
      ⟨fun h3 => Finset.mem_filter.2 ⟨hp, h3⟩, fun h3 => (Finset.mem_filter.1 h3).2⟩
    exact ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _), (h _ h2).mp h1, h2⟩
  · rintro ⟨A, -, h1, h2⟩
    exact (h A h2).mpr h1

variable {α : Type*} {P : α → β → Prop}

open Classical in
theorem event_eq_biUnion {q : (β → Prop) → Prop} (hq : DependsOn q (W : Set β)) :
    {x | q (P x)}
      = ⋃ A ∈ W.powerset.filter (fun A => q fun p => p ∈ A), {x | IsAtom W A (P x)} := by
  ext x
  rw [Set.mem_ofPred_eq, event_iff hq (P x)]
  simp only [Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq, exists_prop, and_assoc]

theorem setAlgebra_event {𝒜 : Set (Set α)} (h𝒜 : IsSetAlgebra 𝒜) (hP : ∀ p ∈ W, {x | P x p} ∈ 𝒜)
    {q : (β → Prop) → Prop} (hq : DependsOn q (W : Set β)) : {x | q (P x)} ∈ 𝒜 := by
  classical
  have h1 : ∀ A : Finset β, {x | IsAtom W A (P x)} ∈ 𝒜 := by
    intro A
    have e : {x | IsAtom W A (P x)} = ⋂ p ∈ W, {x | P x p ↔ p ∈ A} := by
      ext x
      simp only [IsAtom, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    refine h𝒜.biInter_mem W fun p hp => ?_
    by_cases h : p ∈ A
    · have e' : {x | P x p ↔ p ∈ A} = {x | P x p} := by
        ext x
        simp [h]
      rw [e']
      exact hP p hp
    · have e' : {x | P x p ↔ p ∈ A} = {x | P x p}ᶜ := by
        ext x
        simp [h]
      rw [e']
      exact h𝒜.compl_mem (hP p hp)
  rw [event_eq_biUnion hq]
  exact h𝒜.biUnion_mem _ fun A _ => h1 A

theorem isSetAlgebra_measurableSet (α : Type*) [MeasurableSpace α] :
    IsSetAlgebra {s : Set α | MeasurableSet s} where
  empty_mem := MeasurableSet.empty
  compl_mem _ hs := MeasurableSet.compl hs
  union_mem _ _ hs ht := MeasurableSet.union hs ht

variable [MeasurableSpace α]

theorem meas_event (hP : ∀ p ∈ W, Meas fun x => P x p) {q : (β → Prop) → Prop}
    (hq : DependsOn q (W : Set β)) : Meas fun x => q (P x) :=
  meas_iff_measurableSet.2 (setAlgebra_event (isSetAlgebra_measurableSet α)
    (fun p hp => (hP p hp).measurableSet) hq)

theorem dependsOn_isAtom (W A : Finset β) : DependsOn (IsAtom W A) (W : Set β) := by
  intro ω ω' h
  refine propext (forall₂_congr fun p hp => ?_)
  rw [h p (Finset.mem_coe.2 hp)]

open Classical in
theorem real_event_eq {μ : Measure α} [IsFiniteMeasure μ] (hP : ∀ p ∈ W, Meas fun x => P x p)
    {q : (β → Prop) → Prop} (hq : DependsOn q (W : Set β)) :
    μ.real {x | q (P x)}
      = ∑ A ∈ W.powerset.filter (fun A => q fun p => p ∈ A), μ.real {x | IsAtom W A (P x)} := by
  rw [event_eq_biUnion hq]
  refine measureReal_biUnion_finset ?_
    fun A _ => (meas_event hP (dependsOn_isAtom W A)).measurableSet
  intro A hA A' hA' hne
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  exact IsAtom.unique (Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).1)
    (Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hA')).1) hx hx'

/-- If the atoms have nearly the same probabilities, then all events that look only at `W` have. -/
theorem abs_event_sub_le {α' : Type*} [MeasurableSpace α'] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : Measure α'} [IsFiniteMeasure ν] {P' : α' → β → Prop}
    (hP : ∀ p ∈ W, Meas fun x => P x p) (hP' : ∀ p ∈ W, Meas fun y => P' y p) {ε : ℝ}
    (h : ∀ A ∈ W.powerset,
      |μ.real {x | IsAtom W A (P x)} - ν.real {y | IsAtom W A (P' y)}| ≤ ε)
    {q : (β → Prop) → Prop} (hq : DependsOn q (W : Set β)) :
    |μ.real {x | q (P x)} - ν.real {y | q (P' y)}| ≤ W.powerset.card * ε := by
  classical
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h ∅ (Finset.empty_mem_powerset W))
  rw [real_event_eq hP hq, real_event_eq hP' hq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ε fun A hA => h A (Finset.mem_filter.1 hA).1).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_filter_le _ _)) hε

end Atoms

/-! ### Close statistics -/

section StatClose

variable {G : Type*} [Group G] {X Y Z : Type*} [MulAction G X] [MulAction G Y] [MulAction G Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y}
  {ρ : Measure Z} {ι κ : Type*} {D D' : X → ι → Prop} {E : Y → ι → Prop} {H : Z → ι → Prop}
  {W W' : Finset (G × ι)} {ε ε' : ℝ}

theorem StatClose.symm (h : StatClose W ε μ D ν E) : StatClose W ε ν E μ D := by
  intro q hq
  rw [abs_sub_comm]
  exact h q hq

theorem StatClose.trans (h : StatClose W ε μ D ν E) (h' : StatClose W ε' ν E ρ H) :
    StatClose W (ε + ε') μ D ρ H :=
  fun q hq => (abs_sub_le _ _ _).trans (add_le_add (h q hq) (h' q hq))

theorem StatClose.mono (h : StatClose W ε μ D ν E) (hW : W' ⊆ W) (hε : ε ≤ ε') :
    StatClose W' ε' μ D ν E :=
  fun q hq => (h q (hq.mono (Finset.coe_subset.2 hW))).trans hε

theorem meas_pattern (hact : ∀ g : G, Measurable fun x : X => g • x)
    (hD : ∀ i, Meas fun x => D x i) (p : G × ι) : Meas fun x => pattern D x p :=
  (hD p.2).comp (hact p.1)

theorem meas_pattern_event (hact : ∀ g : G, Measurable fun x : X => g • x)
    (hD : ∀ i, Meas fun x => D x i) {q : (G × ι → Prop) → Prop}
    (hq : DependsOn q (W : Set (G × ι))) : Meas fun x => q (pattern D x) :=
  meas_event (fun p _ => meas_pattern hact hD p) hq

theorem statClose_of_atoms [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hactX : ∀ g : G, Measurable fun x : X => g • x)
    (hactY : ∀ g : G, Measurable fun y : Y => g • y) (hD : ∀ i, Meas fun x => D x i)
    (hE : ∀ i, Meas fun y => E y i)
    (h : ∀ A ∈ W.powerset,
      |μ.real {x | IsAtom W A (pattern D x)} - ν.real {y | IsAtom W A (pattern E y)}| ≤ ε) :
    StatClose W (W.powerset.card * ε) μ D ν E :=
  fun _ hq => abs_event_sub_le (fun p _ => meas_pattern hactX hD p)
    (fun p _ => meas_pattern hactY hE p) h hq

/-- Families of sets that are close to each other have close statistics. -/
theorem statClose_of_close [IsFiniteMeasure μ] (hμ : Invariant G μ) (hD : ∀ i, Meas fun x => D x i)
    (hD' : ∀ i, Meas fun x => D' x i)
    (h : ∀ p ∈ W, μ.real {x | ¬ (D x p.2 ↔ D' x p.2)} ≤ ε) :
    StatClose W (W.card * ε) μ D μ D' := by
  intro q hq
  have hact := hμ.measurable
  have hdiff : ∀ i, Meas fun x => ¬ (D x i ↔ D' x i) := fun i =>
    (hD i).map₂ (hD' i) fun a b => ¬ (a ↔ b)
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    (meas_pattern_event hact hD hq).measurableSet.nullMeasurableSet
    (meas_pattern_event hact hD' hq).measurableSet.nullMeasurableSet).trans ?_
  have hsub : symmDiff {x | q (pattern D x)} {x | q (pattern D' x)} ⊆
      ⋃ p ∈ W, {x | ¬ (D (p.1 • x) p.2 ↔ D' (p.1 • x) p.2)} := by
    intro x hx
    by_contra h1
    have h2 : q (pattern D x) = q (pattern D' x) := by
      refine hq fun p hp => propext ?_
      by_contra h3
      exact h1 (Set.mem_iUnion₂.2 ⟨p, Finset.mem_coe.1 hp, h3⟩)
    rcases Set.mem_symmDiff.1 hx with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h4 (h2.mp h3)
    · exact h4 (h2.mpr h3)
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans (real_biUnion_le _ _ fun p hp => ?_)
  exact (hμ.real_smul (q := fun x => ¬ (D x p.2 ↔ D' x p.2)) (hdiff p.2) p.1).le.trans (h p hp)

/-- The statistics of a family on `Y` are those of its preimage in an extension of `Y`. -/
theorem StatClose.comp {π : Z → Y} (hπ : MeasurePreserving π ρ ν)
    (hπ' : ∀ (g : G) (z : Z), π (g • z) = g • π z)
    (hact : ∀ g : G, Measurable fun y : Y => g • y) (hE : ∀ i, Meas fun y => E y i)
    (h : StatClose W ε ν E μ D) : StatClose W ε ρ (fun z => E (π z)) μ D := by
  intro q hq
  have e : {z | q (pattern (fun z => E (π z)) z)} = π ⁻¹' {y | q (pattern E y)} := by
    ext z
    have h1 : pattern (G := G) (fun z => E (π z)) z = pattern E (π z) := by
      funext p
      change E (π (p.1 • z)) p.2 = E (p.1 • π z) p.2
      rw [hπ']
    rw [Set.mem_ofPred_eq, h1]
    rfl
  rw [e, hπ.measureReal_preimage
    (meas_pattern_event hact hE hq).measurableSet.nullMeasurableSet]
  exact h q hq

/-! ### Two families together -/

/-- Two families of sets as one family. -/
def pair (D : X → ι → Prop) (L : X → κ → Prop) (x : X) : ι ⊕ κ → Prop := Sum.elim (D x) (L x)

theorem meas_pair {L : X → κ → Prop} (hD : ∀ i, Meas fun x => D x i) (hL : ∀ i, Meas fun x => L x i)
    (i : ι ⊕ κ) : Meas fun x => pair D L x i := by
  cases i with
  | inl i => exact hD i
  | inr i => exact hL i

/-- Joint statistics determine the statistics of the first family. -/
theorem StatClose.fst {L : X → κ → Prop} {M : Y → κ → Prop} {V : Finset (G × (ι ⊕ κ))}
    (h : StatClose V ε μ (pair D L) ν (pair E M)) (hV : ∀ p ∈ W, (p.1, Sum.inl p.2) ∈ V) :
    StatClose W ε μ D ν E := by
  intro q hq
  refine h (fun ω => q fun p => ω (p.1, Sum.inl p.2)) ?_
  intro ω ω' hω
  exact hq fun p hp => hω _ (Finset.mem_coe.2 (hV p (Finset.mem_coe.1 hp)))

/-- Joint statistics determine the probability that the two families differ at one of finitely many
places. -/
theorem StatClose.differ {D L : X → ι → Prop} {E M : Y → ι → Prop} {V : Finset (G × (ι ⊕ ι))}
    (h : StatClose V ε μ (pair D L) ν (pair E M)) (hV : ∀ p ∈ W, (p.1, Sum.inl p.2) ∈ V)
    (hV' : ∀ p ∈ W, (p.1, Sum.inr p.2) ∈ V) :
    μ.real {x | ∃ p ∈ W, ¬ (D (p.1 • x) p.2 ↔ L (p.1 • x) p.2)} ≤
      ν.real {y | ∃ p ∈ W, ¬ (E (p.1 • y) p.2 ↔ M (p.1 • y) p.2)} + ε := by
  have h1 := h (fun ω => ∃ p ∈ W, ¬ (ω (p.1, Sum.inl p.2) ↔ ω (p.1, Sum.inr p.2))) (by
    intro ω ω' hω
    refine propext (exists_congr fun p => and_congr_right fun hp => ?_)
    rw [hω _ (Finset.mem_coe.2 (hV p hp)), hω _ (Finset.mem_coe.2 (hV' p hp))])
  have h2 : μ.real {x | ∃ p ∈ W, ¬ (D (p.1 • x) p.2 ↔ L (p.1 • x) p.2)}
      - ν.real {y | ∃ p ∈ W, ¬ (E (p.1 • y) p.2 ↔ M (p.1 • y) p.2)} ≤ ε := (abs_le.1 h1).2
  linarith

end StatClose

end BurtonKechris329
