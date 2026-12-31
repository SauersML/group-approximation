/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic

/-!
# Measurable functions with countably many values, and measurable choices

`Meas f` says that all level sets of `f : X → α` are measurable. It is used for functions with values
in countable types: groups, free groups, words, natural numbers, and `Prop`. A property `q : X → Prop`
with `Meas q` is the same as a measurable set. In this way no σ-algebra on the countable type is
needed.

`first q` is the first element with the property `q` in a fixed enumeration of a countable type. It
depends on the property alone, and it depends measurably on a parameter if the property does.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

variable {X : Type*} [MeasurableSpace X] {α β γ : Type*}

/-! ### Level sets -/

/-- All level sets of `f` are measurable. -/
def Meas (f : X → α) : Prop := ∀ a, MeasurableSet {x | f x = a}

theorem meas_iff_measurableSet {q : X → Prop} : Meas q ↔ MeasurableSet {x | q x} := by
  constructor
  · intro h
    have h1 := h True
    simpa only [eq_iff_iff, iff_true] using h1
  · intro h a
    by_cases ha : a
    · have e : {x | q x = a} = {x | q x} := by
        ext x
        simp [ha]
      rw [e]
      exact h
    · have e : {x | q x = a} = {x | q x}ᶜ := by
        ext x
        simp [ha]
      rw [e]
      exact h.compl

theorem Meas.measurableSet {q : X → Prop} (h : Meas q) : MeasurableSet {x | q x} :=
  meas_iff_measurableSet.1 h

theorem meas_const (a : α) : Meas fun _ : X => a := fun b =>
  MeasurableSet.const (a = b)

/-- The basic rule: a countable value may be put in for a parameter. -/
theorem Meas.bind [Countable α] {f : X → α} (hf : Meas f) {h : α → X → β}
    (hh : ∀ a, Meas (h a)) : Meas fun x => h (f x) x := by
  intro b
  have e : {x | h (f x) x = b} = ⋃ a, {x | f x = a} ∩ {x | h a x = b} := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iUnion fun a => (hf a).inter (hh a b)

theorem Meas.map [Countable α] {f : X → α} (hf : Meas f) (h : α → β) : Meas fun x => h (f x) :=
  hf.bind (h := fun a _ => h a) fun a => meas_const (h a)

theorem Meas.map₂ [Countable α] [Countable β] {f : X → α} {g : X → β} (hf : Meas f) (hg : Meas g)
    (h : α → β → γ) : Meas fun x => h (f x) (g x) :=
  hf.bind (h := fun a x => h a (g x)) fun a => hg.map (h a)

theorem Meas.and {p q : X → Prop} (hp : Meas p) (hq : Meas q) : Meas fun x => p x ∧ q x :=
  meas_iff_measurableSet.2 (hp.measurableSet.inter hq.measurableSet)

theorem Meas.or {p q : X → Prop} (hp : Meas p) (hq : Meas q) : Meas fun x => p x ∨ q x :=
  meas_iff_measurableSet.2 (hp.measurableSet.union hq.measurableSet)

theorem Meas.not {p : X → Prop} (hp : Meas p) : Meas fun x => ¬ p x :=
  meas_iff_measurableSet.2 hp.measurableSet.compl

theorem Meas.imp {p q : X → Prop} (hp : Meas p) (hq : Meas q) : Meas fun x => p x → q x := by
  have e : (fun x => p x → q x) = fun x => ¬ p x ∨ q x := by
    funext x
    exact propext imp_iff_not_or
  rw [e]
  exact hp.not.or hq

theorem Meas.exists {ι : Sort*} [Countable ι] {p : ι → X → Prop} (hp : ∀ i, Meas (p i)) :
    Meas fun x => ∃ i, p i x := by
  rw [meas_iff_measurableSet, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => (hp i).measurableSet

theorem Meas.forall {ι : Sort*} [Countable ι] {p : ι → X → Prop} (hp : ∀ i, Meas (p i)) :
    Meas fun x => ∀ i, p i x := by
  rw [meas_iff_measurableSet, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (hp i).measurableSet

theorem Meas.eq [Countable α] {f g : X → α} (hf : Meas f) (hg : Meas g) :
    Meas fun x => f x = g x :=
  hf.map₂ hg fun a b => a = b

theorem Meas.select {p : X → Prop} {inst : ∀ x, Decidable (p x)} (hp : Meas p) {f g : X → α}
    (hf : Meas f) (hg : Meas g) : Meas fun x => @ite α (p x) (inst x) (f x) (g x) := by
  intro a
  have e : {x | @ite α (p x) (inst x) (f x) (g x) = a}
      = ({x | p x} ∩ {x | f x = a}) ∪ ({x | p x}ᶜ ∩ {x | g x = a}) := by
    ext x
    by_cases h : p x <;> simp [h]
  rw [e]
  exact (hp.measurableSet.inter (hf a)).union (hp.measurableSet.compl.inter (hg a))

theorem Meas.comp {Y : Type*} [MeasurableSpace Y] {f : X → α} (hf : Meas f) {t : Y → X}
    (ht : Measurable t) : Meas fun y => f (t y) :=
  fun a => ht (hf a)

/-- The least element of a set of natural numbers that depends measurably on `x`. -/
theorem meas_sInf {S : X → Set ℕ} (hS : ∀ k, Meas fun x => k ∈ S x) : Meas fun x => sInf (S x) := by
  intro k
  have e : {x | sInf (S x) = k}
      = {x | (k ∈ S x ∧ ∀ j : ℕ, j < k → ¬ j ∈ S x) ∨ ((∀ j, ¬ j ∈ S x) ∧ 0 = k)} := by
    ext x
    rcases (S x).eq_empty_or_nonempty with h | h
    · simp [h]
    · have h1 : ¬ ∀ j, ¬ j ∈ S x := fun h2 => h.elim fun j hj => h2 j hj
      simp only [Set.mem_ofPred_eq, h1, false_and, or_false]
      constructor
      · rintro rfl
        exact ⟨Nat.sInf_mem h, fun j hj => Nat.notMem_of_lt_sInf hj⟩
      · rintro ⟨h2, h3⟩
        refine le_antisymm (Nat.sInf_le h2) ?_
        by_contra h4
        exact h3 _ (not_le.1 h4) (Nat.sInf_mem h)
  rw [e]
  exact (((hS k).and (Meas.forall fun j => Meas.forall fun _ => (hS j).not)).or
    ((Meas.forall fun j => (hS j).not).and (meas_const _))).measurableSet

/-! ### The first element with a property -/

section First

variable [Countable α]

/-- A fixed enumeration of a countable type. -/
noncomputable def place : α → ℕ := (exists_injective_nat α).choose

theorem place_injective : Function.Injective (place : α → ℕ) := (exists_injective_nat α).choose_spec

/-- The element `a` is the first one with the property `q`. -/
def IsFirst (q : α → Prop) (a : α) : Prop := q a ∧ ∀ b, place b < place a → ¬ q b

theorem IsFirst.unique {q : α → Prop} {a b : α} (ha : IsFirst q a) (hb : IsFirst q b) : a = b := by
  refine place_injective (le_antisymm ?_ ?_)
  · exact not_lt.1 fun h => ha.2 b h hb.1
  · exact not_lt.1 fun h => hb.2 a h ha.1

theorem exists_isFirst {q : α → Prop} (h : ∃ a, q a) : ∃ a, IsFirst q a := by
  classical
  have h1 : ∃ n, ∃ a, q a ∧ place a = n := h.elim fun a ha => ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, ha'⟩ := Nat.find_spec h1
  refine ⟨a, ha, fun b hb hq => ?_⟩
  rw [ha'] at hb
  exact Nat.find_min h1 hb ⟨b, hq, rfl⟩

variable [Nonempty α]

open Classical in
/-- The first element with the property `q`, in a fixed enumeration; some fixed element if there is
none. -/
noncomputable def first (q : α → Prop) : α :=
  if h : ∃ a, IsFirst q a then h.choose else Classical.arbitrary α

theorem isFirst_first {q : α → Prop} (h : ∃ a, q a) : IsFirst q (first q) := by
  have h1 := exists_isFirst h
  rw [first, dite_eq_left h1]
  exact h1.choose_spec

theorem first_spec {q : α → Prop} (h : ∃ a, q a) : q (first q) := (isFirst_first h).1

theorem meas_first {q : X → α → Prop} (hq : ∀ a, Meas fun x => q x a) :
    Meas fun x => first (q x) := by
  intro a
  have e : {x | first (q x) = a}
      = {x | IsFirst (q x) a ∨ ((∀ b, ¬ q x b) ∧ Classical.arbitrary α = a)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases h : ∃ b, q x b
    · have h1 : ¬ ∀ b, ¬ q x b := fun h2 => h.elim h2
      simp only [h1, false_and, or_false]
      constructor
      · rintro rfl
        exact isFirst_first h
      · intro h2
        exact (isFirst_first h).unique h2
    · have h1 : ∀ b, ¬ q x b := not_exists.1 h
      have h2 : ¬ ∃ b, IsFirst (q x) b := fun ⟨b, hb⟩ => h1 b hb.1
      have h3 : ¬ IsFirst (q x) a := fun h4 => h2 ⟨a, h4⟩
      rw [first, dite_eq_right h2]
      simp [h1, h3]
  rw [e]
  refine Meas.measurableSet (Meas.or ?_ ((Meas.forall fun b => (hq b).not).and (meas_const _)))
  exact (hq a).and (Meas.forall fun b => Meas.forall fun _ => (hq b).not)

end First

end FreeActionsGeometricDimension
