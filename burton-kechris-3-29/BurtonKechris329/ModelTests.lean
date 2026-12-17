/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BurtonKechris329.Solution
import Mathlib

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, with a case where
it holds and a case where it fails. So a definition that is accidentally always true or always false
is caught. Nothing here is part of the compared statement, and nothing here is used in its proof.

* `PMPAction`: the trivial action, and the action of a group on itself by multiplication from the
  left, with the counting measure.
* `IsFree`: holds for the action of a group on itself, for example of `ℤ`; fails for the trivial
  action of a group with more than one element.
* `WeaklyContained`: every action is weakly contained in itself. The action of a group on itself is
  not weakly contained in a trivial action; for two elements this is the exchange of two points. An
  action with a measurable set that is neither null nor conull is not weakly contained in an action
  on a single point.
* `IsTreeing`: the treeings of the action of a countable group on itself are exactly the trees whose
  vertices are the elements of the group. The graph without edges fails, since it does not connect
  the orbit. The complete graph fails for `ℤ/3`, since it has a cycle. For the trivial action the
  graph without edges is a treeing, and the complete graph on two points is not.
* `IsTreeable`: holds for every free action of a free group on a standard Borel space. It fails for
  the exchange of two points that no measurable set separates: a measurable set of edges is then
  empty or contains loops.

A free action on a standard Borel space that is not treeable is not tested.
-/

set_option autoImplicit false

open MeasureTheory

namespace BurtonKechris329.ModelTests

/-! ## Actions -/

/-- The trivial action: every group element fixes every point. -/
def trivialAction (Γ : Type*) [Group Γ] {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    PMPAction Γ μ where
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  measurePreserving _ := MeasurePreserving.id μ

section Translation

variable (Γ : Type*) [Group Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]

/-- The action of a group on itself by multiplication from the left, with the counting measure. -/
noncomputable def translation : PMPAction Γ (Measure.count : Measure Γ) where
  act g x := g * x
  act_one := one_mul
  act_mul := mul_assoc
  measurePreserving g := by
    have : MeasurableMul Γ :=
      ⟨fun _ => Measurable.of_discrete, fun _ => Measurable.of_discrete⟩
    exact measurePreserving_mul_left Measure.count g

end Translation

/-! ## Free actions -/

/-- The action of a group on itself is free. -/
theorem isFree_translation (Γ : Type*) [Group Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ] :
    IsFree (translation Γ) := by
  have h : ∀ᵐ x ∂(Measure.count : Measure Γ), ∀ g : Γ, (translation Γ).act g x = x → g = 1 := by
    refine Filter.Eventually.of_forall fun x g hg => ?_
    have hg' : g * x = 1 * x := Eq.trans hg (one_mul x).symm
    exact mul_right_cancel hg'
  exact h

/-- For example, the action of `ℤ` on itself is free. -/
example [MeasurableSpace (Multiplicative ℤ)] [DiscreteMeasurableSpace (Multiplicative ℤ)] :
    IsFree (translation (Multiplicative ℤ)) :=
  isFree_translation _

/-- The trivial action of a group with more than one element is not free. -/
theorem not_isFree_trivialAction (Γ : Type*) [Group Γ] [Nontrivial Γ] {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [NeZero μ] : ¬ IsFree (trivialAction Γ μ) := by
  intro h
  have h1 : ∀ᵐ x ∂μ, ∀ g : Γ, (trivialAction Γ μ).act g x = x → g = 1 := h
  obtain ⟨x, hx⟩ := h1.exists
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  exact hg (hx g rfl)

/-! ## Weak containment -/

section Weak

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Every action is weakly contained in itself. -/
theorem weaklyContained_self (a : PMPAction Γ μ) : WeaklyContained a a := by
  intro n A hA F ε hε
  refine ⟨A, hA, fun g _ i j => ?_⟩
  rw [sub_self, abs_zero]
  exact hε

theorem image_one (a : PMPAction Γ μ) (A : Set X) : a.act 1 '' A = A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [a.act_one]
    exact hy
  · exact fun hx => ⟨x, hx, a.act_one x⟩

/-- The action of a group with more than one element on itself is not weakly contained in a trivial
action: some `g` moves the point `1` away from itself, and a trivial action moves nothing. For a group
with two elements this is the exchange of two points. -/
theorem not_weaklyContained_trivialAction [Nontrivial Γ] [MeasurableSpace Γ]
    [DiscreteMeasurableSpace Γ] (ν : Measure X) :
    ¬ WeaklyContained (translation Γ) (trivialAction Γ ν) := by
  classical
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨B, _, hB⟩ := h 1 (fun _ => {1}) (fun _ => MeasurableSet.singleton 1) {1, g} _ hε
  have e1 : (translation Γ).act g '' {1} ∩ {1} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
    have h1 : y = 1 := hy
    have h2 : g * y = 1 := hy'
    rw [h1, mul_one] at h2
    exact hg h2
  have e2 : (translation Γ).act 1 '' {1} ∩ {1} = {1} := by
    rw [image_one, Set.inter_self]
  have e3 : ∀ u : Γ, (trivialAction Γ ν).act u '' B 0 ∩ B 0 = B 0 := by
    intro u
    have e : (trivialAction Γ ν).act u '' B 0 = B 0 := Set.image_id (B 0)
    rw [e, Set.inter_self]
  have e4 : (Measure.count : Measure Γ).real {1} = 1 := by
    rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one]
  have h1 : |(Measure.count : Measure Γ).real ((translation Γ).act g '' {1} ∩ {1})
      - ν.real ((trivialAction Γ ν).act g '' B 0 ∩ B 0)| < 1 / 2 :=
    hB g (Finset.mem_insert_of_mem (Finset.mem_singleton_self g)) 0 0
  have h2 : |(Measure.count : Measure Γ).real ((translation Γ).act 1 '' {1} ∩ {1})
      - ν.real ((trivialAction Γ ν).act 1 '' B 0 ∩ B 0)| < 1 / 2 :=
    hB 1 (Finset.mem_insert_self 1 {g}) 0 0
  rw [e1, e3, measureReal_empty] at h1
  rw [e2, e3, e4] at h2
  have h3 := (abs_lt.1 h1).1
  have h4 := (abs_lt.1 h2).2
  linarith

/-- An action with a measurable set that is neither null nor conull is not weakly contained in an
action on a single point. -/
theorem not_weaklyContained_point (a : PMPAction Γ μ)
    (b : PMPAction Γ (Measure.dirac () : Measure Unit)) {A : Set X} (hA : MeasurableSet A)
    (h0 : 0 < μ.real A) (h1 : μ.real A < 1) : ¬ WeaklyContained a b := by
  intro h
  have hε : 0 < min (μ.real A) (1 - μ.real A) := lt_min h0 (sub_pos.2 h1)
  obtain ⟨B, _, hB⟩ := h 1 (fun _ => A) (fun _ => hA) {1} _ hε
  have h2 : |μ.real (a.act 1 '' A ∩ A)
      - (Measure.dirac () : Measure Unit).real (b.act 1 '' B 0 ∩ B 0)|
      < min (μ.real A) (1 - μ.real A) := hB 1 (Finset.mem_singleton_self 1) 0 0
  rw [image_one a, image_one b, Set.inter_self, Set.inter_self] at h2
  rcases Set.eq_empty_or_nonempty (B 0) with he | he
  · rw [he, measureReal_empty, sub_zero, abs_of_pos h0] at h2
    exact absurd h2 (not_lt.2 (min_le_left _ _))
  · rw [Subsingleton.eq_univ_of_nonempty he, probReal_univ, abs_sub_comm,
      abs_of_pos (sub_pos.2 h1)] at h2
    exact absurd h2 (not_lt.2 (min_le_right _ _))

/-- The measure of a fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ENNReal) • Measure.count

theorem coin_true : coin.real {true} = 1 / 2 := by
  have h : coin {true} = 2⁻¹ := by
    simp [coin]
  rw [measureReal_def, h]
  simp

example (Γ : Type*) [Group Γ] :
    ¬ WeaklyContained (trivialAction Γ coin) (trivialAction Γ (Measure.dirac ())) := by
  refine not_weaklyContained_point _ _ (A := {true}) (MeasurableSet.singleton true) ?_ ?_
  · rw [coin_true]
    norm_num
  · rw [coin_true]
    norm_num

end Weak

/-! ## Treeings -/

theorem exists_adj {X : Type*} {K : SimpleGraph X} {x y : X} (h : K.Reachable x y) (hxy : x ≠ y) :
    ∃ z, K.Adj x z := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hxy
  | cons h _ => exact ⟨_, h⟩

section Translation

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]

/-- The treeings of the action of a countable group on itself are exactly the trees whose vertices
are the elements of the group. -/
theorem isTreeing_translation_iff (K : SimpleGraph Γ) :
    IsTreeing (translation Γ) K ↔ K.IsTree := by
  have horbit : ∀ x y : Γ, ∃ g, (translation Γ).act g x = y := fun x y =>
    ⟨y * x⁻¹, inv_mul_cancel_right y x⟩
  constructor
  · intro h
    have h1 := Measure.ae_count_iff.1 h.reachable_iff
    have h2 := Measure.ae_count_iff.1 h.no_cycle
    have h3 : K.Preconnected := fun x y => (h1 x y).2 (horbit x y)
    have h4 : K.Connected := by
      rw [SimpleGraph.connected_iff]
      exact ⟨h3, ⟨1⟩⟩
    exact ⟨h4, fun x c => h2 x c⟩
  · intro h
    refine ⟨(Set.to_countable _).measurableSet, Filter.Eventually.of_forall fun x y => ?_,
      Filter.Eventually.of_forall fun x c => h.isAcyclic c⟩
    exact ⟨fun _ => horbit x y, fun _ => h.connected.preconnected x y⟩

/-- The action of a countable group on itself is treeable. -/
theorem isTreeable_translation : IsTreeable (translation Γ) := by
  obtain ⟨T, _, hT⟩ := (SimpleGraph.connected_top (V := Γ)).exists_isTree_le
  exact ⟨T, (isTreeing_translation_iff T).2 hT⟩

/-- The graph without edges is not a treeing of it if the group has more than one element. -/
example [Nontrivial Γ] : ¬ IsTreeing (translation Γ) ⊥ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  obtain ⟨z, hz⟩ :=
    exists_adj (((isTreeing_translation_iff ⊥).1 h).connected.preconnected g 1) hg
  exact (SimpleGraph.bot_adj g z).1 hz

end Translation

/-- The complete graph on three points has a cycle. -/
theorem exists_isCycle_top {X : Type*} {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ w : (⊤ : SimpleGraph X).Walk a a, w.IsCycle := by
  have h1 : (⊤ : SimpleGraph X).Adj a b := (SimpleGraph.top_adj a b).2 hab
  have h2 : (⊤ : SimpleGraph X).Adj b c := (SimpleGraph.top_adj b c).2 hbc
  have h3 : (⊤ : SimpleGraph X).Adj c a := (SimpleGraph.top_adj c a).2 hca
  refine ⟨.cons h1 (.cons h2 (.cons h3 .nil)),
    (SimpleGraph.Walk.cons_isCycle_iff _ _).2 ⟨?_, ?_⟩⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩
    · simp [hca]
    · simp [hbc, hab.symm]
  · simp [Sym2.eq_iff, hab, hbc, hca.symm]

/-- The complete graph is not a treeing of the action of a group on itself if the group has at least
three elements. -/
theorem not_isTreeing_top {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    {a b c : Γ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : ¬ IsTreeing (translation Γ) ⊤ := by
  intro h
  obtain ⟨w, hw⟩ := exists_isCycle_top hab hbc hca
  exact Measure.ae_count_iff.1 h.no_cycle a w hw

/-- For example, the complete graph is not a treeing of the action of `ℤ/3` on itself. -/
example [MeasurableSpace (Multiplicative (ZMod 3))]
    [DiscreteMeasurableSpace (Multiplicative (ZMod 3))] :
    ¬ IsTreeing (translation (Multiplicative (ZMod 3))) ⊤ := by
  have h : ∀ i j : ZMod 3, i ≠ j → Multiplicative.ofAdd i ≠ Multiplicative.ofAdd j :=
    fun _ _ hij e => hij (Multiplicative.ofAdd.injective e)
  exact not_isTreeing_top (h 0 1 (by decide)) (h 1 2 (by decide)) (h 2 0 (by decide))

/-! ## Free groups -/

/-- In an action of a free group the steps along the elements of the basis form a word treeing. -/
theorem isWordTreeing_basis {S X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MulAction (FreeGroup S) X] :
    IsWordTreeing μ fun (_ : X) (g : FreeGroup S) => ∃ s, FreeGroup.of s = g := by
  refine ⟨fun g => meas_const _, ?_, Filter.Eventually.of_forall fun x g => ?_⟩
  · refine IsForest.of_cocycle (P := fun _ _ => True)
      ⟨fun _ => trivial, fun _ _ => trivial, fun _ => trivial⟩
      (σ := fun _ g => FreeGroup.map FreeGroup.of g) ⟨fun {_ g h} _ _ => map_mul _ g h⟩ ?_
    rintro _ _ ⟨s, rfl⟩
    exact ⟨trivial, FreeGroup.map.of⟩
  · induction g using FreeGroup.induction_on generalizing x with
    | one => exact (isSubrel_gen _).one x
    | of s => exact Gen.edge ⟨s, rfl⟩
    | inv_of s ih =>
      have h := (isSubrel_gen _).inv (ih ((FreeGroup.of s)⁻¹ • x))
      rwa [smul_inv_smul] at h
    | mul g h hg hh => exact (isSubrel_gen _).mul (hh x) (hg _)

/-- Every free action of a free group with a countable basis is treeable. For a basis with one element
these are the free actions of `ℤ`. -/
theorem isTreeable_freeGroup {S X : Type*} [Countable S] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} (a : PMPAction (FreeGroup S) μ) (ha : IsFree a) : IsTreeable a := by
  let : MulAction (FreeGroup S) X := mulActionOf a
  have hμ : Invariant (FreeGroup S) μ := a.measurePreserving
  have hr := measurableEmbedding_embeddingReal X
  obtain ⟨h1, h2, h3⟩ :=
    treeing_graphOf hμ hr.measurable hr.injective ha (isWordTreeing_basis μ)
  exact ⟨graphOf (fun (_ : X) (g : FreeGroup S) => ∃ s, FreeGroup.of s = g), h1, h2, h3⟩

/-! ## The trivial action -/

/-- For the trivial action the graph without edges is a treeing. -/
theorem isTreeing_trivialAction (Γ : Type*) [Group Γ] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) : IsTreeing (trivialAction Γ μ) ⊥ := by
  refine ⟨?_, Filter.Eventually.of_forall fun x y => ⟨fun h => ⟨1, ?_⟩, ?_⟩,
    Filter.Eventually.of_forall fun x c => SimpleGraph.isAcyclic_bot c⟩
  · have e : {p : X × X | (⊥ : SimpleGraph X).Adj p.1 p.2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun p hp => (SimpleGraph.bot_adj p.1 p.2).1 hp
    rw [e]
    exact MeasurableSet.empty
  · by_contra hxy
    obtain ⟨z, hz⟩ := exists_adj h hxy
    exact (SimpleGraph.bot_adj x z).1 hz
  · rintro ⟨g, rfl⟩
    exact SimpleGraph.Reachable.refl x

/-- A graph that joins points of different orbits is not a treeing. -/
example (Γ : Type*) [Group Γ] : ¬ IsTreeing (trivialAction Γ (Measure.dirac true)) ⊤ := by
  intro h
  have hne : ∀ x : Bool, x ≠ !x := by decide
  obtain ⟨x, hx⟩ := h.reachable_iff.exists
  have hadj : (⊤ : SimpleGraph Bool).Adj x (!x) := (SimpleGraph.top_adj x (!x)).2 (hne x)
  obtain ⟨g, hg⟩ := (hx (!x)).1 hadj.reachable
  exact hne x hg

/-! ## An action that is not treeable -/

/-- Two points that no measurable set separates. -/
def Blurred : Type := Bool

instance : MeasurableSpace Blurred := ⊥

theorem measurableSet_blurred {s : Set Blurred} (hs : MeasurableSet s) :
    s = ∅ ∨ s = Set.univ :=
  MeasurableSpace.measurableSet_bot_iff.1 hs

theorem measurableSet_blurred_prod {s : Set (Blurred × Blurred)} (hs : MeasurableSet s) :
    s = ∅ ∨ s = Set.univ := by
  have h : (Prod.instMeasurableSpace : MeasurableSpace (Blurred × Blurred)) ≤ ⊥ :=
    sup_le MeasurableSpace.comap_bot.le MeasurableSpace.comap_bot.le
  exact MeasurableSpace.measurableSet_bot_iff.1 (h s hs)

theorem measurable_blurred (f : Blurred → Blurred) : Measurable f := by
  intro s hs
  rcases measurableSet_blurred hs with rfl | rfl
  · rw [Set.preimage_empty]
    exact MeasurableSet.empty
  · rw [Set.preimage_univ]
    exact MeasurableSet.univ

theorem measurePreserving_blurred (μ : Measure Blurred) (f : Blurred → Blurred) :
    MeasurePreserving f μ μ := by
  refine ⟨measurable_blurred f, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_blurred f) hs]
  rcases measurableSet_blurred hs with rfl | rfl
  · rw [Set.preimage_empty]
  · rw [Set.preimage_univ]

/-- The permutations of the two points act on them. -/
def permAction (μ : Measure Blurred) : PMPAction (Equiv.Perm Blurred) μ where
  act g x := g x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  measurePreserving g := measurePreserving_blurred μ g

/-- The exchange of the two points. -/
def exchange : Equiv.Perm Blurred where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

theorem ne_exchange (x : Blurred) : x ≠ exchange x := by
  have h : ∀ x : Bool, x ≠ !x := by decide
  exact h x

/-- This action is not treeable. -/
theorem not_isTreeable_permAction (μ : Measure Blurred) [NeZero μ] :
    ¬ IsTreeable (permAction μ) := by
  rintro ⟨K, hK⟩
  obtain ⟨x, hx⟩ := hK.reachable_iff.exists
  have hr : K.Reachable x (exchange x) := (hx (exchange x)).2 ⟨exchange, rfl⟩
  obtain ⟨z, hz⟩ := exists_adj hr (ne_exchange x)
  rcases measurableSet_blurred_prod hK.measurableSet_adj with h | h
  · have h1 : (x, z) ∈ {p : Blurred × Blurred | K.Adj p.1 p.2} := hz
    rw [h] at h1
    exact Set.notMem_empty _ h1
  · have h1 : (x, x) ∈ {p : Blurred × Blurred | K.Adj p.1 p.2} := by
      rw [h]
      exact Set.mem_univ _
    have h2 : K.Adj x x := h1
    exact h2.ne rfl

/-- One of the two points. -/
def point : Blurred := true

example : ¬ IsTreeable (permAction (Measure.dirac point)) :=
  not_isTreeable_permAction _

end BurtonKechris329.ModelTests
