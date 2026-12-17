/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Invariant

/-!
# Treeings as graphs and treeings in the sense of words

For an action that is free almost everywhere, a graph on the space whose components are the orbits
and which has no cycles, almost everywhere, is the same as a word treeing (`IsWordTreeing`), up to
the choice of an orientation:

* `exists_wordTreeing_of_treeing`: every edge is oriented by an injective measurable function
  `r : X → ℝ`; so no edge is used in both directions, and reduced words are walks that never turn
  back, which are paths in a graph without cycles;
* `treeing_graphOf`: forget the orientation; a cycle gives a reduced word with value
  `1`.

`exists_wordTreeing_of_finite`: every free action of a finite group has a word treeing, the star
around the point of the orbit at which `r` is smallest.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory Filter

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-! ### Reduced words and walks that do not turn back -/

/-- The edges of the space that the word `w` passes, if it starts in the point `x`. -/
def trace (x : X) : List (G × Bool) → List (Sym2 X)
  | [] => []
  | a :: w => s(wordVal (a :: w) • x, wordVal w • x) :: trace x w

theorem letterVal_mul_cancel {a b : G × Bool} (h1 : a.1 = b.1) (h2 : a.2 ≠ b.2) :
    letterVal a * letterVal b = 1 := by
  obtain ⟨g, s⟩ := a
  obtain ⟨h, t⟩ := b
  change g = h at h1
  change s ≠ t at h2
  subst h1
  cases s <;> cases t
  · exact absurd rfl h2
  · exact inv_mul_cancel g
  · exact mul_inv_cancel g
  · exact absurd rfl h2

/-- A word that never passes the same edge twice in a row is reduced. -/
theorem isReduced_of_trace {x : X} {w : List (G × Bool)} (h : (trace x w).IsChain (· ≠ ·)) :
    FreeGroup.IsReduced w := by
  induction w with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a w ih =>
    cases w with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons b w =>
      have h' : (s(wordVal (a :: b :: w) • x, wordVal (b :: w) • x) ::
          s(wordVal (b :: w) • x, wordVal w • x) :: trace x w).IsChain (· ≠ ·) := h
      rw [List.isChain_cons_cons] at h'
      refine FreeGroup.isReduced_cons_cons.2 ⟨fun h1 => by_contra fun h2 => h'.1 ?_, ih h'.2⟩
      have h3 : wordVal (a :: b :: w) = wordVal w := by
        rw [wordVal_cons, wordVal_cons, ← mul_assoc, letterVal_mul_cancel h1 h2, one_mul]
      rw [h3]
      exact Sym2.eq_swap

/-- In a graph in which no edge is oriented in both directions, two steps that are not inverse to
each other as letters are not inverse to each other. -/
theorem letterVal_mul_ne_one {D : X → G → Prop} (hor : ∀ y g, D y g → ¬ D (g • y) g⁻¹) {y : X}
    {a b : G × Bool} (hb : StepOK D b y) (ha : StepOK D a (letterVal b • y))
    (hab : a.1 = b.1 → a.2 = b.2) : letterVal a * letterVal b ≠ 1 := by
  obtain ⟨g, s⟩ := a
  obtain ⟨h, t⟩ := b
  change g = h → s = t at hab
  intro h1
  cases s <;> cases t
  · -- both backwards
    change g⁻¹ * h⁻¹ = 1 at h1
    change D (h⁻¹ • y) h at hb
    change D (g⁻¹ • h⁻¹ • y) g at ha
    have h2 : g = h⁻¹ := (inv_mul_eq_one.1 h1)
    refine hor _ _ hb ?_
    rw [smul_inv_smul, ← h2]
    rw [smul_smul, h1, one_smul] at ha
    exact ha
  · change g⁻¹ * h = 1 at h1
    exact Bool.false_ne_true (hab (inv_mul_eq_one.1 h1))
  · change g * h⁻¹ = 1 at h1
    exact Bool.false_ne_true (hab (mul_inv_eq_one.1 h1)).symm
  · -- both forwards
    change g * h = 1 at h1
    change D y h at hb
    change D (h • y) g at ha
    have h2 : g = h⁻¹ := mul_eq_one_iff_eq_inv.1 h1
    rw [h2] at ha
    exact hor _ _ hb ha

theorem letterVal_ne_one {D : X → G → Prop} (hor : ∀ y g, D y g → ¬ D (g • y) g⁻¹) {y : X}
    {a : G × Bool} (ha : StepOK D a y) : letterVal a ≠ 1 := by
  have h0 : ∀ z, ¬ D z 1 := fun z h => hor z 1 h (by rwa [one_smul, inv_one])
  obtain ⟨g, s⟩ := a
  intro h1
  cases s with
  | false =>
    change g⁻¹ = 1 at h1
    change D (g⁻¹ • y) g at ha
    rw [inv_eq_one.1 h1] at ha
    exact h0 _ ha
  | true =>
    change g = 1 at h1
    change D y g at ha
    rw [h1] at ha
    exact h0 _ ha

/-- A reduced word never passes the same edge twice in a row, if the group acts freely on the orbit
and no edge is oriented in both directions. -/
theorem isChain_trace {D : X → G → Prop} (hor : ∀ y g, D y g → ¬ D (g • y) g⁻¹) {x : X}
    (hfree : ∀ u g : G, g • u • x = u • x → g = 1) {w : List (G × Bool)} (hw : Allowed D w x)
    (hred : FreeGroup.IsReduced w) : (trace x w).IsChain (· ≠ ·) := by
  induction w with
  | nil => exact List.isChain_nil
  | cons a w ih =>
    cases w with
    | nil => exact List.isChain_singleton _
    | cons b w =>
      obtain ⟨hab, hred'⟩ := FreeGroup.isReduced_cons_cons.1 hred
      obtain ⟨hw', ha⟩ := hw
      have hb : StepOK D b (wordVal w • x) := hw'.2
      change (s(wordVal (a :: b :: w) • x, wordVal (b :: w) • x) ::
          s(wordVal (b :: w) • x, wordVal w • x) :: trace x w).IsChain (· ≠ ·)
      refine List.isChain_cons_cons.2 ⟨fun h => ?_, ih hw' hred'⟩
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [wordVal_cons a, mul_smul] at h1
        exact letterVal_ne_one hor ha (hfree _ _ h1)
      · rw [wordVal_cons a, wordVal_cons b, ← mul_assoc, mul_smul] at h1
        rw [wordVal_cons b, mul_smul] at ha
        exact letterVal_mul_ne_one hor hb ha hab (hfree _ _ h1)

/-- A word gives a walk. -/
theorem exists_walk {D : X → G → Prop} {K : SimpleGraph X} {x : X}
    (hK : ∀ u g : G, D (u • x) g → K.Adj (u • x) (g • u • x)) {w : List (G × Bool)} {y : X}
    (hy : y = wordVal w • x) (hw : Allowed D w x) : ∃ p : K.Walk y x, p.edges = trace x w := by
  induction w generalizing y with
  | nil =>
    rw [wordVal_nil, one_smul] at hy
    subst hy
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons a w ih =>
    obtain ⟨p, hp⟩ := ih rfl hw.1
    have hadj : K.Adj (wordVal (a :: w) • x) (wordVal w • x) := by
      have ha := hw.2
      rw [wordVal_cons]
      obtain ⟨g, s⟩ := a
      cases s with
      | true =>
        have h1 : (letterVal (g, true) * wordVal w) • x = g • wordVal w • x := mul_smul _ _ _
        rw [h1]
        exact (hK _ g ha).symm
      | false =>
        have h1 : (g⁻¹ * wordVal w) • x = g⁻¹ • wordVal w • x := mul_smul _ _ _
        have h2 : D ((g⁻¹ * wordVal w) • x) g := by
          rw [h1]
          exact ha
        have h3 : g • (g⁻¹ * wordVal w) • x = wordVal w • x := by rw [h1, smul_inv_smul]
        have h4 := hK _ g h2
        rw [h3] at h4
        exact h4
    subst hy
    exact ⟨SimpleGraph.Walk.cons hadj p, by rw [SimpleGraph.Walk.edges_cons, hp]; rfl⟩

/-- A walk gives a word. -/
theorem exists_walkWord {D : X → G → Prop} {K : SimpleGraph X} {P : X → Prop}
    (hK : ∀ v v', K.Adj v v' → P v' → P v ∧ ∃ a : G × Bool, StepOK D a v' ∧ letterVal a • v' = v)
    {v z : X} (p : K.Walk v z) (hz : P z) :
    P v ∧ ∃ w : List (G × Bool), Allowed D w z ∧ wordVal w • z = v ∧ trace z w = p.edges := by
  induction p with
  | nil => exact ⟨hz, [], trivial, by rw [wordVal_nil, one_smul], rfl⟩
  | @cons u v' z' h p ih =>
    obtain ⟨h1, w, hw, hv, ht⟩ := ih hz
    obtain ⟨h2, a, ha, ha'⟩ := hK _ _ h h1
    have h3 : wordVal (a :: w) • z' = u := by rw [wordVal_cons, mul_smul, hv, ha']
    refine ⟨h2, a :: w, ⟨hw, ?_⟩, h3, ?_⟩
    · rw [hv]
      exact ha
    · rw [SimpleGraph.Walk.edges_cons, ← ht, ← h3, ← hv]
      rfl

theorem Allowed.red {D : X → G → Prop} {w w' : List (G × Bool)} (h : FreeGroup.Red w w') {x : X}
    (hw : Allowed D w x) : Allowed D w' x := by
  have h' : Relation.ReflTransGen FreeGroup.Red.Step w w' := h
  induction h' with
  | refl => exact hw
  | tail _ hs ih =>
    have ih' := ih (by assumption)
    cases hs with
    | @not L₁ L₂ g b =>
      have e : wordVal ((g, b) :: (g, !b) :: L₂) = wordVal L₂ := by
        rw [wordVal_cons, wordVal_cons, ← mul_assoc,
          letterVal_mul_cancel (a := (g, b)) (b := (g, !b)) rfl (by cases b <;> simp), one_mul]
      rw [allowed_append, e] at ih'
      exact (allowed_append D L₁ L₂ x).2 ⟨ih'.1.1.1, ih'.2⟩

/-- Every allowed word may be replaced by a reduced word with the same class and the same value. -/
theorem exists_reduced {D : X → G → Prop} {w : List (G × Bool)} {x : X} (hw : Allowed D w x) :
    ∃ w', Allowed D w' x ∧ FreeGroup.IsReduced w' ∧ FreeGroup.mk w' = FreeGroup.mk w := by
  classical
  exact ⟨FreeGroup.reduce w, hw.red FreeGroup.reduce.red,
    FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce.idem), FreeGroup.reduce.self⟩

omit [Group G] in
theorem eq_nil_of_isReduced {w : List (G × Bool)} (h : FreeGroup.IsReduced w)
    (h1 : FreeGroup.mk w = 1) : w = [] := by
  classical
  have h2 : FreeGroup.reduce w = [] := by
    have h3 : FreeGroup.toWord (FreeGroup.mk w) = [] := by rw [h1, FreeGroup.toWord_one]
    exact h3
  exact h.reduce_eq.symm.trans h2

theorem eq_of_smul_eq {x : X} (hfree : ∀ g : G, g • x = x → g = 1) {g h : G} (e : g • x = h • x) :
    g = h := by
  have h1 : (h⁻¹ * g) • x = x := by rw [mul_smul, e, inv_smul_smul]
  exact (inv_mul_eq_one.1 (hfree _ h1)).symm

/-! ### From graphs to words -/

variable [MeasurableSpace X] {μ : Measure X}

/-- The orientation of a graph by a function `r`: an edge leads to the point with the larger value. -/
def orient (G : Type*) [Group G] {X : Type*} [MulAction G X] (r : X → ℝ) (K : SimpleGraph X)
    (x : X) (g : G) : Prop := K.Adj x (g • x) ∧ r x < r (g • x)

theorem meas_orient (hact : ∀ g : G, Measurable fun x : X => g • x) {r : X → ℝ}
    (hr : Measurable r) {K : SimpleGraph X} (hK : MeasurableSet {p : X × X | K.Adj p.1 p.2}) (g : G) :
    Meas fun x => orient G r K x g := by
  have h1 : MeasurableSet {x | K.Adj x (g • x)} := (measurable_id.prodMk (hact g)) hK
  have h2 : MeasurableSet {x | r x < r (g • x)} := measurableSet_lt hr (hr.comp (hact g))
  exact (meas_iff_measurableSet.2 h1).and (meas_iff_measurableSet.2 h2)

omit [MeasurableSpace X] in
theorem orient_antisymm {r : X → ℝ} {K : SimpleGraph X} (y : X) (g : G) (h : orient G r K y g) :
    ¬ orient G r K (g • y) g⁻¹ := by
  intro h'
  have h1 : r (g • y) < r (g⁻¹ • g • y) := h'.2
  rw [inv_smul_smul] at h1
  exact lt_asymm h.2 h1

omit [MeasurableSpace X] in
/-- The steps of a walk in the orbit of a good point are letters. -/
theorem step_orient {r : X → ℝ} (hr' : Function.Injective r) {K : SimpleGraph X} {x : X}
    (hx : ∀ u : G, ∀ y, K.Reachable (u • x) y ↔ ∃ g : G, g • u • x = y) (v v' : X)
    (h : K.Adj v v') (hv : ∃ u : G, u • x = v') : (∃ u : G, u • x = v) ∧
      ∃ a : G × Bool, StepOK (orient G r K) a v' ∧ letterVal a • v' = v := by
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨g, rfl⟩ := (hx u v).1 h.symm.reachable
  refine ⟨⟨g * u, mul_smul _ _ _⟩, ?_⟩
  rcases lt_trichotomy (r (u • x)) (r (g • u • x)) with h1 | h1 | h1
  · exact ⟨(g, true), ⟨h.symm, h1⟩, rfl⟩
  · exact absurd (hr' h1).symm h.ne
  · have h2 : orient G r K (g • u • x) g⁻¹ := by
      have h3 : g⁻¹ • g • u • x = u • x := inv_smul_smul _ _
      refine ⟨?_, ?_⟩
      · rw [h3]
        exact h
      · rw [h3]
        exact h1
    refine ⟨(g⁻¹, false), ?_, ?_⟩
    · change orient G r K (g⁻¹⁻¹ • u • x) g⁻¹
      rw [inv_inv]
      exact h2
    · change g⁻¹⁻¹ • u • x = g • u • x
      rw [inv_inv]

theorem gen_orient [Countable G] (hμ : Invariant G μ) {r : X → ℝ} (hr' : Function.Injective r)
    (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) {K : SimpleGraph X}
    (hreach : ∀ᵐ x ∂μ, ∀ y, K.Reachable x y ↔ ∃ g : G, g • x = y) :
    ∀ᵐ x ∂μ, ∀ g, Gen (orient G r K) x g := by
  filter_upwards [hfree, hreach, hμ.ae_smul hreach] with x h1 h2 h3 g
  obtain ⟨p⟩ := ((h2 (g • x)).2 ⟨g, rfl⟩).symm
  obtain ⟨-, w, hw, hv, -⟩ := exists_walkWord (P := fun v => ∃ u : G, u • x = v)
    (step_orient hr' h3) p ⟨1, one_smul _ x⟩
  exact gen_iff.2 ⟨w, hw, eq_of_smul_eq h1 hv⟩

theorem acyclic_orient [Countable G] (hμ : Invariant G μ) {r : X → ℝ}
    (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) {K : SimpleGraph X}
    (hcyc : ∀ᵐ x ∂μ, ∀ c : K.Walk x x, ¬ c.IsCycle) :
    ∀ᵐ x ∂μ, ∀ w, Allowed (orient G r K) w x → wordVal w = 1 → FreeGroup.mk w = 1 := by
  filter_upwards [hμ.ae_smul hfree, hμ.ae_smul hcyc] with x h1 h2 w hw hv
  obtain ⟨w', hw', hred, hmk⟩ := exists_reduced hw
  have hv' : wordVal w' = 1 := by rw [← prod_mk_eq, hmk, prod_mk_eq, hv]
  -- the graph on the orbit of `x`
  let K' : SimpleGraph X := SimpleGraph.fromRel fun y z =>
    K.Adj y z ∧ (∃ u : G, u • x = y) ∧ ∃ u : G, u • x = z
  have hK' : ∀ y z, K'.Adj y z → K.Adj y z ∧ ∃ u : G, u • x = y := by
    intro y z h
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h3 | h3
    · exact ⟨h3.1, h3.2.1⟩
    · exact ⟨h3.1.symm, h3.2.2⟩
  have hle : K' ≤ K := fun y z h => (hK' y z h).1
  have hstart : ∀ {y z : X} (p : K'.Walk y z), p.length ≠ 0 → ∃ u : G, u • x = y := by
    intro y z p hp
    cases p with
    | nil => exact absurd rfl hp
    | cons h _ => exact (hK' _ _ h).2
  have hacK : K'.IsAcyclic := by
    intro y c hc
    have h3 := hc.isCircuit.three_le_length
    obtain ⟨u, rfl⟩ := hstart c (by omega)
    exact h2 u (c.mapLe hle) (hc.mapLe hle)
  have hDK : ∀ u g : G, orient G r K (u • x) g → K'.Adj (u • x) (g • u • x) := fun u g h =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨h.1.ne, Or.inl ⟨h.1, ⟨u, rfl⟩, ⟨g * u, mul_smul _ _ _⟩⟩⟩
  obtain ⟨p, hp⟩ := exists_walk hDK (w := w') (y := x) (by rw [hv', one_smul]) hw'
  have h3 : p.IsPath := by
    refine (hacK.isPath_iff_isChain p).2 ?_
    rw [hp]
    exact isChain_trace orient_antisymm (fun u g => h1 u g) hw' hred
  have h4 : trace x w' = [] := by
    rw [← hp, SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.isPath_iff_nil.1 h3)]
    rfl
  have h5 : w' = [] := by
    cases w' with
    | nil => rfl
    | cons a w' => exact absurd h4 (List.cons_ne_nil _ _)
  rw [← hmk, h5]
  rfl

/-- A treeing of a free action gives a word treeing with nearly the same edges. -/
theorem exists_wordTreeing_of_treeing [Countable G] (hμ : Invariant G μ) {r : X → ℝ}
    (hr : Measurable r) (hr' : Function.Injective r)
    (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) {K : SimpleGraph X}
    (hK : MeasurableSet {p : X × X | K.Adj p.1 p.2})
    (hreach : ∀ᵐ x ∂μ, ∀ y, K.Reachable x y ↔ ∃ g : G, g • x = y)
    (hcyc : ∀ᵐ x ∂μ, ∀ c : K.Walk x x, ¬ c.IsCycle) :
    ∃ T : X → G → Prop, IsWordTreeing μ T ∧ ∀ᵐ x ∂μ, ∀ g, T x g ↔ orient G r K x g :=
  exists_wordTreeing hμ (meas_orient hμ.measurable hr hK) (acyclic_orient hμ hfree hcyc)
    (gen_orient hμ hr' hfree hreach)

/-! ### From words to graphs -/

/-- The graph on the space whose edges are the edges of the word graph `T`. -/
def graphOf (T : X → G → Prop) : SimpleGraph X :=
  SimpleGraph.fromRel fun y z => ∃ g : G, T y g ∧ g • y = z

omit [MeasurableSpace X] in
theorem graphOf_adj (T : X → G → Prop) (y z : X) : (graphOf T).Adj y z ↔
    y ≠ z ∧ ((∃ g : G, T y g ∧ g • y = z) ∨ ∃ g : G, T z g ∧ g • z = y) :=
  SimpleGraph.fromRel_adj _ y z

theorem treeing_graphOf [Countable G] (hμ : Invariant G μ) {r : X → ℝ}
    (hr : Measurable r) (hr' : Function.Injective r)
    (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) {T : X → G → Prop} (hT : IsWordTreeing μ T) :
    MeasurableSet {p : X × X | (graphOf T).Adj p.1 p.2} ∧
      (∀ᵐ x ∂μ, ∀ y, (graphOf T).Reachable x y ↔ ∃ g : G, g • x = y) ∧
      ∀ᵐ x ∂μ, ∀ c : (graphOf T).Walk x x, ¬ c.IsCycle := by
  have hact := hμ.measurable
  obtain ⟨K, hKdef⟩ : ∃ K, K = graphOf T := ⟨_, rfl⟩
  have hadj : ∀ y z, K.Adj y z ↔
      y ≠ z ∧ ((∃ g : G, T y g ∧ g • y = z) ∨ ∃ g : G, T z g ∧ g • z = y) :=
    fun y z => hKdef ▸ graphOf_adj T y z
  rw [← hKdef]
  have hstep : ∀ v v', K.Adj v v' → True → True ∧
      ∃ a : G × Bool, StepOK T a v' ∧ letterVal a • v' = v := by
    intro v v' h _
    refine ⟨trivial, ?_⟩
    rcases ((hadj v v').1 h).2 with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · refine ⟨(g, false), ?_, inv_smul_smul g v⟩
      change T (g⁻¹ • g • v) g
      rw [inv_smul_smul]
      exact hg
    · exact ⟨(g, true), hg, rfl⟩
  have hedge : ∀ y g, T y g → K.Reachable y (g • y) := by
    intro y g hg
    by_cases h : y = g • y
    · exact (congrArg (K.Reachable y) h).mp (SimpleGraph.Reachable.refl y)
    · exact ((hadj _ _).2 ⟨h, Or.inl ⟨g, hg, rfl⟩⟩).reachable
  refine ⟨?_, ?_, ?_⟩
  · have heq : ∀ {f g : X × X → X}, Measurable f → Measurable g → Meas fun p => f p = g p := by
      intro f g hf hg
      have e : {p | f p = g p} = {p | r (f p) = r (g p)} := by
        ext p
        exact hr'.eq_iff.symm
      refine meas_iff_measurableSet.2 ?_
      rw [e]
      exact measurableSet_eq_fun (hr.comp hf) (hr.comp hg)
    have h1 : Meas fun p : X × X => ∃ g : G, T p.1 g ∧ g • p.1 = p.2 := Meas.exists fun g =>
      ((hT.meas g).comp measurable_fst).and (heq ((hact g).comp measurable_fst) measurable_snd)
    have h2 : Meas fun p : X × X => ∃ g : G, T p.2 g ∧ g • p.2 = p.1 := Meas.exists fun g =>
      ((hT.meas g).comp measurable_snd).and (heq ((hact g).comp measurable_snd) measurable_fst)
    have h3 := ((heq measurable_fst measurable_snd).not.and (h1.or h2)).measurableSet
    have e : {p : X × X | K.Adj p.1 p.2} = {p : X × X | ¬ p.1 = p.2 ∧
        ((∃ g : G, T p.1 g ∧ g • p.1 = p.2) ∨ ∃ g : G, T p.2 g ∧ g • p.2 = p.1)} := by
      ext p
      exact hadj p.1 p.2
    rw [e]
    exact h3
  · filter_upwards [hT.conn] with x hx y
    constructor
    · intro h
      obtain ⟨p⟩ := h.symm
      obtain ⟨-, w, -, hv, -⟩ := exists_walkWord (P := fun _ => True) hstep p trivial
      exact ⟨wordVal w, hv⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨φ, hφ, rfl⟩ := hx g
      refine Path.induct (D := T) (x := x)
        (C := fun φ => K.Reachable x (FreeGroup.prod φ • x)) ?_ ?_ ?_ hφ
      · rw [map_one, one_smul]
      · intro φ g _ hg ih
        rw [map_mul, FreeGroup.prod.of, mul_smul]
        exact ih.trans (hedge _ _ hg)
      · intro φ g _ hg ih
        have h1 := hedge _ _ hg
        rw [smul_inv_smul] at h1
        rw [map_mul, map_inv, FreeGroup.prod.of, mul_smul]
        exact ih.trans h1.symm
  · filter_upwards [hfree] with x hx c hc
    obtain ⟨-, w, hw, hv, ht⟩ := exists_walkWord (P := fun _ => True) hstep c trivial
    have h1 : wordVal w = 1 := hx _ hv
    have h2 : (trace x w).IsChain (· ≠ ·) := by
      rw [ht]
      exact ((SimpleGraph.Walk.isTrail_def c).1 hc.isCircuit.isTrail).isChain
    have h3 : w = [] := eq_nil_of_isReduced (isReduced_of_trace h2)
      (hT.forest x _ ⟨w, hw, rfl⟩ (by rw [prod_mk_eq, h1]))
    have h4 := hc.isCircuit.three_le_length
    rw [← SimpleGraph.Walk.length_edges, ← ht, h3] at h4
    have h5 : (trace x ([] : List (G × Bool))).length = 0 := rfl
    rw [h5] at h4
    exact absurd h4 (by decide)

/-! ### Finite groups -/

/-- Every free action of a finite group has a word treeing: every point is connected with the point of
its orbit at which `r` is smallest. -/
theorem exists_wordTreeing_of_finite [Finite G] (hact : ∀ g : G, Measurable fun x : X => g • x)
    {r : X → ℝ} (hr : Measurable r) (hr' : Function.Injective r)
    (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) : ∃ T : X → G → Prop, IsWordTreeing μ T := by
  classical
  let q : X → G → Prop := fun x h => ∀ k : G, r (h • x) ≤ r (k • x)
  have hq : ∀ x, ∃ h, q x h := fun x => Finite.exists_min fun h : G => r (h • x)
  have hqm : ∀ h, Meas fun x => q x h := fun h => Meas.forall fun k =>
    meas_iff_measurableSet.2 (measurableSet_le (hr.comp (hact h)) (hr.comp (hact k)))
  let b : X → G := fun x => first (q x)
  have hb : ∀ x, q x (b x) := fun x => first_spec (hq x)
  let T : X → G → Prop := fun x g => g = b x ∧ ¬ q x 1
  let f : X → FreeGroup G := fun x => if q x 1 then 1 else (FreeGroup.of (b x))⁻¹
  refine ⟨T, ⟨fun g => ((meas_const g).eq (meas_first hqm)).and (hqm 1).not, ?_, ?_⟩⟩
  · refine IsForest.of_cocycle (P := fun _ _ => True)
      ⟨fun _ => trivial, fun _ _ => trivial, fun _ => trivial⟩
      (σ := fun x g => f (g • x) * (f x)⁻¹) ⟨?_⟩ ?_
    · intro x g h _ _
      change f ((g * h) • x) * (f x)⁻¹ = f (g • h • x) * (f (h • x))⁻¹ * (f (h • x) * (f x)⁻¹)
      rw [mul_smul]
      group
    · rintro x g ⟨rfl, hx⟩
      refine ⟨trivial, ?_⟩
      have h1 : q (b x • x) 1 := by
        intro k
        rw [one_smul, smul_smul]
        exact hb x (k * b x)
      have h2 : f (b x • x) = 1 := ite_eq_left h1
      have h3 : f x = (FreeGroup.of (b x))⁻¹ := ite_eq_right hx
      change f (b x • x) * (f x)⁻¹ = FreeGroup.of (b x)
      rw [h2, h3, inv_inv, one_mul]
  · filter_upwards [hfree] with x hx g
    have hroot : ∀ y, ∃ h, Gen T y h ∧ q y h := by
      intro y
      by_cases h : q y 1
      · exact ⟨1, (isSubrel_gen T).one y, h⟩
      · exact ⟨b y, Gen.edge ⟨rfl, h⟩, hb y⟩
    obtain ⟨h₁, hg₁, hq₁⟩ := hroot x
    obtain ⟨h₂, hg₂, hq₂⟩ := hroot (g • x)
    have h3 : r (h₁ • x) ≤ r (h₂ • g • x) := by
      have h := hq₁ (h₂ * g)
      rwa [mul_smul] at h
    have h4 : r (h₂ • g • x) ≤ r (h₁ • x) := by
      have h := hq₂ (h₁ * g⁻¹)
      rwa [mul_smul, inv_smul_smul] at h
    have h5 : h₁ • x = h₂ • g • x := hr' (le_antisymm h3 h4)
    have h6 : h₁ = h₂ * g := eq_of_smul_eq hx (by rw [mul_smul]; exact h5)
    have h7 : Gen T (h₁ • x) h₂⁻¹ := by
      rw [h5]
      exact (isSubrel_gen T).inv hg₂
    have h8 := (isSubrel_gen T).mul hg₁ h7
    rwa [h6, inv_mul_cancel_left] at h8

end TreeableNotStronglyTreeable
