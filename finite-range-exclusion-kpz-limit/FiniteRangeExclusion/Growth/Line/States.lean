/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Defs
public import FiniteRangeExclusion.Growth.Line.Clock

/-!
# The front after the rings of finitely many clocks

Let `Λ` be a finite set of clocks, each with its move `mv e`.  The front at a time is the move of the
last ring before it, applied to the front just before this ring; before the first ring it is the start
`h₀`.  This describes it completely (`IsState`), if no two rings happen at the same time (`Simple`).

`exists_state`: such a function exists, and it is measurable in time and clocks together.

A moment is a pair `c` of a time and of the information whether the rings at this very time have
happened already (`Before`).  With them the front is right continuous, without them left continuous.
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Set Topology

namespace FiniteRangeExclusion.Growth.Line

/-! ### Measurable functions with values in the fronts -/

theorem measurable_front {A : Type*} [MeasurableSpace A] {Z : A → Front}
    (hZ : ∀ x : ℤ, Measurable fun a ↦ Z a x) : Measurable Z :=
  (measurable_pi_iff.2 hZ).subtype_mk (h := fun a ↦ (Z a).2)

theorem measurable_site {A : Type*} [MeasurableSpace A] {Z : A → Front} (hZ : Measurable Z) (x : ℤ) :
    Measurable fun a ↦ Z a x :=
  (measurable_pi_apply x).comp (measurable_subtype_coe.comp hZ)

/-- A function of finitely many heights is measurable, because these have countably many values. -/
theorem measurable_of_sites {Z : Type*} [MeasurableSpace Z] [Nonempty Z] {S : Finset ℤ} {f : Front → Z}
    (hf : ∀ h g : Front, (∀ x ∈ S, h x = g x) → f h = f g) : Measurable f := by
  have h1 : f.FactorsThrough fun (h : Front) (x : S) ↦ h x := fun h g e ↦
    hf h g fun x hx ↦ congrFun e ⟨x, hx⟩
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff f).1 h1
  rw [he]
  exact (measurable_of_countable e).comp
    (measurable_pi_lambda _ fun x ↦ measurable_site measurable_id x)

/-- A sequence of measurable functions with values in the fronts has a measurable limit.  At each
point where every height is constant from some index on, it is the limit site by site. -/
theorem exists_limit {A : Type*} [MeasurableSpace A] {Y : ℕ → A → Front}
    (hY : ∀ n, Measurable (Y n)) : ∃ Z : A → Front, Measurable Z ∧
      ∀ a, (∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x) → ∀ x : ℤ, ∀ᶠ n in atTop, Y n a x = Z a x := by
  classical
  have h1 : ∀ a, (∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x) →
      ∃ h : Front, ∀ x : ℤ, ∀ᶠ n in atTop, Y n a x = h x := by
    intro a ha
    choose N hN using ha
    refine ⟨⟨fun x ↦ Y (N x) a x, (Y (N 0) a).2.1, fun x ↦ ?_⟩, fun x ↦ ?_⟩
    · have h2 := hN x (max (N x) (N (x + 1))) (le_max_left _ _)
      have h3 := hN (x + 1) (max (N x) (N (x + 1))) (le_max_right _ _)
      have h4 := (Y (max (N x) (N (x + 1))) a).step x
      rwa [h2, h3] at h4
    · filter_upwards [eventually_ge_atTop (N x)] with n hn
      exact hN x n hn
  have hM : MeasurableSet {a | ∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x} := by
    have h2 : {a | ∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x} =
        ⋂ x : ℤ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : n ≥ N, {a | Y n a x = Y N a x} := by
      ext a
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    rw [h2]
    exact MeasurableSet.iInter fun x ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_eq_fun (measurable_site (hY n) x) (measurable_site (hY N) x)
  have h2 : ∀ a, ∃ h : Front, (∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x) →
      ∀ x : ℤ, ∀ᶠ n in atTop, Y n a x = h x := fun a ↦ by
    by_cases ha : ∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x
    · obtain ⟨h, hh⟩ := h1 a ha
      exact ⟨h, fun _ ↦ hh⟩
    · exact ⟨Y 0 a, fun h ↦ absurd h ha⟩
  choose Z hZ using h2
  refine ⟨fun a ↦ if a ∈ {a | ∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x} then Z a else Y 0 a,
    measurable_front fun x ↦ ?_, fun a ha x ↦ ?_⟩
  · have h2 : ∀ n, Measurable fun a ↦
        if a ∈ {a | ∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x} then Y n a x else Y 0 a x := fun n ↦
      Measurable.ite hM (measurable_site (hY n) x) (measurable_site (hY 0) x)
    refine measurable_of_tendsto_metrizable h2 (tendsto_pi_nhds.2 fun a ↦ ?_)
    by_cases ha : a ∈ {a | ∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x}
    · simp only [if_pos ha]
      exact tendsto_const_nhds.congr' ((hZ a ha x).mono fun _ hn ↦ hn.symm)
    · simp only [if_neg ha]
      exact tendsto_const_nhds
  · simp only [if_pos (show a ∈ {a | ∀ x : ℤ, ∃ N, ∀ n ≥ N, Y n a x = Y N a x} from ha)]
    exact hZ a ha x

/-! ### Rings and moments -/

section

variable {E : Type*}

/-- The clock `e` rings at time `v`. -/
def Rung (ω : E → Reading) (e : E) (v : ℝ) : Prop :=
  ∃ i, (ω e).2 i = v

/-- What happens at time `v` belongs to the past at the moment `c`. -/
def Before (c : ℝ × Bool) (v : ℝ) : Prop :=
  v < c.1 ∨ c.2 = true ∧ v = c.1

theorem before_false {t v : ℝ} : Before (t, false) v ↔ v < t := by
  simp [Before]

theorem before_true {t v : ℝ} : Before (t, true) v ↔ v ≤ t := by
  simp [Before, le_iff_lt_or_eq]

theorem Before.of_le {c : ℝ × Bool} {v w : ℝ} (hv : Before c v) (hw : w ≤ v) : Before c w := by
  rcases hw.eq_or_lt with rfl | hw
  · exact hv
  · rcases hv with h | ⟨_, h⟩
    · exact Or.inl (hw.trans h)
    · exact Or.inl (hw.trans_eq h)

theorem Before.le {c : ℝ × Bool} {v : ℝ} (hv : Before c v) : v ≤ c.1 := by
  rcases hv with h | ⟨_, h⟩
  · exact h.le
  · exact h.le

theorem Before.trans {c : ℝ × Bool} {v w : ℝ} (hv : Before c v) (hw : Before (v, false) w) :
    Before c w :=
  hv.of_le (before_false.1 hw).le

/-- What has happened at the moment `c`, but not at the moment `c₀`, is later than all that has
happened at `c₀`. -/
theorem lt_of_before {c₀ : ℝ × Bool} {v w : ℝ} (hv : ¬ Before c₀ v) (hw : Before c₀ w) : w < v :=
  lt_of_not_ge fun h ↦ hv (hw.of_le h)

theorem measurableSet_before : MeasurableSet {p : (ℝ × Bool) × ℝ | Before p.1 p.2} := by
  have h1 : MeasurableSet {p : (ℝ × Bool) × ℝ | p.2 < p.1.1} :=
    measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)
  have h2 : MeasurableSet {p : (ℝ × Bool) × ℝ | p.1.2 = true} :=
    (measurable_snd.comp measurable_fst) (measurableSet_singleton true)
  have h3 : MeasurableSet {p : (ℝ × Bool) × ℝ | p.2 = p.1.1} :=
    measurableSet_eq_fun measurable_snd (measurable_fst.comp measurable_fst)
  exact h1.union (h2.inter h3)

/-- Whether some ring of the clock `e` has a given measurable property is a measurable question. -/
theorem measurableSet_exists_rung {Y : Type*} [MeasurableSpace Y] (e : E) {Q : Y → ℝ → Prop}
    (hQ : MeasurableSet {p : Y × ℝ | Q p.1 p.2}) :
    MeasurableSet {p : Y × (E → Reading) | ∃ v, Rung p.2 e v ∧ Q p.1 v} := by
  have h1 : Measurable fun p : Reading × Y ↦ ∃ i, Q p.2 (p.1.2 i) := by
    refine measurable_rings_prod fun k ↦ ?_
    have h2 : Measurable fun p : (Fin k → ℝ) × Y ↦ ∃ i, Q p.2 (p.1 i) := by
      refine Measurable.exists fun i ↦ measurableSet_setOf.1 ?_
      have h3 : Measurable fun p : (Fin k → ℝ) × Y ↦ (p.2, p.1 i) :=
        measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)
      exact h3 hQ
    exact h2
  have h2 : MeasurableSet {p : Y × (E → Reading) | ∃ i, Q p.1 ((p.2 e).2 i)} := by
    have h3 : Measurable fun p : Y × (E → Reading) ↦ (p.2 e, p.1) :=
      ((measurable_pi_apply e).comp measurable_snd).prodMk measurable_fst
    exact measurableSet_setOf.2 (h1.comp h3)
  have h3 : {p : Y × (E → Reading) | ∃ v, Rung p.2 e v ∧ Q p.1 v} =
      {p : Y × (E → Reading) | ∃ i, Q p.1 ((p.2 e).2 i)} := by
    ext p
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, h⟩
      exact ⟨i, h⟩
    · rintro ⟨i, h⟩
      exact ⟨_, ⟨i, rfl⟩, h⟩
  rw [h3]
  exact h2

/-- The times of all rings of clocks in `Λ` before the moment `c`. -/
def rungs (Λ : Finset E) (c : ℝ × Bool) (ω : E → Reading) : Set ℝ :=
  {v | Before c v ∧ ∃ e ∈ Λ, Rung ω e v}

theorem finite_rungs (Λ : Finset E) (c : ℝ × Bool) (ω : E → Reading) : (rungs Λ c ω).Finite := by
  refine (Λ.finite_toSet.biUnion fun e _ ↦ finite_range (ω e).2).subset fun v hv ↦ ?_
  obtain ⟨_, e, he, hv⟩ := hv
  exact mem_biUnion (Finset.mem_coe.2 he) hv

/-- The time of the last ring before the moment `c`; zero if there is none. -/
noncomputable def lastTime (Λ : Finset E) (c : ℝ × Bool) (ω : E → Reading) : ℝ :=
  sSup (rungs Λ c ω)

theorem measurable_lastTime (Λ : Finset E) :
    Measurable fun z : (ℝ × Bool) × (E → Reading) ↦ lastTime Λ z.1 z.2 := by
  have h1 : ∀ B : Set ℝ, MeasurableSet B →
      MeasurableSet {z : (ℝ × Bool) × (E → Reading) | ∃ v ∈ rungs Λ z.1 z.2, v ∈ B} := by
    intro B hB
    have h2 : {z : (ℝ × Bool) × (E → Reading) | ∃ v ∈ rungs Λ z.1 z.2, v ∈ B} =
        ⋃ e ∈ Λ, {z | ∃ v, Rung z.2 e v ∧ (Before z.1 v ∧ v ∈ B)} := by
      ext z
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨v, ⟨h3, e, he, h4⟩, h5⟩
        exact ⟨e, he, v, h4, h3, h5⟩
      · rintro ⟨e, he, v, h4, h3, h5⟩
        exact ⟨v, ⟨h3, e, he, h4⟩, h5⟩
    rw [h2]
    exact Finset.measurableSet_biUnion Λ fun e _ ↦
      measurableSet_exists_rung e (Q := fun c v ↦ Before c v ∧ v ∈ B)
        (measurableSet_before.inter (measurable_snd hB))
  refine measurable_of_Ioi fun a ↦ ?_
  have h3 : (fun z : (ℝ × Bool) × (E → Reading) ↦ lastTime Λ z.1 z.2) ⁻¹' Ioi a =
      {z | ∃ v ∈ rungs Λ z.1 z.2, v ∈ Ioi a} ∪
        ({z | ∃ v ∈ rungs Λ z.1 z.2, v ∈ univ}ᶜ ∩ {_z | a < 0}) := by
    ext z
    rcases (rungs Λ z.1 z.2).eq_empty_or_nonempty with h | h
    · simp [lastTime, h]
    · have h4 : a < lastTime Λ z.1 z.2 ↔ ∃ v ∈ rungs Λ z.1 z.2, a < v :=
        lt_csSup_iff (finite_rungs Λ z.1 z.2).bddAbove h
      constructor
      · exact fun hz ↦ Or.inl (h4.1 hz)
      · rintro (hz | hz)
        · exact h4.2 hz
        · obtain ⟨v, hv⟩ := h
          exact (hz.1 ⟨v, hv, mem_univ v⟩).elim
  rw [h3]
  exact (h1 _ measurableSet_Ioi).union ((h1 _ MeasurableSet.univ).compl.inter (MeasurableSet.const _))

/-- An induction over the rings: from the moments just before the rings to a later moment. -/
theorem ring_induction (Λ : Finset E) (ω : E → Reading) {motive : ℝ × Bool → Prop}
    (h : ∀ c, (∀ e ∈ Λ, ∀ v, Rung ω e v → Before c v → motive (v, false)) → motive c)
    (c : ℝ × Bool) : motive c := by
  have key : ∀ (n : ℕ) (c : ℝ × Bool), (rungs Λ c ω).ncard ≤ n → motive c := by
    intro n
    induction n with
    | zero =>
      intro c hc
      refine h c fun e he v hv hb ↦ ?_
      have h1 : rungs Λ c ω = ∅ := (ncard_eq_zero (finite_rungs Λ c ω)).1 (Nat.le_zero.1 hc)
      have h2 : v ∈ rungs Λ c ω := ⟨hb, e, he, hv⟩
      rw [h1] at h2
      exact h2.elim
    | succ n ih =>
      intro c hc
      refine h c fun e he v hv hb ↦ ih _ ?_
      have h1 : rungs Λ (v, false) ω ⊂ rungs Λ c ω := by
        have h2 : rungs Λ (v, false) ω ⊆ rungs Λ c ω := fun w hw ↦ ⟨hb.trans hw.1, hw.2⟩
        refine (ssubset_iff_of_subset h2).2 ⟨v, ⟨hb, e, he, hv⟩, fun h3 ↦ ?_⟩
        exact lt_irrefl v (before_false.1 h3.1)
      have h2 := ncard_lt_ncard h1 (finite_rungs Λ c ω)
      omega
  exact key _ c le_rfl

/-- No two rings happen at the same time. -/
structure Simple (ω : E → Reading) : Prop where
  inj : ∀ e, Function.Injective (ω e).2
  one : ∀ e e' v, Rung ω e v → Rung ω e' v → e = e'

/-- The ring of the clock `e` at time `v` is the last one in `Λ` before the moment `c`. -/
structure IsLast (Λ : Finset E) (c : ℝ × Bool) (ω : E → Reading) (e : E) (v : ℝ) : Prop where
  mem : e ∈ Λ
  rung : Rung ω e v
  before : Before c v
  le : ∀ e' ∈ Λ, ∀ w, Rung ω e' w → Before c w → w ≤ v

theorem none_or_last (Λ : Finset E) (c : ℝ × Bool) (ω : E → Reading) :
    (∀ e ∈ Λ, ∀ v, Rung ω e v → ¬ Before c v) ∨ ∃ e v, IsLast Λ c ω e v := by
  rcases (rungs Λ c ω).eq_empty_or_nonempty with h | h
  · refine Or.inl fun e he v hv hb ↦ ?_
    have h2 : v ∈ rungs Λ c ω := ⟨hb, e, he, hv⟩
    rw [h] at h2
    exact h2
  · obtain ⟨h1, e, he, h2⟩ := h.csSup_mem (finite_rungs Λ c ω)
    exact Or.inr ⟨e, _, he, h2, h1, fun e' he' w hw hb ↦
      le_csSup (finite_rungs Λ c ω).bddAbove ⟨hb, e', he', hw⟩⟩

/-- `Y` is the front after the rings of the clocks in `Λ`, from the start `h₀`. -/
structure IsState (mv : E → Front → Front) (h₀ : Front) (Λ : Finset E)
    (Y : ℝ × Bool → (E → Reading) → Front) : Prop where
  measurable : Measurable fun z : (ℝ × Bool) × (E → Reading) ↦ Y z.1 z.2
  none : ∀ c ω, Simple ω → (∀ e ∈ Λ, ∀ v, Rung ω e v → ¬ Before c v) → Y c ω = h₀
  last : ∀ c ω, Simple ω → ∀ e v, IsLast Λ c ω e v → Y c ω = mv e (Y (v, false) ω)

/-! ### Existence -/

theorem foldr_ite_eq {A : Type*} {P : E → Prop} [DecidablePred P] {f : E → A} {a : A} {e : E}
    (hP : P e) : ∀ L : List E, e ∈ L → (∀ e' ∈ L, P e' → e' = e) →
      L.foldr (fun e' b ↦ if P e' then f e' else b) a = f e
  | [], he, _ => absurd he List.not_mem_nil
  | e' :: L, he, hu => by
    rw [List.foldr_cons]
    by_cases h : P e'
    · rw [if_pos h, hu e' List.mem_cons_self h]
    · rw [if_neg h]
      refine foldr_ite_eq hP L ?_ fun e'' h1 h2 ↦ hu e'' (List.mem_cons_of_mem _ h1) h2
      rcases List.mem_cons.1 he with h1 | h1
      · rw [h1] at hP
        exact absurd hP h
      · exact h1

theorem foldr_ite_none {A : Type*} {P : E → Prop} [DecidablePred P] {f : E → A} {a : A} :
    ∀ L : List E, (∀ e' ∈ L, ¬ P e') → L.foldr (fun e' b ↦ if P e' then f e' else b) a = a
  | [], _ => rfl
  | e' :: L, hu => by
    rw [List.foldr_cons, if_neg (hu e' List.mem_cons_self)]
    exact foldr_ite_none L fun e'' h ↦ hu e'' (List.mem_cons_of_mem _ h)

open Classical in
/-- The front after the last `n` rings before the moment `c`, if the front before them was `h₀`. -/
noncomputable def stateN (mv : E → Front → Front) (h₀ : Front) (Λ : Finset E) :
    ℕ → ℝ × Bool → (E → Reading) → Front
  | 0, _, _ => h₀
  | n + 1, c, ω => Λ.toList.foldr (fun e b ↦
      if Before c (lastTime Λ c ω) ∧ Rung ω e (lastTime Λ c ω) then
        mv e (stateN mv h₀ Λ n (lastTime Λ c ω, false) ω) else b) h₀

variable {mv : E → Front → Front} {h₀ : Front} {Λ : Finset E}

theorem measurable_stateN (hmv : ∀ e, Measurable (mv e)) (n : ℕ) :
    Measurable fun z : (ℝ × Bool) × (E → Reading) ↦ stateN mv h₀ Λ n z.1 z.2 := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 := measurable_lastTime Λ
    have h2 : MeasurableSet {z : (ℝ × Bool) × (E → Reading) | Before z.1 (lastTime Λ z.1 z.2)} :=
      (measurable_fst.prodMk h1) measurableSet_before
    have h3 : ∀ e, MeasurableSet
        {z : (ℝ × Bool) × (E → Reading) | Rung z.2 e (lastTime Λ z.1 z.2)} := by
      intro e
      have h4 : MeasurableSet {p : ℝ × (E → Reading) | ∃ v, Rung p.2 e v ∧ p.1 = v} :=
        measurableSet_exists_rung e (Q := fun t v ↦ t = v)
          (measurableSet_eq_fun measurable_fst measurable_snd)
      have h5 : {z : (ℝ × Bool) × (E → Reading) | Rung z.2 e (lastTime Λ z.1 z.2)} =
          (fun z ↦ (lastTime Λ z.1 z.2, z.2)) ⁻¹'
            {p : ℝ × (E → Reading) | ∃ v, Rung p.2 e v ∧ p.1 = v} := by
        ext z
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, h'⟩ ↦ by
          change Rung z.2 e (lastTime Λ z.1 z.2)
          rwa [show lastTime Λ z.1 z.2 = _ from h']⟩
      rw [h5]
      exact (h1.prodMk measurable_snd) h4
    have h6 : Measurable fun z : (ℝ × Bool) × (E → Reading) ↦
        stateN mv h₀ Λ n (lastTime Λ z.1 z.2, false) z.2 :=
      ih.comp ((h1.prodMk measurable_const).prodMk measurable_snd)
    have h7 : ∀ L : List E, Measurable fun z : (ℝ × Bool) × (E → Reading) ↦
        L.foldr (fun e b ↦ if Before z.1 (lastTime Λ z.1 z.2) ∧ Rung z.2 e (lastTime Λ z.1 z.2) then
          mv e (stateN mv h₀ Λ n (lastTime Λ z.1 z.2, false) z.2) else b) h₀ := by
      intro L
      induction L with
      | nil => exact measurable_const
      | cons e L ihL => exact Measurable.ite (h2.inter (h3 e)) ((hmv e).comp h6) ihL
    exact h7 Λ.toList

theorem stateN_none {c : ℝ × Bool} {ω : E → Reading}
    (h : ∀ e ∈ Λ, ∀ v, Rung ω e v → ¬ Before c v) (n : ℕ) : stateN mv h₀ Λ n c ω = h₀ := by
  classical
  cases n with
  | zero => rfl
  | succ n =>
    rw [stateN]
    exact foldr_ite_none _ fun e he h1 ↦ h e (Finset.mem_toList.1 he) _ h1.2 h1.1

theorem stateN_last {c : ℝ × Bool} {ω : E → Reading} (hω : Simple ω) {e : E} {v : ℝ}
    (h : IsLast Λ c ω e v) (n : ℕ) :
    stateN mv h₀ Λ (n + 1) c ω = mv e (stateN mv h₀ Λ n (v, false) ω) := by
  classical
  have h1 : lastTime Λ c ω = v := IsGreatest.csSup_eq
    ⟨⟨h.before, e, h.mem, h.rung⟩, fun w ⟨h2, e', he', h3⟩ ↦ h.le e' he' w h3 h2⟩
  rw [stateN, h1]
  exact foldr_ite_eq (P := fun e' ↦ Before c v ∧ Rung ω e' v)
    (f := fun e' ↦ mv e' (stateN mv h₀ Λ n (v, false) ω)) ⟨h.before, h.rung⟩ _
    (Finset.mem_toList.2 h.mem) fun e' _ h2 ↦ hω.one e' e v h2.2 h.rung

/-- **The front after the rings of finitely many clocks exists**, as a measurable function of time and
clocks. -/
theorem exists_state (hmv : ∀ e, Measurable (mv e)) (h₀ : Front) (Λ : Finset E) :
    ∃ Y : ℝ × Bool → (E → Reading) → Front, IsState mv h₀ Λ Y := by
  obtain ⟨Z, hZ, h1⟩ := exists_limit (measurable_stateN (h₀ := h₀) (Λ := Λ) hmv)
  have h2 : ∀ ω, Simple ω → ∀ c, ∃ N, ∀ n ≥ N, stateN mv h₀ Λ n c ω = stateN mv h₀ Λ N c ω := by
    intro ω hω
    refine ring_induction Λ ω fun c ih ↦ ?_
    rcases none_or_last Λ c ω with h | ⟨e, v, h⟩
    · exact ⟨0, fun n _ ↦ by rw [stateN_none h, stateN_none h]⟩
    · obtain ⟨N, hN⟩ := ih e h.mem v h.rung h.before
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [stateN_last hω h, stateN_last hω h, hN k (Nat.le_of_succ_le_succ hn)]
  have h3 : ∀ ω, Simple ω → ∀ c, ∃ N, ∀ n ≥ N, stateN mv h₀ Λ n c ω = Z (c, ω) := by
    intro ω hω c
    obtain ⟨N, hN⟩ := h2 ω hω c
    refine ⟨N, fun n hn ↦ Subtype.ext (funext fun x ↦ ?_)⟩
    have h4 := h1 (c, ω) (fun x ↦ ⟨N, fun n hn ↦ by rw [hN n hn]⟩) x
    obtain ⟨k, h5, h6⟩ := (h4.and (eventually_ge_atTop N)).exists
    have h7 : stateN mv h₀ Λ k c ω x = Z (c, ω) x := h5
    rw [hN n hn, ← hN k h6]
    exact h7
  refine ⟨fun c ω ↦ Z (c, ω), hZ, fun c ω hω h ↦ ?_, fun c ω hω e v h ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h3 ω hω c
    rw [← hN N le_rfl, stateN_none h]
  · obtain ⟨N, hN⟩ := h3 ω hω c
    obtain ⟨N', hN'⟩ := h3 ω hω (v, false)
    rw [← hN (max N N' + 1) ((le_max_left _ _).trans (Nat.le_succ _)), stateN_last hω h,
      hN' _ (le_max_right _ _)]

end

end FiniteRangeExclusion.Growth.Line
