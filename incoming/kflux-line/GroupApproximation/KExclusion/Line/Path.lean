import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.DenselyOrdered
import GroupApproximation.KExclusion.Statement

/-!
# K-exclusion: the clocks determine the course of events

This file has no probability in it.  Let the clocks show readings with the following properties
(`Sparse`): no ring at the time zero, finitely many rings of each bond up to each time, and, for
each time `t`, bonds arbitrarily far to the left and to the right that don't ring up to `t`.  Then
there is exactly one course of events for every start (`existsUnique_runs`).

*Idea.*  What a ring of the bond `i` at the time `t` does depends on the last rings before `t` of
the bonds `i - 1`, `i`, `i + 1`, these depend on earlier rings, and so on.  Going back in this way
one never crosses a bond that doesn't ring up to `t`, so one stays among finitely many rings and
comes to an end (`wellFounded_earlier`).  Therefore the numbers of crossings just before each time
are given by recursion (`exists_before`), and every course of events has these numbers
(`eq_before`).

That silent bonds cut the line into finite pieces is the argument of T. E. Harris (1972) for
the existence of particle systems.
-/

set_option autoImplicit false

open Filter Set
open scoped NNReal Topology

namespace GroupApproximation.KExclusion

variable {K : ℕ} {η : ℤ → ℕ}

/-! ### One ring -/

open Classical in
/-- The number of crossings of the bond `i` after a ring of this bond, if the numbers were `c` just
before. -/
noncomputable def ringMove (K : ℕ) (η c : ℤ → ℕ) (i : ℤ) : ℕ :=
  if CanMove K η c i then c i + 1 else c i

/-- A ring depends only on the bond itself and its two neighbours. -/
theorem ringMove_congr {c c' : ℤ → ℕ} {i : ℤ}
    (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → c j = c' j) : ringMove K η c i = ringMove K η c' i := by
  have h₁ := h (i - 1) le_rfl (by omega)
  have h₂ := h i (by omega) (by omega)
  have h₃ := h (i + 1) (by omega) le_rfl
  have h₄ : i + 1 - 1 = i := by omega
  have hc : CanMove K η c i ↔ CanMove K η c' i := by
    unfold CanMove load
    rw [h₄, h₁, h₂, h₃]
  unfold ringMove
  by_cases h₅ : CanMove K η c i
  · rw [if_pos h₅, if_pos (hc.1 h₅), h₂]
  · rw [if_neg h₅, if_neg fun h₆ ↦ h₅ (hc.2 h₆), h₂]

/-! ### The last ring -/

section After

variable {F : ℝ≥0 → ℤ → ℕ} {s : Set ℝ≥0} {i : ℤ} {r : ℝ≥0}

theorem exists_last (hs : s.Finite) (hne : s.Nonempty) : ∃ r, IsGreatest s r := by
  have h := hs.toFinset.isGreatest_max' (hs.toFinset_nonempty.2 hne)
  rw [hs.coe_toFinset] at h
  exact ⟨_, h⟩

open Classical in
/-- The number of crossings of the bond `i` after its rings in the set `s`, if `F r` are the numbers
just before the time `r`: only the last ring counts.  Without a ring the number is zero. -/
noncomputable def countAfter (K : ℕ) (η : ℤ → ℕ) (F : ℝ≥0 → ℤ → ℕ) (s : Set ℝ≥0) (i : ℤ) : ℕ :=
  if h : ∃ r, IsGreatest s r then ringMove K η (F h.choose) i else 0

theorem countAfter_last (h : IsGreatest s r) : countAfter K η F s i = ringMove K η (F r) i := by
  have h₁ : ∃ r, IsGreatest s r := ⟨r, h⟩
  unfold countAfter
  rw [dif_pos h₁, h₁.choose_spec.unique h]

theorem countAfter_of_not (h : ¬ ∃ r, IsGreatest s r) : countAfter K η F s i = 0 := by
  unfold countAfter
  rw [dif_neg h]

theorem countAfter_empty : countAfter K η F ∅ i = 0 :=
  countAfter_of_not fun ⟨r, h⟩ ↦ notMem_empty r h.1

end After

/-! ### Going back in time -/

/-- What a ring of the bond `q.2` before the time `q.1` needs: `p.1` is the time of such a ring, and
`p.2` is this bond or one of its neighbours. -/
def Earlier (R : ℤ → ℝ≥0 → Prop) (p q : ℝ≥0 × ℤ) : Prop :=
  p.1 < q.1 ∧ R q.2 p.1 ∧ q.2 - 1 ≤ p.2 ∧ p.2 ≤ q.2 + 1

/-- The properties of the rings that are used; `R i r` says that the bond `i` rings at the time
`r`. -/
structure Sparse (R : ℤ → ℝ≥0 → Prop) : Prop where
  pos : ∀ i r, R i r → 0 < r
  finite : ∀ i t, {r | r ≤ t ∧ R i r}.Finite
  left : ∀ i t, ∃ a, a ≤ i ∧ ∀ r, r ≤ t → ¬ R a r
  right : ∀ i t, ∃ b, i ≤ b ∧ ∀ r, r ≤ t → ¬ R b r

/-- Going back in time comes to an end, because it stays between two silent bonds. -/
theorem wellFounded_earlier {R : ℤ → ℝ≥0 → Prop} (hR : Sparse R) : WellFounded (Earlier R) := by
  classical
  refine WellFounded.intro ?_
  rintro ⟨T, i⟩
  obtain ⟨a, ha, ha'⟩ := hR.left i T
  obtain ⟨b, hb, hb'⟩ := hR.right i T
  have hS : (⋃ j ∈ Icc a b, {r | r ≤ T ∧ R j r}).Finite :=
    (finite_Icc a b).biUnion fun j _ ↦ hR.finite j T
  have key : ∀ n : ℕ, ∀ t, t ≤ T → ∀ j, a ≤ j → j ≤ b →
      (hS.toFinset.filter (· < t)).card = n → Acc (Earlier R) (t, j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht j hj hj' hn
      refine Acc.intro _ ?_
      rintro ⟨r, l⟩ h
      have h₁ : r < t := h.1
      have h₂ : R j r := h.2.1
      have h₃ : j - 1 ≤ l := h.2.2.1
      have h₄ : l ≤ j + 1 := h.2.2.2
      have hr : r ≤ T := h₁.le.trans ht
      have hja : j ≠ a := fun e ↦ ha' r hr (e ▸ h₂)
      have hjb : j ≠ b := fun e ↦ hb' r hr (e ▸ h₂)
      have hrS : r ∈ hS.toFinset :=
        hS.mem_toFinset.2 (mem_biUnion (show j ∈ Icc a b from ⟨hj, hj'⟩) ⟨hr, h₂⟩)
      have hsub : hS.toFinset.filter (· < r) ⊆ hS.toFinset.filter (· < t) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans h₁⟩
      have hlt : (hS.toFinset.filter (· < r)).card < (hS.toFinset.filter (· < t)).card :=
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
          ⟨r, Finset.mem_filter.2 ⟨hrS, h₁⟩, fun h' ↦ lt_irrefl r (Finset.mem_filter.1 h').2⟩)
      exact ih _ (hlt.trans_eq hn) r hr l (by omega) (by omega) rfl
  exact key _ T le_rfl i ha hb rfl

/-- **The recursion.**  There are numbers `F t i`, the crossings of the bond `i` just before the
time `t`, that are given by the last ring of `i` before `t` and the numbers just before it. -/
theorem exists_before (K : ℕ) (η : ℤ → ℕ) {R : ℤ → ℝ≥0 → Prop} (hR : Sparse R) :
    ∃ F : ℝ≥0 → ℤ → ℕ, ∀ t i, F t i = countAfter K η F {r | r < t ∧ R i r} i := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : ℝ≥0 × ℤ → ℕ, ∀ q, f q = countAfter K η
      (fun r j ↦ if _h : Earlier R (r, j) q then f (r, j) else 0) {r | r < q.1 ∧ R q.2 r} q.2 :=
    ⟨(wellFounded_earlier hR).fix fun q prev ↦ countAfter K η
      (fun r j ↦ if h : Earlier R (r, j) q then prev (r, j) h else 0) {r | r < q.1 ∧ R q.2 r} q.2,
      fun q ↦ (wellFounded_earlier hR).fix_eq _ q⟩
  refine ⟨fun t i ↦ f (t, i), fun t i ↦ (hf (t, i)).trans ?_⟩
  by_cases h : ∃ r, IsGreatest {r | r < t ∧ R i r} r
  · obtain ⟨r, hr⟩ := h
    refine (countAfter_last hr).trans (Eq.trans ?_ (countAfter_last hr).symm)
    exact ringMove_congr fun j hj hj' ↦ dif_pos ⟨hr.1.1, hr.1.2, hj, hj'⟩
  · exact (countAfter_of_not h).trans (countAfter_of_not h).symm

/-! ### Existence -/

/-- Just before the time `t` all earlier rings of the bond `i` are over. -/
theorem Sparse.eventually_over {R : ℤ → ℝ≥0 → Prop} (hR : Sparse R) (i : ℤ) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[<] t, ∀ r, R i r → r < t → r ≤ s := by
  have h : ∀ᶠ s in 𝓝[<] t, ∀ r ∈ {r | r ≤ t ∧ R i r}, r < t → r ≤ s := by
    refine (eventually_all_finite (hR.finite i t)).2 fun r _ ↦ ?_
    by_cases h : r < t
    · filter_upwards [Ioo_mem_nhdsLT h] with s hs _
      exact hs.1.le
    · exact Eventually.of_forall fun _ h' ↦ absurd h' h
  filter_upwards [h] with s hs r h₁ h₂
  exact hs r ⟨h₂.le, h₁⟩ h₂

/-- The course of events, if `F` are the numbers just before each time. -/
noncomputable def path (K : ℕ) (η : ℤ → ℕ) (F : ℝ≥0 → ℤ → ℕ) (R : ℤ → ℝ≥0 → Prop) (t : ℝ≥0)
    (i : ℤ) : ℕ :=
  countAfter K η F {r | r ≤ t ∧ R i r} i

variable {ω : Clocks} {F : ℝ≥0 → ℤ → ℕ}

/-- The numbers of the recursion give a course of events. -/
theorem runs_path (hω : Sparse (RingsAt ω))
    (hF : ∀ t i, F t i = countAfter K η F {r | r < t ∧ RingsAt ω i r} i) :
    Runs K η ω (path K η F (RingsAt ω)) where
  start i := by
    have h : {r : ℝ≥0 | r ≤ 0 ∧ RingsAt ω i r} = ∅ :=
      eq_empty_of_forall_notMem fun r hr ↦ absurd (hω.pos i r hr.2) (not_lt.2 hr.1)
    unfold path
    rw [h, countAfter_empty]
  still i s t hst h := by
    have e : {r | r ≤ t ∧ RingsAt ω i r} = {r | r ≤ s ∧ RingsAt ω i r} := by
      ext r
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨not_lt.1 fun h₃ ↦ h r h₃ h₁ h₂, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁.trans hst, h₂⟩
    unfold path
    rw [e]
  ring i t h := by
    filter_upwards [hω.eventually_over (i - 1) t, hω.eventually_over i t,
      hω.eventually_over (i + 1) t, self_mem_nhdsWithin] with s h₁ h₂ h₃ hs
    have hs' : s < t := hs
    have key : ∀ j, (∀ r, RingsAt ω j r → r < t → r ≤ s) →
        F t j = path K η F (RingsAt ω) s j := by
      intro j hj
      have e : {r | r < t ∧ RingsAt ω j r} = {r | r ≤ s ∧ RingsAt ω j r} := by
        ext r
        exact ⟨fun h' ↦ ⟨hj r h'.2 h'.1, h'.2⟩, fun h' ↦ ⟨h'.1.trans_lt hs', h'.2⟩⟩
      exact (hF t j).trans (congrArg (fun S ↦ countAfter K η F S j) e)
    have last : IsGreatest {r | r ≤ t ∧ RingsAt ω i r} t := ⟨⟨le_rfl, h⟩, fun r hr ↦ hr.1⟩
    have e₁ : path K η F (RingsAt ω) t i = ringMove K η (F t) i := countAfter_last last
    have e₂ : ringMove K η (F t) i = ringMove K η (path K η F (RingsAt ω) s) i := by
      refine ringMove_congr fun j hj hj' ↦ key j ?_
      rcases (by omega : j = i - 1 ∨ j = i ∨ j = i + 1) with e | e | e
      · rw [e]
        exact h₁
      · rw [e]
        exact h₂
      · rw [e]
        exact h₃
    exact e₁.trans e₂

/-! ### Uniqueness -/

/-- At a ring the number of crossings is that of the recursion, if this holds just before for the
bond and its neighbours. -/
theorem ring_eq (hω : Sparse (RingsAt ω)) {c : ℝ≥0 → ℤ → ℕ} (hc : Runs K η ω c) {i : ℤ} {r : ℝ≥0}
    (hr : RingsAt ω i r)
    (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → ∀ᶠ s in 𝓝[<] r, c s j = F r j) :
    c r i = ringMove K η (F r) i := by
  have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hω.pos i r hr⟩
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := ((hc.ring i r hr).and ((h (i - 1) le_rfl (by omega)).and
    ((h i (by omega) (by omega)).and (h (i + 1) (by omega) le_rfl)))).exists
  have e₁ : c r i = ringMove K η (c s) i := h₁
  refine e₁.trans (ringMove_congr fun j hj hj' ↦ ?_)
  rcases (by omega : j = i - 1 ∨ j = i ∨ j = i + 1) with e | e | e
  · rw [e]
    exact h₂
  · rw [e]
    exact h₃
  · rw [e]
    exact h₄

/-- Every course of events has the numbers of the recursion just before each time. -/
theorem eq_before (hω : Sparse (RingsAt ω))
    (hF : ∀ t i, F t i = countAfter K η F {r | r < t ∧ RingsAt ω i r} i) {c : ℝ≥0 → ℤ → ℕ}
    (hc : Runs K η ω c) :
    ∀ q : ℝ≥0 × ℤ, 0 < q.1 → ∀ᶠ s in 𝓝[<] q.1, c s q.2 = F q.1 q.2 := by
  intro q
  refine (wellFounded_earlier hω).induction q ?_
  rintro ⟨t, i⟩ ih _
  have goal : ∀ᶠ s in 𝓝[<] t, c s i = F t i := by
    rw [hF t i]
    by_cases hne : {r | r < t ∧ RingsAt ω i r}.Nonempty
    · have hfin : {r | r < t ∧ RingsAt ω i r}.Finite :=
        (hω.finite i t).subset fun r hr ↦ ⟨hr.1.le, hr.2⟩
      obtain ⟨r, hr⟩ := exists_last hfin hne
      have h₁ : c r i = ringMove K η (F r) i := ring_eq hω hc hr.1.2 fun j hj hj' ↦
        ih (r, j) ⟨hr.1.1, hr.1.2, hj, hj'⟩ (hω.pos i r hr.1.2)
      rw [countAfter_last hr, ← h₁]
      filter_upwards [Ioo_mem_nhdsLT hr.1.1] with s hs
      exact hc.still i r s hs.1.le fun v hv hv' hv'' ↦
        absurd (hr.2 ⟨hv'.trans_lt hs.2, hv''⟩) (not_le.2 hv)
    · rw [not_nonempty_iff_eq_empty.1 hne, countAfter_empty]
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hc.still i 0 s (by simp) fun v _ hv' hv'' ↦
        hne ⟨v, lt_of_le_of_lt hv' hs, hv''⟩).trans (hc.start i)
  exact goal

/-- Every course of events is that of the recursion. -/
theorem eq_path (hω : Sparse (RingsAt ω))
    (hF : ∀ t i, F t i = countAfter K η F {r | r < t ∧ RingsAt ω i r} i) {c : ℝ≥0 → ℤ → ℕ}
    (hc : Runs K η ω c) (t : ℝ≥0) (i : ℤ) : c t i = path K η F (RingsAt ω) t i := by
  unfold path
  by_cases hne : {r | r ≤ t ∧ RingsAt ω i r}.Nonempty
  · obtain ⟨r, hr⟩ := exists_last (hω.finite i t) hne
    have h₁ : c r i = ringMove K η (F r) i := ring_eq hω hc hr.1.2 fun j _ _ ↦
      eq_before hω hF hc (r, j) (hω.pos i r hr.1.2)
    rw [countAfter_last hr, ← h₁]
    exact hc.still i r t hr.1.1 fun v hv hv' hv'' ↦ absurd (hr.2 ⟨hv', hv''⟩) (not_le.2 hv)
  · rw [not_nonempty_iff_eq_empty.1 hne, countAfter_empty]
    exact (hc.still i 0 t (by simp) fun v _ hv' hv'' ↦ hne ⟨v, hv', hv''⟩).trans (hc.start i)

/-- **For such readings of the clocks there is exactly one course of events, from every start.** -/
theorem existsUnique_runs (K : ℕ) (η : ℤ → ℕ) (hω : Sparse (RingsAt ω)) :
    ∃! c, Runs K η ω c := by
  obtain ⟨F, hF⟩ := exists_before K η hω
  exact ⟨path K η F (RingsAt ω), runs_path hω hF, fun c hc ↦
    funext fun t ↦ funext fun i ↦ eq_path hω hF hc t i⟩

end GroupApproximation.KExclusion
