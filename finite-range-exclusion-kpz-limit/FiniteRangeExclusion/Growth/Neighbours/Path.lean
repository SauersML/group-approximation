/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Rules with neighbours on the line: the rings determine the path

At each place of `ℤ` there is a value in `V`.  Every place has a clock.  When the clock of the place
`i` rings, the value at `i` is replaced by `u i a b c`, where `a`, `b`, `c` are the values at
`i - 1`, `i`, `i + 1` just before; the other values stay.  `Follows u x₀ R x` says that `x` is a
path of this kind from the start `x₀`, where `R i r` means that the place `i` rings at the time `r`.

There is no probability in this file.  The rings are supposed to be `Sparse`: none at the time zero,
finitely many of each place up to each time, and for each time `t` places arbitrarily far to the
left and to the right that don't ring up to `t`.  Then

* there is exactly one path, `course u x₀ R` (`existsUnique_follows`);
* it is the limit of what one gets by going back at most `n` rings, and each value is reached for a
  finite `n` (`eventually_course`);
* up to a time `t` the values between two silent places depend only on the rings between them
  (`course_congr`), so the rings in a large box give the same value (`eventually_course_only`);
* if a ring raises a natural number by at most one, then the value is at most the start plus the
  number of rings (`Follows.le_ncard`).

*Idea.*  What a ring does depends on the last rings before it at the place itself and at its two
neighbours, these depend on earlier rings, and so on.  Going back like this one never crosses a
silent place, so one stays among finitely many rings and comes to an end (`wellFounded_earlier`).

That silent places cut the line into finite pieces is the argument of T. E. Harris (1972) for the
existence of particle systems.
-/

@[expose] public section


set_option autoImplicit false

open Filter Set
open scoped NNReal Topology

namespace FiniteRangeExclusion.Growth.Neighbours

variable {V : Type*}

/-! ### Paths -/

/-- The value at `i` after a ring of `i`, if the values were `x` just before. -/
def move (u : ℤ → V → V → V → V) (x : ℤ → V) (i : ℤ) : V :=
  u i (x (i - 1)) (x i) (x (i + 1))

theorem move_congr {u : ℤ → V → V → V → V} {x y : ℤ → V} {i : ℤ}
    (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → x j = y j) : move u x i = move u y i := by
  unfold move
  rw [h (i - 1) le_rfl (by omega), h i (by omega) (by omega), h (i + 1) (by omega) le_rfl]

/-- `x t i` is the value at the place `i` at the time `t`, if the start is `x₀` and the rings are
`R`. -/
structure Follows (u : ℤ → V → V → V → V) (x₀ : ℤ → V) (R : ℤ → ℝ≥0 → Prop)
    (x : ℝ≥0 → ℤ → V) : Prop where
  start : ∀ i, x 0 i = x₀ i
  still : ∀ i s t, s ≤ t → (∀ r, s < r → r ≤ t → ¬ R i r) → x t i = x s i
  ring : ∀ i t, R i t → ∀ᶠ s in 𝓝[<] t, x t i = move u (x s) i

/-- The properties of the rings that are used. -/
structure Sparse (R : ℤ → ℝ≥0 → Prop) : Prop where
  pos : ∀ i r, R i r → 0 < r
  finite : ∀ i t, {r | r ≤ t ∧ R i r}.Finite
  left : ∀ i t, ∃ a, a ≤ i ∧ ∀ r, r ≤ t → ¬ R a r
  right : ∀ i t, ∃ b, i ≤ b ∧ ∀ r, r ≤ t → ¬ R b r

variable {u : ℤ → V → V → V → V} {x₀ : ℤ → V} {R R' : ℤ → ℝ≥0 → Prop}

/-- A set of rings of one place up to some time is empty or has a last ring. -/
theorem Sparse.empty_or_last (hR : Sparse R) {i : ℤ} {t : ℝ≥0} {s : Set ℝ≥0}
    (hs : s ⊆ {r | r ≤ t ∧ R i r}) : s = ∅ ∨ ∃ r, IsGreatest s r ∧ 0 < r := by
  rcases s.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · have hf : s.Finite := (hR.finite i t).subset hs
    have h₁ : sSup s ∈ s := h.csSup_mem hf
    exact Or.inr ⟨sSup s, ⟨h₁, fun r hr ↦ le_csSup hf.bddAbove hr⟩, hR.pos i _ (hs h₁).2⟩

/-! ### Going back in time -/

/-- What a ring of the place `q.2` before the time `q.1` needs: `p.1` is the time of such a ring,
and `p.2` is this place or one of its neighbours. -/
def Earlier (R : ℤ → ℝ≥0 → Prop) (p q : ℝ≥0 × ℤ) : Prop :=
  p.1 < q.1 ∧ R q.2 p.1 ∧ q.2 - 1 ≤ p.2 ∧ p.2 ≤ q.2 + 1

/-- Going back in time comes to an end, because it stays between two silent places. -/
theorem wellFounded_earlier (hR : Sparse R) : WellFounded (Earlier R) := by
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

/-! ### The last ring -/

/-- The value at `i` after the rings of `i` in the set `s`, if `F r` are the values just before the
time `r`: only the last ring counts.  Without a ring it is the start. -/
noncomputable def after (u : ℤ → V → V → V → V) (x₀ : ℤ → V) (F : ℝ≥0 → ℤ → V) (s : Set ℝ≥0)
    (i : ℤ) : V :=
  if 0 < sSup s then move u (F (sSup s)) i else x₀ i

section After

variable {F F' : ℝ≥0 → ℤ → V} {s : Set ℝ≥0} {i : ℤ} {r : ℝ≥0}

theorem after_last (h : IsGreatest s r) (h₀ : 0 < r) :
    after u x₀ F s i = move u (F r) i := by
  unfold after
  rw [h.csSup_eq, if_pos h₀]

theorem after_empty : after u x₀ F ∅ i = x₀ i := by
  have h : ¬ 0 < sSup (∅ : Set ℝ≥0) := by
    rw [csSup_empty]
    exact not_lt_bot
  unfold after
  rw [if_neg h]

theorem after_congr (h : s = ∅ ∨ ∃ r, (IsGreatest s r ∧ 0 < r) ∧
    ∀ j, i - 1 ≤ j → j ≤ i + 1 → F r j = F' r j) :
    after u x₀ F s i = after u x₀ F' s i := by
  rcases h with rfl | ⟨r, ⟨hr, h₀⟩, h⟩
  · rw [after_empty, after_empty]
  · rw [after_last hr h₀, after_last hr h₀]
    exact move_congr h

theorem eventually_after {G : ℕ → ℝ≥0 → ℤ → V} (h : s = ∅ ∨ ∃ r, (IsGreatest s r ∧ 0 < r) ∧
    ∀ j, i - 1 ≤ j → j ≤ i + 1 → ∀ᶠ n in atTop, G n r j = F r j) :
    ∀ᶠ n in atTop, after u x₀ (G n) s i = after u x₀ F s i := by
  rcases h with rfl | ⟨r, hr, h⟩
  · exact Eventually.of_forall fun n ↦ by rw [after_empty, after_empty]
  · filter_upwards [h (i - 1) le_rfl (by omega), h i (by omega) (by omega),
      h (i + 1) (by omega) le_rfl] with n h₁ h₂ h₃
    refine after_congr (Or.inr ⟨r, hr, fun j hj hj' ↦ ?_⟩)
    rcases (by omega : j = i - 1 ∨ j = i ∨ j = i + 1) with e | e | e
    · rw [e]
      exact h₁
    · rw [e]
      exact h₂
    · rw [e]
      exact h₃

end After

/-! ### The values just before a time -/

/-- The value at `i` just before the time `t`, if one goes back at most `n` rings and takes the
start there. -/
noncomputable def stage (u : ℤ → V → V → V → V) (x₀ : ℤ → V) (R : ℤ → ℝ≥0 → Prop) :
    ℕ → ℝ≥0 → ℤ → V
  | 0, _, i => x₀ i
  | n + 1, t, i => after u x₀ (stage u x₀ R n) {r | r < t ∧ R i r} i

open Classical in
/-- The value at `i` just before the time `t`: what `stage` gives for all large `n`. -/
noncomputable def before (u : ℤ → V → V → V → V) (x₀ : ℤ → V) (R : ℤ → ℝ≥0 → Prop) (t : ℝ≥0)
    (i : ℤ) : V :=
  if h : ∃ v, ∀ᶠ n in atTop, stage u x₀ R n t i = v then h.choose else x₀ i

theorem subset_of_lt {i : ℤ} {t : ℝ≥0} : {r | r < t ∧ R i r} ⊆ {r | r ≤ t ∧ R i r} :=
  fun _ hr ↦ ⟨hr.1.le, hr.2⟩

/-- For large `n` nothing changes any more. -/
theorem eventually_before_aux (hR : Sparse R) : ∀ q : ℝ≥0 × ℤ,
    (∀ᶠ n in atTop, stage u x₀ R n q.1 q.2 = before u x₀ R q.1 q.2) ∧
      before u x₀ R q.1 q.2 = after u x₀ (before u x₀ R) {r | r < q.1 ∧ R q.2 r} q.2 := by
  intro q
  induction (wellFounded_earlier hR).apply q with | intro q _ ih =>
  obtain ⟨t, i⟩ := q
  have h₁ : ∀ᶠ n in atTop, after u x₀ (stage u x₀ R n) {r | r < t ∧ R i r} i =
      after u x₀ (before u x₀ R) {r | r < t ∧ R i r} i := by
    refine eventually_after ((hR.empty_or_last subset_of_lt).imp_right ?_)
    rintro ⟨r, hr⟩
    exact ⟨r, hr, fun j hj hj' ↦ (ih (r, j) ⟨hr.1.1.1, hr.1.1.2, hj, hj'⟩).1⟩
  have h₂ : ∀ᶠ n in atTop, stage u x₀ R n t i =
      after u x₀ (before u x₀ R) {r | r < t ∧ R i r} i := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h₁
    refine eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hN m (by omega)
  have h₃ : ∃ v, ∀ᶠ n in atTop, stage u x₀ R n t i = v := ⟨_, h₂⟩
  have h₄ : ∀ᶠ n in atTop, stage u x₀ R n t i = before u x₀ R t i := by
    have e : before u x₀ R t i = h₃.choose := by
      unfold before
      rw [dif_pos h₃]
    rw [e]
    exact h₃.choose_spec
  obtain ⟨n, h₅, h₆⟩ := (h₄.and h₂).exists
  exact ⟨h₄, h₅.symm.trans h₆⟩

theorem eventually_before (hR : Sparse R) (t : ℝ≥0) (i : ℤ) :
    ∀ᶠ n in atTop, stage u x₀ R n t i = before u x₀ R t i :=
  (eventually_before_aux hR (t, i)).1

/-- **The recursion.** -/
theorem before_eq (hR : Sparse R) (t : ℝ≥0) (i : ℤ) :
    before u x₀ R t i = after u x₀ (before u x₀ R) {r | r < t ∧ R i r} i :=
  (eventually_before_aux hR (t, i)).2

/-! ### The path exists -/

/-- The value at `i` at the time `t`. -/
noncomputable def course (u : ℤ → V → V → V → V) (x₀ : ℤ → V) (R : ℤ → ℝ≥0 → Prop) (t : ℝ≥0)
    (i : ℤ) : V :=
  after u x₀ (before u x₀ R) {r | r ≤ t ∧ R i r} i

/-- Going back at most `n` rings gives the right value for all large `n`. -/
theorem eventually_course (hR : Sparse R) (t : ℝ≥0) (i : ℤ) :
    ∀ᶠ n in atTop, after u x₀ (stage u x₀ R n) {r | r ≤ t ∧ R i r} i = course u x₀ R t i := by
  refine eventually_after ((hR.empty_or_last Subset.rfl).imp_right ?_)
  rintro ⟨r, hr⟩
  exact ⟨r, hr, fun j _ _ ↦ eventually_before hR r j⟩

/-- Just before the time `t` all earlier rings of the place `i` are over. -/
theorem Sparse.eventually_over (hR : Sparse R) (i : ℤ) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[<] t, ∀ r, R i r → r < t → r ≤ s := by
  have h : ∀ᶠ s in 𝓝[<] t, ∀ r ∈ {r | r ≤ t ∧ R i r}, r < t → r ≤ s := by
    refine (eventually_all_finite (hR.finite i t)).2 fun r _ ↦ ?_
    by_cases h : r < t
    · filter_upwards [Ioo_mem_nhdsLT h] with s hs _
      exact hs.1.le
    · exact Eventually.of_forall fun _ h' ↦ absurd h' h
  filter_upwards [h] with s hs r h₁ h₂
  exact hs r ⟨h₂.le, h₁⟩ h₂

theorem follows_course (hR : Sparse R) : Follows u x₀ R (course u x₀ R) where
  start i := by
    have h : {r : ℝ≥0 | r ≤ 0 ∧ R i r} = ∅ :=
      eq_empty_of_forall_notMem fun r hr ↦ absurd (hR.pos i r hr.2) (not_lt.2 hr.1)
    unfold course
    rw [h, after_empty]
  still i s t hst h := by
    have e : {r | r ≤ t ∧ R i r} = {r | r ≤ s ∧ R i r} := by
      ext r
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨not_lt.1 fun h₃ ↦ h r h₃ h₁ h₂, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁.trans hst, h₂⟩
    unfold course
    rw [e]
  ring i t h := by
    filter_upwards [hR.eventually_over (i - 1) t, hR.eventually_over i t,
      hR.eventually_over (i + 1) t, self_mem_nhdsWithin] with s h₁ h₂ h₃ hs
    have hs' : s < t := hs
    have key : ∀ j, (∀ r, R j r → r < t → r ≤ s) → before u x₀ R t j = course u x₀ R s j := by
      intro j hj
      have e : {r | r < t ∧ R j r} = {r | r ≤ s ∧ R j r} := by
        ext r
        exact ⟨fun h' ↦ ⟨hj r h'.2 h'.1, h'.2⟩, fun h' ↦ ⟨h'.1.trans_lt hs', h'.2⟩⟩
      exact (before_eq hR t j).trans (congrArg (fun S ↦ after u x₀ (before u x₀ R) S j) e)
    have last : IsGreatest {r | r ≤ t ∧ R i r} t := ⟨⟨le_rfl, h⟩, fun r hr ↦ hr.1⟩
    have e₁ : course u x₀ R t i = move u (before u x₀ R t) i := after_last last (hR.pos i t h)
    refine e₁.trans (move_congr fun j hj hj' ↦ key j ?_)
    rcases (by omega : j = i - 1 ∨ j = i ∨ j = i + 1) with e | e | e
    · rw [e]
      exact h₁
    · rw [e]
      exact h₂
    · rw [e]
      exact h₃

/-! ### There is only one path -/

section Unique

variable {x : ℝ≥0 → ℤ → V}

theorem Follows.eq_start (hx : Follows u x₀ R x) {i : ℤ} {t : ℝ≥0} (h : ∀ r, r ≤ t → ¬ R i r) :
    x t i = x₀ i :=
  (hx.still i 0 t (by simp) fun r _ hr ↦ h r hr).trans (hx.start i)

/-- If the values just before a ring are `y`, then the value after it is `move u y`. -/
theorem Follows.ring_eq (hR : Sparse R) (hx : Follows u x₀ R x) {i : ℤ} {r : ℝ≥0} (hr : R i r)
    {y : ℤ → V} (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → ∀ᶠ s in 𝓝[<] r, x s j = y j) :
    x r i = move u y i := by
  have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hR.pos i r hr⟩
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := ((hx.ring i r hr).and ((h (i - 1) le_rfl (by omega)).and
    ((h i (by omega) (by omega)).and (h (i + 1) (by omega) le_rfl)))).exists
  refine h₁.trans (move_congr fun j hj hj' ↦ ?_)
  rcases (by omega : j = i - 1 ∨ j = i ∨ j = i + 1) with e | e | e
  · rw [e]
    exact h₂
  · rw [e]
    exact h₃
  · rw [e]
    exact h₄

/-- Every path has the values of the recursion just before each time. -/
theorem Follows.eventually_eq (hR : Sparse R) (hx : Follows u x₀ R x) : ∀ q : ℝ≥0 × ℤ,
    0 < q.1 → ∀ᶠ s in 𝓝[<] q.1, x s q.2 = before u x₀ R q.1 q.2 := by
  intro q
  induction (wellFounded_earlier hR).apply q with | intro q _ ih =>
  obtain ⟨t, i⟩ := q
  intro _
  have goal : ∀ᶠ s in 𝓝[<] t, x s i = before u x₀ R t i := by
    rw [before_eq hR t i]
    rcases hR.empty_or_last (subset_of_lt (R := R) (i := i) (t := t)) with h | ⟨r, hr, h₀⟩
    · rw [h, after_empty]
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine hx.eq_start fun r hr hr' ↦ ?_
      have h₁ : r ∈ {r | r < t ∧ R i r} := ⟨lt_of_le_of_lt hr hs, hr'⟩
      rw [h] at h₁
      exact notMem_empty r h₁
    · have h₁ : x r i = move u (before u x₀ R r) i := hx.ring_eq hR hr.1.2 fun j hj hj' ↦
        ih (r, j) ⟨hr.1.1, hr.1.2, hj, hj'⟩ h₀
      rw [after_last hr h₀, ← h₁]
      filter_upwards [Ioo_mem_nhdsLT hr.1.1] with s hs
      exact hx.still i r s hs.1.le fun v hv hv' hv'' ↦
        absurd (hr.2 ⟨hv'.trans_lt hs.2, hv''⟩) (not_le.2 hv)
  exact goal

theorem Follows.eq_course (hR : Sparse R) (hx : Follows u x₀ R x) (t : ℝ≥0) (i : ℤ) :
    x t i = course u x₀ R t i := by
  unfold course
  rcases hR.empty_or_last (Subset.refl {r | r ≤ t ∧ R i r}) with h | ⟨r, hr, h₀⟩
  · rw [h, after_empty]
    refine hx.eq_start fun r hr hr' ↦ ?_
    have h₁ : r ∈ {r | r ≤ t ∧ R i r} := ⟨hr, hr'⟩
    rw [h] at h₁
    exact notMem_empty r h₁
  · have h₁ : x r i = move u (before u x₀ R r) i := hx.ring_eq hR hr.1.2 fun j _ _ ↦
      hx.eventually_eq hR (r, j) h₀
    rw [after_last hr h₀, ← h₁]
    exact hx.still i r t hr.1.1 fun v hv hv' hv'' ↦ absurd (hr.2 ⟨hv', hv''⟩) (not_le.2 hv)

end Unique

/-- **Sparse rings determine the path**, from every start. -/
theorem existsUnique_follows (u : ℤ → V → V → V → V) (x₀ : ℤ → V) (hR : Sparse R) :
    ∃! x, Follows u x₀ R x :=
  ⟨course u x₀ R, follows_course hR, fun _ hx ↦
    funext fun t ↦ funext fun i ↦ Follows.eq_course hR hx t i⟩

/-! ### Only some of the clocks -/

/-- Only the rings at the places in `Λ`. -/
def only (Λ : Set ℤ) (R : ℤ → ℝ≥0 → Prop) (i : ℤ) (r : ℝ≥0) : Prop :=
  i ∈ Λ ∧ R i r

theorem only_univ : only univ R = R :=
  funext fun i ↦ funext fun _ ↦ propext ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ i, h⟩⟩

theorem Sparse.only (hR : Sparse R) (Λ : Set ℤ) : Sparse (only Λ R) where
  pos i r h := hR.pos i r h.2
  finite i t := (hR.finite i t).subset fun _ hr ↦ ⟨hr.1, hr.2.2⟩
  left i t := by
    obtain ⟨a, ha, h⟩ := hR.left i t
    exact ⟨a, ha, fun r hr hr' ↦ h r hr hr'.2⟩
  right i t := by
    obtain ⟨b, hb, h⟩ := hR.right i t
    exact ⟨b, hb, fun r hr hr' ↦ h r hr hr'.2⟩

section Agree

variable {a b : ℤ} {T : ℝ≥0}

/-- If two families of rings agree between two silent places up to the time `T`, so do the values
just before each time up to `T`. -/
theorem before_congr (hR : Sparse R) (hR' : Sparse R') (ha : ∀ r, r ≤ T → ¬ R a r)
    (hb : ∀ r, r ≤ T → ¬ R b r)
    (h : ∀ j, a ≤ j → j ≤ b → ∀ r, r ≤ T → (R j r ↔ R' j r)) : ∀ q : ℝ≥0 × ℤ,
    q.1 ≤ T → a ≤ q.2 → q.2 ≤ b → before u x₀ R q.1 q.2 = before u x₀ R' q.1 q.2 := by
  intro q
  induction (wellFounded_earlier hR).apply q with | intro q _ ih =>
  obtain ⟨t, i⟩ := q
  intro ht hi hi'
  have ht' : t ≤ T := ht
  have ha' : a ≤ i := hi
  have hb' : i ≤ b := hi'
  have e : {r | r < t ∧ R' i r} = {r | r < t ∧ R i r} := by
    ext r
    exact ⟨fun h' ↦ ⟨h'.1, (h i ha' hb' r (h'.1.le.trans ht')).2 h'.2⟩,
      fun h' ↦ ⟨h'.1, (h i ha' hb' r (h'.1.le.trans ht')).1 h'.2⟩⟩
  have goal : before u x₀ R t i = before u x₀ R' t i := by
    rw [before_eq hR t i, before_eq hR' t i, e]
    refine after_congr ((hR.empty_or_last subset_of_lt).imp_right ?_)
    rintro ⟨r, hr⟩
    have hrt : r < t := hr.1.1.1
    have hri : R i r := hr.1.1.2
    have hrT : r ≤ T := hrt.le.trans ht'
    have hia : i ≠ a := fun e' ↦ ha r hrT (e' ▸ hri)
    have hib : i ≠ b := fun e' ↦ hb r hrT (e' ▸ hri)
    exact ⟨r, hr, fun j hj hj' ↦ ih (r, j) ⟨hrt, hri, hj, hj'⟩ hrT
      (show a ≤ j by omega) (show j ≤ b by omega)⟩
  exact goal

/-- **Between two silent places only the rings between them count.** -/
theorem course_congr (hR : Sparse R) (hR' : Sparse R') (ha : ∀ r, r ≤ T → ¬ R a r)
    (hb : ∀ r, r ≤ T → ¬ R b r)
    (h : ∀ j, a ≤ j → j ≤ b → ∀ r, r ≤ T → (R j r ↔ R' j r)) {t : ℝ≥0} (ht : t ≤ T) {i : ℤ}
    (hi : a ≤ i) (hi' : i ≤ b) : course u x₀ R t i = course u x₀ R' t i := by
  have e : {r | r ≤ t ∧ R' i r} = {r | r ≤ t ∧ R i r} := by
    ext r
    exact ⟨fun h' ↦ ⟨h'.1, (h i hi hi' r (h'.1.trans ht)).2 h'.2⟩,
      fun h' ↦ ⟨h'.1, (h i hi hi' r (h'.1.trans ht)).1 h'.2⟩⟩
  unfold course
  rw [e]
  refine after_congr ((hR.empty_or_last Subset.rfl).imp_right ?_)
  rintro ⟨r, hr⟩
  have hrt : r ≤ t := hr.1.1.1
  have hri : R i r := hr.1.1.2
  have hrT : r ≤ T := hrt.trans ht
  have hia : i ≠ a := fun e' ↦ ha r hrT (e' ▸ hri)
  have hib : i ≠ b := fun e' ↦ hb r hrT (e' ▸ hri)
  exact ⟨r, hr, fun j hj hj' ↦ before_congr hR hR' ha hb h (r, j) hrT
    (show a ≤ j by omega) (show j ≤ b by omega)⟩

end Agree

/-- **The rings in a large box give the value of all rings.** -/
theorem eventually_course_only (hR : Sparse R) (t : ℝ≥0) (i : ℤ) :
    ∀ᶠ n : ℕ in atTop, course u x₀ (only (Icc (-(n : ℤ)) n) R) t i = course u x₀ R t i := by
  obtain ⟨a, ha, ha'⟩ := hR.left i t
  obtain ⟨b, hb, hb'⟩ := hR.right i t
  refine eventually_atTop.2 ⟨a.natAbs + b.natAbs, fun n hn ↦ ?_⟩
  refine (course_congr hR (hR.only _) ha' hb' (fun j hj hj' r _ ↦ ?_) le_rfl ha hb).symm
  have h₁ : -(n : ℤ) ≤ j := by omega
  have h₂ : j ≤ (n : ℤ) := by omega
  exact ⟨fun h ↦ ⟨⟨h₁, h₂⟩, h⟩, fun h ↦ h.2⟩

/-! ### At most one step for each ring -/

/-- If a ring raises a natural number by at most one, then the value is at most the start plus the
number of rings. -/
theorem Follows.le_ncard {u : ℤ → ℕ → ℕ → ℕ → ℕ} {x₀ : ℤ → ℕ} (hu : ∀ i a b c, u i a b c ≤ b + 1)
    (hR : Sparse R) {x : ℝ≥0 → ℤ → ℕ} (hx : Follows u x₀ R x) (t : ℝ≥0) (i : ℤ) :
    x t i ≤ x₀ i + {r | r ≤ t ∧ R i r}.ncard := by
  have key : ∀ n : ℕ, ∀ t, {r | r ≤ t ∧ R i r}.ncard = n → x t i ≤ x₀ i + n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t hn
      rcases hR.empty_or_last (Subset.refl {r | r ≤ t ∧ R i r}) with h | ⟨r, hr, h₀⟩
      · have h₁ : x t i = x₀ i := hx.eq_start fun r hr hr' ↦ by
          have h₂ : r ∈ {r | r ≤ t ∧ R i r} := ⟨hr, hr'⟩
          rw [h] at h₂
          exact notMem_empty r h₂
        omega
      · have hrt : r ≤ t := hr.1.1
        have h₁ : x t i = x r i := hx.still i r t hrt fun v hv hv' hv'' ↦
          absurd (hr.2 ⟨hv', hv''⟩) (not_le.2 hv)
        have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h₀⟩
        have hlt : ∀ᶠ s in 𝓝[<] r, s < r := self_mem_nhdsWithin
        obtain ⟨s, h₂, hs'⟩ := ((hx.ring i r hr.1.2).and hlt).exists
        have h₃ : x r i ≤ x s i + 1 := h₂.trans_le (hu _ _ _ _)
        have hsub : {v | v ≤ s ∧ R i v} ⊆ {v | v ≤ t ∧ R i v} := fun v hv ↦
          ⟨hv.1.trans (hs'.le.trans hrt), hv.2⟩
        have h₄ : {v | v ≤ s ∧ R i v}.ncard < {v | v ≤ t ∧ R i v}.ncard :=
          ncard_lt_ncard ((ssubset_iff_of_subset hsub).2
            ⟨r, hr.1, fun h' ↦ absurd h'.1 (not_le.2 hs')⟩) (hR.finite i t)
        have h₅ := ih _ (h₄.trans_eq hn) s rfl
        omega
  exact key _ t rfl

end FiniteRangeExclusion.Growth.Neighbours
