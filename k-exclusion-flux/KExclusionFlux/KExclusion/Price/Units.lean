/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Line.Record
public import KExclusionFlux.KExclusion.Price.Regions
public import KExclusionFlux.KExclusion.Price.Rule
public import KExclusionFlux.KExclusion.Statement
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Least prices, ring by ring

Let the clocks at the finitely many places in `s` be heard, and let every place `x` have a price
`A x` at the time zero.  There are two ways to find the least price of a way that is at `z` at the
time `n`:

* `cost` takes the least price of all ways that cut each unit of time into equal parts;
* the rule `pay` changes the prices at each ring, in the order of time (`state`).

They agree if no two clocks ring at once (`ofReal_state`).  For a single unit of time this holds for
two reasons.  In any part of the unit the price at a place grows at most by the number of rings at
this place (`state_le`), so no way is cheaper than `state`.  And if the parts are so short that at
most one clock rings in each, then the price after a part is exactly a price before it, plus the
rings and the steps of a way (`exists_le_state`).
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Before IsLast IsRecord Reading Rung Simple before_false before_true none_or_last
  note_mem ring_induction)

variable {a b : ℝ} {A : ℤ → ℝ}

/-! ### Fair prices and steps -/

theorem toll_right (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℤ) : toll a b (z - 1) z = a := by
  have h1 : (z : ℝ) - ((z - 1 : ℤ) : ℝ) = 1 := by
    rw [Int.cast_sub, Int.cast_one]
    ring
  have h2 : ((z - 1 : ℤ) : ℝ) - (z : ℝ) = -1 := by
    rw [Int.cast_sub, Int.cast_one]
    ring
  unfold toll
  rw [h1, h2]
  exact (max_eq_left (by linarith)).trans (mul_one a)

theorem toll_left (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℤ) : toll a b (z + 1) z = b := by
  have h1 : (z : ℝ) - ((z + 1 : ℤ) : ℝ) = -1 := by
    rw [Int.cast_add, Int.cast_one]
    ring
  have h2 : ((z + 1 : ℤ) : ℝ) - (z : ℝ) = 1 := by
    rw [Int.cast_add, Int.cast_one]
    ring
  unfold toll
  rw [h1, h2]
  exact (max_eq_right (by linarith)).trans (mul_one b)

/-- Fair prices differ at most by the price of the steps. -/
theorem fair_le_toll (hA : Fair a b A) (y z : ℤ) : A z ≤ A y + toll a b y z := by
  rcases le_total y z with h | h
  · have h1 : a * ((z : ℝ) - y) ≤ toll a b y z := le_max_left _ _
    linarith [hA.le_right h]
  · have h1 : b * ((y : ℝ) - z) ≤ toll a b y z := le_max_right _ _
    linarith [hA.le_left h]

/-- The prices of the steps from `x` are fair. -/
theorem fair_toll (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℤ) : Fair a b (toll a b x) := by
  constructor
  · intro z
    have h1 := toll_triangle a b x (z - 1) z
    rwa [toll_right ha hb] at h1
  · intro z
    have h1 := toll_triangle a b x (z + 1) z
    rwa [toll_left ha hb] at h1

/-! ### Chains of prices -/

/-- If prices grow at most by `c j` in the part `j`, then a way pays at least the difference. -/
theorem le_along {S c : ℕ → ℤ → ℝ} (hS : ∀ j, Fair a b (S j)) (k : ℕ) :
    ∀ p : Fin (k + 1) → ℤ, (∀ j ≤ k, ∀ z, S (j + 1) z ≤ S j z + c j z) →
      S (k + 1) (p (Fin.last k)) ≤ S 0 (p 0) + ∑ j : Fin (k + 1), c j (p j) +
        ∑ j : Fin k, toll a b (p j.castSucc) (p j.succ) := by
  induction k with
  | zero =>
    intro p h
    have h1 := h 0 le_rfl (p 0)
    have h2 : ∑ j : Fin (0 + 1), c j (p j) = c 0 (p 0) := by
      have e : ∑ j : Fin (0 + 1), c j (p j) =
          ∑ j : Fin 0, c j.castSucc (p j.castSucc) + c 0 (p 0) :=
        Fin.sum_univ_castSucc fun j : Fin (0 + 1) ↦ c j (p j)
      rw [e, Fin.sum_univ_zero, zero_add]
    have h3 : ∑ j : Fin 0, toll a b (p j.castSucc) (p j.succ) = 0 := Fin.sum_univ_zero _
    have h4 : S (0 + 1) (p (Fin.last 0)) = S (0 + 1) (p 0) := rfl
    rw [h2, h3, h4, add_zero]
    exact h1
  | succ k ih =>
    intro p h
    have h1 : S (k + 1) (p (Fin.last k).castSucc) ≤ S 0 (p 0) +
        ∑ j : Fin (k + 1), c j (p j.castSucc) +
          ∑ j : Fin k, toll a b (p j.castSucc.castSucc) (p j.succ.castSucc) :=
      ih (fun j ↦ p j.castSucc) fun j hj ↦ h j (Nat.le_succ_of_le hj)
    have h2 := h (k + 1) le_rfl (p (Fin.last (k + 1)))
    have h3 := fair_le_toll (hS (k + 1)) (p (Fin.last k).castSucc) (p (Fin.last (k + 1)))
    have h4 : ∑ j : Fin (k + 1 + 1), c j (p j) =
        ∑ j : Fin (k + 1), c j (p j.castSucc) + c (k + 1) (p (Fin.last (k + 1))) :=
      Fin.sum_univ_castSucc fun j : Fin (k + 1 + 1) ↦ c j (p j)
    have h5 : ∑ j : Fin (k + 1), toll a b (p j.castSucc) (p j.succ) =
        ∑ j : Fin k, toll a b (p j.castSucc.castSucc) (p j.succ.castSucc) +
          toll a b (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) :=
      Fin.sum_univ_castSucc fun j : Fin (k + 1) ↦ toll a b (p j.castSucc) (p j.succ)
    rw [h4, h5]
    linarith

/-- If each price comes from a price before the part `j`, then a way pays only the difference. -/
theorem exists_along {S c : ℕ → ℤ → ℝ} (k : ℕ) :
    (∀ j ≤ k, ∀ z, ∃ y, S j y + c j y + toll a b y z ≤ S (j + 1) z) →
      ∀ z, ∃ p : Fin (k + 1) → ℤ, S 0 (p 0) + ∑ j : Fin (k + 1), c j (p j) +
        ∑ j : Fin k, toll a b (p j.castSucc) (p j.succ) + toll a b (p (Fin.last k)) z ≤
          S (k + 1) z := by
  induction k with
  | zero =>
    intro h z
    obtain ⟨y, hy⟩ := h 0 le_rfl z
    refine ⟨fun _ ↦ y, ?_⟩
    change S 0 y + ∑ j : Fin (0 + 1), c j y + ∑ _j : Fin 0, toll a b y y + toll a b y z ≤
      S (0 + 1) z
    have h2 : ∑ j : Fin (0 + 1), c j y = c 0 y := by
      have e : ∑ j : Fin (0 + 1), c j y = ∑ j : Fin 0, c j.castSucc y + c 0 y :=
        Fin.sum_univ_castSucc fun j : Fin (0 + 1) ↦ c j y
      rw [e, Fin.sum_univ_zero, zero_add]
    have h3 : ∑ _j : Fin 0, toll a b y y = 0 := Fin.sum_univ_zero _
    rw [h2, h3, add_zero]
    exact hy
  | succ k ih =>
    intro h z
    obtain ⟨y, hy⟩ := h (k + 1) le_rfl z
    obtain ⟨p, hp⟩ := ih (fun j hj ↦ h j (Nat.le_succ_of_le hj)) y
    obtain ⟨q, hq, hq'⟩ : ∃ q : Fin (k + 1 + 1) → ℤ, (∀ j : Fin (k + 1), q j.castSucc = p j) ∧
        q (Fin.last (k + 1)) = y :=
      ⟨fun j ↦ if h : (j : ℕ) < k + 1 then p ⟨j, h⟩ else y, fun j ↦ dif_pos j.2,
        dif_neg (lt_irrefl _)⟩
    refine ⟨q, ?_⟩
    have h4 : ∑ j : Fin (k + 1 + 1), c j (q j) = ∑ j : Fin (k + 1), c j (p j) + c (k + 1) y := by
      have e := Fin.sum_univ_castSucc fun j : Fin (k + 1 + 1) ↦ c j (q j)
      simp only [hq, hq'] at e
      exact e
    have h5 : ∑ j : Fin (k + 1), toll a b (q j.castSucc) (q j.succ) =
        ∑ j : Fin k, toll a b (p j.castSucc) (p j.succ) + toll a b (p (Fin.last k)) y := by
      have e : ∑ j : Fin (k + 1), toll a b (q j.castSucc) (q j.succ) =
          ∑ j : Fin k, toll a b (q j.castSucc.castSucc) (q j.succ.castSucc) +
            toll a b (q (Fin.last k).castSucc) (q (Fin.last (k + 1))) :=
        Fin.sum_univ_castSucc fun j : Fin (k + 1) ↦ toll a b (q j.castSucc) (q j.succ)
      rw [e, hq', hq]
      exact congrArg (· + toll a b (p (Fin.last k)) y)
        (Finset.sum_congr rfl fun j _ ↦ by rw [hq, hq])
    have h6 : q 0 = p 0 := hq 0
    rw [h4, h5, h6, hq']
    linarith

/-! ### Counting rings -/

open Classical in
/-- How many times a clock rings after the time `t` and before the moment `c`. -/
noncomputable def past (r : Reading) (t : ℝ) (c : ℝ × Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin r.1 ↦ t < r.2 j ∧ Before c (r.2 j)).card

open Classical in
theorem past_true (r : Reading) (t t' : ℝ) : past r t (t', true) = rings r t t' :=
  congrArg Finset.card (Finset.filter_congr fun _ _ ↦ and_congr Iff.rfl before_true)

open Classical in
theorem past_le_past (r : Reading) (t : ℝ) {c c' : ℝ × Bool} (h : ∀ w, Before c w → Before c' w) :
    past r t c ≤ past r t c' := by
  unfold past
  refine Finset.card_le_card fun j hj ↦ ?_
  have h1 := Finset.mem_filter.1 hj
  exact Finset.mem_filter.2 ⟨h1.1, h1.2.1, h _ h1.2.2⟩

open Classical in
theorem past_succ_le (r : Reading) {t : ℝ} {c : ℝ × Bool} (j : Fin r.1) (ht : t < r.2 j)
    (hc : Before c (r.2 j)) : past r t (r.2 j, false) + 1 ≤ past r t c := by
  unfold past
  refine Nat.succ_le_of_lt (Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset fun i hi ↦ ?_).2 ⟨j, ?_, fun h2 ↦ ?_⟩))
  · have h2 := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨h2.1, h2.2.1, hc.trans h2.2.2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ j, ht, hc⟩
  · exact lt_irrefl _ (before_false.1 (Finset.mem_filter.1 h2).2.2)

/-- The same readings, with the times counted from the beginning of each unit. -/
def blocks (ω : Clocks) : Blocks :=
  fun e ↦ ⟨(ω e).1, fun j ↦ (ω e).2 j - (e.2 : ℝ)⟩

theorem rings_blocks (ω : Clocks) (z : ℤ) (m : ℕ) (u v : ℝ) :
    rings (blocks ω (z, m)) u v = rings (ω (z, m)) (m + u) (m + v) := by
  have each : ∀ j : Fin (ω (z, m)).1,
      (u < (ω (z, m)).2 j - (m : ℝ) ∧ (ω (z, m)).2 j - (m : ℝ) ≤ v) ↔
        ((m : ℝ) + u < (ω (z, m)).2 j ∧ (ω (z, m)).2 j ≤ (m : ℝ) + v) :=
    fun _ ↦ and_congr lt_sub_iff_add_lt' sub_le_iff_le_add'
  have key : (Finset.univ.filter fun j : Fin (ω (z, m)).1 ↦
        u < (ω (z, m)).2 j - (m : ℝ) ∧ (ω (z, m)).2 j - (m : ℝ) ≤ v) =
      Finset.univ.filter fun j : Fin (ω (z, m)).1 ↦
        (m : ℝ) + u < (ω (z, m)).2 j ∧ (ω (z, m)).2 j ≤ (m : ℝ) + v :=
    Finset.filter_congr fun j _ ↦ each j
  have h := congrArg Finset.card key
  first
  | exact h
  | trace "rings_blocks: second way"
    unfold rings
    refine Finset.card_bij (fun j _ ↦ j) (fun j hj ↦ ?_) (fun _ _ _ _ e ↦ e) fun j hj ↦ ⟨j, ?_, rfl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (each j).1 (Finset.mem_filter.1 hj).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (each j).2 (Finset.mem_filter.1 hj).2⟩

/-- All clocks at the places in `s`. -/
def columns (s : Finset ℤ) : Set (ℤ × ℕ) :=
  {e | e.1 ∈ s}

/-! ### The prices after some rings -/

variable {s : Finset ℤ} {N : ℕ} {L : ℝ × Bool → Clocks → List s} {ω : Clocks}

/-- The prices at the moment `c`, if `L` is the list of the rings. -/
noncomputable def state (a b : ℝ) (A : ℤ → ℝ) (L : ℝ × Bool → Clocks → List s) (ω : Clocks)
    (c : ℝ × Bool) : ℤ → ℝ :=
  (prices a b s).run A (L c ω)

/-- `L` lists the rings, no two clocks ring at once, and each clock rings in its unit of time. -/
structure Recorded (N : ℕ) (L : ℝ × Bool → Clocks → List s) (ω : Clocks) : Prop where
  record : IsRecord s N L
  simple : Simple ω
  unit : ∀ (e : ℤ × ℕ) (i : Fin (ω e).1), (ω e).2 i ∈ Set.Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ)

theorem run_of_notMem (a b : ℝ) {z : ℤ} (hz : z ∉ s) (l : List s) :
    ∀ A : ℤ → ℝ, (prices a b s).run A l z = A z := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih =>
    intro A
    have h1 : z ≠ (i : ℤ) := fun h ↦ hz (by rw [h]; exact i.2)
    exact (ih (pay a b i A)).trans (pay_of_ne a b h1 A)

theorem fair_state (hA : Fair a b A) (L : ℝ × Bool → Clocks → List s) (ω : Clocks)
    (c : ℝ × Bool) : Fair a b (state a b A L ω c) :=
  hA.run (L c ω)

theorem state_nonneg (hA : Fair a b A) (hA0 : ∀ z, 0 ≤ A z) (L : ℝ × Bool → Clocks → List s)
    (ω : Clocks) (c : ℝ × Bool) (z : ℤ) : 0 ≤ state a b A L ω c z :=
  (hA0 z).trans (hA.le_run (L c ω) z)

/-- The prices are the same at two moments with the same rings before them. -/
theorem state_congr (h : Recorded N L ω) {c c' : ℝ × Bool}
    (hc : ∀ e ∈ s ×ˢ Finset.range N, ∀ v, Rung ω e v → (Before c v ↔ Before c' v)) :
    state a b A L ω c = state a b A L ω c' := by
  have h0 : L c ω = L c' ω := by
    rcases none_or_last (s ×ˢ Finset.range N) c ω with h1 | ⟨e, v, h1⟩
    · have h2 := h.record.none c' ω h.simple fun e he v hv hb ↦
        h1 e he v hv ((hc e he v hv).2 hb)
      exact (h.record.none c ω h.simple h1).trans h2.symm
    · have h2 : IsLast (s ×ˢ Finset.range N) c' ω e v :=
        ⟨h1.mem, h1.rung, (hc e h1.mem v h1.rung).1 h1.before, fun e' he' w hw hb ↦
          h1.le e' he' w hw ((hc e' he' w hw).2 hb)⟩
      exact (h.record.last c ω h.simple e v h1).trans (h.record.last c' ω h.simple e v h2).symm
  unfold state
  rw [h0]

/-- The last ring changes the prices by the rule `pay`. -/
theorem state_last (h : Recorded N L ω) {c : ℝ × Bool} {e : ℤ × ℕ} {w : ℝ}
    (h1 : IsLast (s ×ˢ Finset.range N) c ω e w) :
    state a b A L ω c = pay a b e.1 (state a b A L ω (w, false)) := by
  have he : e.1 ∈ s := (Finset.mem_product.1 h1.mem).1
  have h2 : L c ω = L (w, false) ω ++ [⟨e.1, he⟩] :=
    (h.record.last c ω h.simple e w h1).trans (note_mem ⟨e.1, he⟩ _)
  unfold state
  rw [h2]
  exact (prices a b s).run_concat A _ _

theorem unit_eq {k m : ℕ} {w : ℝ} (h1 : (k : ℝ) < w) (h2 : w ≤ ((k + 1 : ℕ) : ℝ)) (h3 : (m : ℝ) < w)
    (h4 : w ≤ ((m + 1 : ℕ) : ℝ)) : k = m := by
  have h5 : k < m + 1 := Nat.cast_lt.1 (h1.trans_le h4)
  have h6 : m < k + 1 := Nat.cast_lt.1 (h3.trans_le h2)
  omega

/-- **In a part of a unit of time a price grows at most by the number of rings.** -/
theorem state_le (h : Recorded N L ω) {m : ℕ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (z : ℤ) : state a b A L ω ((m : ℝ) + v, true) z ≤ state a b A L ω ((m : ℝ) + u, true) z +
      (rings (hush (columns s) (blocks ω) (z, m)) u v : ℝ) := by
  by_cases hz : z ∈ s
  swap
  · have h1 : state a b A L ω ((m : ℝ) + v, true) z = A z := run_of_notMem a b hz _ A
    have h2 : state a b A L ω ((m : ℝ) + u, true) z = A z := run_of_notMem a b hz _ A
    rw [h1, h2]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have key : ∀ c : ℝ × Bool, (∀ w, w ≤ (m : ℝ) + u → Before c w) → c.1 ≤ (m : ℝ) + v →
      state a b A L ω c z ≤ state a b A L ω ((m : ℝ) + u, true) z +
        (past (ω (z, m)) ((m : ℝ) + u) c : ℝ) := by
    intro c
    refine ring_induction (s ×ˢ Finset.range N) ω (motive := fun c ↦
      (∀ w, w ≤ (m : ℝ) + u → Before c w) → c.1 ≤ (m : ℝ) + v →
        state a b A L ω c z ≤ state a b A L ω ((m : ℝ) + u, true) z +
          (past (ω (z, m)) ((m : ℝ) + u) c : ℝ)) (fun c ih hc hcv ↦ ?_) c
    have h0 : (0 : ℝ) ≤ (past (ω (z, m)) ((m : ℝ) + u) c : ℝ) := Nat.cast_nonneg _
    rcases none_or_last (s ×ˢ Finset.range N) c ω with h1 | ⟨e, w, h1⟩
    · have h2 : state a b A L ω c = state a b A L ω ((m : ℝ) + u, true) :=
        state_congr h fun e he w hw ↦ ⟨fun hb ↦ (h1 e he w hw hb).elim, fun hb ↦
          hc w (before_true.1 hb)⟩
      linarith [congrFun h2 z]
    · rcases le_or_gt w ((m : ℝ) + u) with hw | hw
      · have h2 : state a b A L ω c = state a b A L ω ((m : ℝ) + u, true) :=
          state_congr h fun e' he' w' hw' ↦
            ⟨fun hb ↦ before_true.2 ((h1.le e' he' w' hw' hb).trans hw), fun hb ↦
              hc w' (before_true.1 hb)⟩
        linarith [congrFun h2 z]
      · have h2 : state a b A L ω c = pay a b e.1 (state a b A L ω (w, false)) := state_last h h1
        have h3 : state a b A L ω (w, false) z ≤ state a b A L ω ((m : ℝ) + u, true) z +
            (past (ω (z, m)) ((m : ℝ) + u) (w, false) : ℝ) :=
          ih e h1.mem w h1.rung h1.before (fun w' hw' ↦ before_false.2 (hw'.trans_lt hw))
            (h1.before.le.trans hcv)
        rw [h2]
        by_cases hze : z = e.1
        · obtain ⟨j, hj⟩ := h1.rung
          have h4 : e = (z, m) := by
            have h5 := h.unit e j
            rw [hj] at h5
            have h6 : (m : ℝ) < w := by linarith
            have h7 : w ≤ ((m + 1 : ℕ) : ℝ) := by
              rw [Nat.cast_add, Nat.cast_one]
              linarith [h1.before.le]
            exact Prod.ext hze.symm (unit_eq h5.1 h5.2 h6 h7)
          subst h4
          subst hj
          have h5 := past_succ_le (ω (z, m)) j hw h1.before
          have h6 : (past (ω (z, m)) ((m : ℝ) + u) ((ω (z, m)).2 j, false) : ℝ) + 1 ≤
              (past (ω (z, m)) ((m : ℝ) + u) c : ℝ) := by exact_mod_cast h5
          have h7 := pay_le_wait a b z (state a b A L ω ((ω (z, m)).2 j, false)) z
          exact h7.trans (by linarith)
        · rw [pay_of_ne a b hze]
          have h4 := past_le_past (ω (z, m)) ((m : ℝ) + u) (c := (w, false)) (c' := c)
            fun w' hw' ↦ h1.before.trans hw'
          have h5 : (past (ω (z, m)) ((m : ℝ) + u) (w, false) : ℝ) ≤
              (past (ω (z, m)) ((m : ℝ) + u) c : ℝ) := by exact_mod_cast h4
          linarith
  have h1 := key ((m : ℝ) + v, true) (fun w hw ↦ before_true.2 (by linarith)) le_rfl
  have hz' : (z, m) ∈ columns s := hz
  rw [past_true, ← rings_blocks ω z m u v, ← hush_of_mem hz' (blocks ω)] at h1
  exact h1

/-- A place without a ring pays nothing for rings. -/
theorem rings_hush_eq_zero {p : ℤ} {m : ℕ} {u v : ℝ}
    (hp : p ∈ s → ∀ w, Rung ω (p, m) w → (m : ℝ) + u < w → ¬ w ≤ (m : ℝ) + v) :
    (rings (hush (columns s) (blocks ω) (p, m)) u v : ℝ) = 0 := by
  have h1 : rings (hush (columns s) (blocks ω) (p, m)) u v = 0 := by
    by_cases hs : p ∈ s
    · have hs' : (p, m) ∈ columns s := hs
      rw [hush_of_mem hs', rings_blocks]
      unfold rings
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ hj ↦
        hp hs _ ⟨j, rfl⟩ hj.1 hj.2)
    · have hs' : (p, m) ∉ columns s := hs
      rw [hush_of_notMem hs']
      unfold rings
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ _ ↦ Fin.elim0 j)
  rw [h1, Nat.cast_zero]

/-- **If at most one clock rings in a part of a unit of time, then each price after this part comes
from a price before it.** -/
theorem exists_le_state (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Recorded N L ω) {m : ℕ} (hm : m < N)
    {u v : ℝ} (huv : u ≤ v)
    (hone : ∀ e ∈ s ×ˢ Finset.range N, ∀ w, Rung ω e w → (m : ℝ) + u < w → w ≤ (m : ℝ) + v →
      ∀ e' ∈ s ×ˢ Finset.range N, ∀ w', Rung ω e' w' → (m : ℝ) + u < w' → w' ≤ (m : ℝ) + v →
        w = w') (z : ℤ) :
    ∃ y, state a b A L ω ((m : ℝ) + u, true) y +
      (rings (hush (columns s) (blocks ω) (y, m)) u v : ℝ) + toll a b y z ≤
        state a b A L ω ((m : ℝ) + v, true) z := by
  have hmem : ∀ p ∈ s, (p, m) ∈ s ×ˢ Finset.range N := fun p hp ↦
    Finset.mem_product.2 ⟨hp, Finset.mem_range.2 hm⟩
  have h0 := toll_self a b z
  rcases none_or_last (s ×ˢ Finset.range N) ((m : ℝ) + v, true) ω with h1 | ⟨e, w, h1⟩
  · have h2 : state a b A L ω ((m : ℝ) + v, true) = state a b A L ω ((m : ℝ) + u, true) :=
      state_congr h fun e he w hw ↦ ⟨fun hb' ↦ (h1 e he w hw hb').elim, fun hb' ↦
        before_true.2 (by linarith [before_true.1 hb'])⟩
    have h3 : (rings (hush (columns s) (blocks ω) (z, m)) u v : ℝ) = 0 :=
      rings_hush_eq_zero fun hz w hw _ hb' ↦ h1 (z, m) (hmem z hz) w hw (before_true.2 hb')
    exact ⟨z, by linarith [congrFun h2 z]⟩
  · rcases le_or_gt w ((m : ℝ) + u) with hw | hw
    · have h2 : state a b A L ω ((m : ℝ) + v, true) = state a b A L ω ((m : ℝ) + u, true) :=
        state_congr h fun e' he' w' hw' ↦
          ⟨fun hb' ↦ before_true.2 ((h1.le e' he' w' hw' hb').trans hw), fun hb' ↦
            before_true.2 (by linarith [before_true.1 hb'])⟩
      have h3 : (rings (hush (columns s) (blocks ω) (z, m)) u v : ℝ) = 0 :=
        rings_hush_eq_zero fun hz w' hw' h4 hb' ↦ absurd
          ((h1.le (z, m) (hmem z hz) w' hw' (before_true.2 hb')).trans hw) (not_le.2 h4)
      exact ⟨z, by linarith [congrFun h2 z]⟩
    · have hwv : w ≤ (m : ℝ) + v := before_true.1 h1.before
      have h2 : state a b A L ω (w, false) = state a b A L ω ((m : ℝ) + u, true) := by
        refine state_congr h fun e' he' w' hw' ↦ ⟨fun hb' ↦ before_true.2 ?_, fun hb' ↦
          before_false.2 ((before_true.1 hb').trans_lt hw)⟩
        have h3 : w' < w := before_false.1 hb'
        by_contra h4
        exact h3.ne (hone e' he' w' hw' (not_le.1 h4) (h3.le.trans hwv) e h1.mem w h1.rung hw hwv)
      have h3 : state a b A L ω ((m : ℝ) + v, true) =
          pay a b e.1 (state a b A L ω ((m : ℝ) + u, true)) := by
        rw [state_last h h1, h2]
      have h4 : ∀ p, p ≠ e.1 → (rings (hush (columns s) (blocks ω) (p, m)) u v : ℝ) = 0 := by
        intro p hp
        refine rings_hush_eq_zero fun hs w' hw' h5 h6 ↦ hp ?_
        have h7 := hone (p, m) (hmem p hs) w' hw' h5 h6 e h1.mem w h1.rung hw hwv
        rw [h7] at hw'
        exact congrArg Prod.fst (h.simple.one (p, m) e w hw' h1.rung)
      rw [h3]
      by_cases hz : z = e.1
      · have hs : e.1 ∈ s := (Finset.mem_product.1 h1.mem).1
        rw [hz, pay_same]
        rcases paid_cases a b e.1 (state a b A L ω ((m : ℝ) + u, true)) with h5 | h5 | h5
        · have hs' : (e.1, m) ∈ columns s := hs
          have h6 : rings (hush (columns s) (blocks ω) (e.1, m)) u v ≤ 1 := by
            rw [hush_of_mem hs', rings_blocks]
            unfold rings
            refine Finset.card_le_one.2 fun i hi j hj ↦ h.simple.inj (e.1, m) ?_
            have hi' := (Finset.mem_filter.1 hi).2
            have hj' := (Finset.mem_filter.1 hj).2
            exact hone _ (hmem _ hs) _ ⟨i, rfl⟩ hi'.1 hi'.2 _ (hmem _ hs) _ ⟨j, rfl⟩ hj'.1 hj'.2
          have h7 : (rings (hush (columns s) (blocks ω) (e.1, m)) u v : ℝ) ≤ 1 :=
            Nat.cast_le_one.2 h6
          exact ⟨e.1, by linarith [toll_self a b e.1]⟩
        · exact ⟨e.1 - 1, by linarith [toll_right ha hb e.1, h4 (e.1 - 1) (by omega)]⟩
        · exact ⟨e.1 + 1, by linarith [toll_left ha hb e.1, h4 (e.1 + 1) (by omega)]⟩
      · rw [pay_of_ne a b hz]
        exact ⟨z, by linarith [h4 z hz]⟩

/-! ### One unit of time -/

/-- Some equal parts of the units of time are so short that no two rings are in the same part. -/
theorem exists_parts (Λ : Finset (ℤ × ℕ)) (ω : Clocks) : ∃ k : ℕ, ∀ e ∈ Λ, ∀ w, Rung ω e w →
    ∀ e' ∈ Λ, ∀ w', Rung ω e' w' → |w - w'| < 1 / ((k : ℝ) + 1) → w = w' := by
  obtain ⟨V, hV⟩ : ∃ V : Set ℝ, V = ⋃ e ∈ (Λ : Set (ℤ × ℕ)), Set.range (ω e).2 := ⟨_, rfl⟩
  have h1 : V.Finite := by
    rw [hV]
    exact Λ.finite_toSet.biUnion fun e _ ↦ Set.finite_range (ω e).2
  have h2 : ∀ᶠ k : ℕ in atTop, ∀ q ∈ V ×ˢ V, |q.1 - q.2| < 1 / ((k : ℝ) + 1) → q.1 = q.2 := by
    refine (h1.prod h1).eventually_all.2 fun q _ ↦ ?_
    rcases eq_or_ne q.1 q.2 with h3 | h3
    · exact Eventually.of_forall fun _ _ ↦ h3
    · have h4 : 0 < |q.1 - q.2| := abs_pos.2 (sub_ne_zero.2 h3)
      have h5 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact (h5.eventually_lt_const h4).mono fun _ h6 h7 ↦ absurd h7 (not_lt.2 h6.le)
  obtain ⟨k, hk⟩ := h2.exists
  have h3 : ∀ e ∈ Λ, ∀ w, Rung ω e w → w ∈ V := by
    intro e he w hw
    rw [hV]
    exact Set.mem_iUnion₂.2 ⟨e, Finset.mem_coe.2 he, hw⟩
  exact ⟨k, fun e he w hw e' he' w' hw' ↦ hk (w, w') ⟨h3 e he w hw, h3 e' he' w' hw'⟩⟩

theorem part_bounds {j k : ℕ} (hj : j ≤ k) : (0 : ℝ) ≤ (j : ℝ) / ((k : ℝ) + 1) ∧
    (j : ℝ) / ((k : ℝ) + 1) ≤ ((j : ℝ) + 1) / ((k : ℝ) + 1) ∧
      ((j : ℝ) + 1) / ((k : ℝ) + 1) ≤ 1 := by
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := Nat.cast_add_one_pos k
  have h2 : (j : ℝ) ≤ k := Nat.cast_le.2 hj
  refine ⟨div_nonneg (Nat.cast_nonneg j) h1.le, ?_, (div_le_one h1).2 (by linarith)⟩
  exact div_le_div_of_nonneg_right (by linarith) h1.le

theorem wayPrice_mk (a b : ℝ) (r : ℤ → Reading) (x y : ℤ) (k : ℕ) (p : Fin (k + 1) → ℤ) :
    wayPrice a b r x y ⟨k, p⟩ = toll a b x (p 0) +
      ((∑ j : Fin (k + 1), (rings (r (p j)) (j / (k + 1)) ((j + 1) / (k + 1)) : ℝ)) +
        ∑ j : Fin k, toll a b (p j.castSucc) (p j.succ)) + toll a b (p (Fin.last k)) y :=
  rfl

/-- **One unit of time:** the prices after it are the least prices of ways through it. -/
theorem ofReal_state_succ (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Recorded N L ω) (hA : Fair a b A)
    (hA0 : ∀ z, 0 ≤ A z) {m : ℕ} (hm : m < N) (z : ℤ) :
    ENNReal.ofReal (state a b A L ω (((m + 1 : ℕ) : ℝ), true) z) =
      ⨅ x, ENNReal.ofReal (state a b A L ω ((m : ℝ), true) x) +
        unitCost a b Set.univ (fun i ↦ hush (columns s) (blocks ω) (i, m)) x z := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ → Reading, ∀ i, r i = hush (columns s) (blocks ω) (i, m) :=
    ⟨_, fun _ ↦ rfl⟩
  have hr' : (fun i ↦ hush (columns s) (blocks ω) (i, m)) = r := funext fun i ↦ (hr i).symm
  rw [hr']
  -- the prices after the first `j` of `k + 1` equal parts
  have parts : ∀ k : ℕ, ∃ S c : ℕ → ℤ → ℝ,
      (∀ j, S j = state a b A L ω ((m : ℝ) + (j : ℝ) / ((k : ℝ) + 1), true)) ∧
      (∀ j z, c j z = (rings (r z) ((j : ℝ) / ((k : ℝ) + 1)) (((j : ℝ) + 1) / ((k : ℝ) + 1)) : ℝ)) ∧
      S 0 = state a b A L ω ((m : ℝ), true) ∧
      S (k + 1) = state a b A L ω (((m + 1 : ℕ) : ℝ), true) := by
    intro k
    refine ⟨fun j ↦ state a b A L ω ((m : ℝ) + (j : ℝ) / ((k : ℝ) + 1), true), fun j z ↦
      (rings (r z) ((j : ℝ) / ((k : ℝ) + 1)) (((j : ℝ) + 1) / ((k : ℝ) + 1)) : ℝ), fun _ ↦ rfl,
      fun _ _ ↦ rfl, ?_, ?_⟩
    · have e : (m : ℝ) + ((0 : ℕ) : ℝ) / ((k : ℝ) + 1) = m := by
        rw [Nat.cast_zero, zero_div, add_zero]
      exact congrArg (fun t : ℝ ↦ state a b A L ω (t, true)) e
    · have e : (m : ℝ) + ((k + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by
        have e1 : (k : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos k).ne'
        rw [Nat.cast_add_one k, Nat.cast_add_one m, div_self e1]
      exact congrArg (fun t : ℝ ↦ state a b A L ω (t, true)) e
  refine le_antisymm (le_iInf fun x ↦ ?_) ?_
  · -- no way is cheaper
    unfold unitCost
    rw [ENNReal.add_iInf]
    refine le_iInf fun w ↦ ?_
    obtain ⟨⟨k, p⟩, _⟩ := w
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    obtain ⟨S, c, hS, hc, hS0, hS1⟩ := parts k
    have h1 := le_along (a := a) (b := b) (S := S) (c := c)
      (fun j ↦ by rw [hS]; exact fair_state hA L ω _) k p fun j hj z ↦ by
        obtain ⟨h2, h3, h4⟩ := part_bounds hj
        rw [hS, hS, hc, hr, Nat.cast_add_one]
        exact state_le h h2 h3 h4 z
    rw [hS0, hS1] at h1
    simp only [hc] at h1
    have h2 := fair_le_toll (fair_state hA L ω (((m + 1 : ℕ) : ℝ), true)) (p (Fin.last k)) z
    have h3 := fair_le_toll (fair_state hA L ω ((m : ℝ), true)) x (p 0)
    have h4 := wayPrice_mk a b r x z k p
    change state a b A L ω (((m + 1 : ℕ) : ℝ), true) z ≤ state a b A L ω ((m : ℝ), true) x +
      wayPrice a b r x z ⟨k, p⟩
    linarith
  · -- some way has this price
    obtain ⟨k, hk⟩ := exists_parts (s ×ˢ Finset.range N) ω
    obtain ⟨S, c, hS, hc, hS0, hS1⟩ := parts k
    have h1 : ∀ j ≤ k, ∀ z, ∃ y, S j y + c j y + toll a b y z ≤ S (j + 1) z := by
      intro j hj z
      obtain ⟨_, h3, _⟩ := part_bounds hj
      have h5 : ((j : ℝ) + 1) / ((k : ℝ) + 1) = (j : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) :=
        add_div _ _ _
      obtain ⟨y, hy⟩ := exists_le_state (A := A) ha hb h hm h3
        (fun e he w hw h6 h7 e' he' w' hw' h8 h9 ↦ hk e he w hw e' he' w' hw'
          (abs_lt.2 ⟨by linarith, by linarith⟩)) z
      refine ⟨y, ?_⟩
      rw [hS, hS, hc, hr, Nat.cast_add_one]
      exact hy
    obtain ⟨p, hp⟩ := exists_along k h1 z
    rw [hS0, hS1] at hp
    simp only [hc] at hp
    refine iInf_le_of_le (p 0) ?_
    have h2 : unitCost a b Set.univ r (p 0) z ≤
        ENNReal.ofReal (wayPrice a b r (p 0) z ⟨k, p⟩) :=
      iInf_le_of_le (⟨⟨k, p⟩, fun _ ↦ Set.mem_univ _⟩ : {w : Way // ∀ j, w.2 j ∈ Set.univ}) le_rfl
    refine (add_le_add le_rfl h2).trans ?_
    rw [← ENNReal.ofReal_add (state_nonneg hA hA0 L ω _ _)
      ((toll_nonneg ha hb _ _).trans (toll_le_wayPrice a b r _ _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := toll_self a b (p 0)
    have h4 := wayPrice_mk a b r (p 0) z k p
    linarith

/-! ### Several units of time -/

/-- **The prices at the time `n`, ring by ring, are the least prices of ways.** -/
theorem ofReal_state (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Recorded N L ω) (hA : Fair a b A)
    (hA0 : ∀ z, 0 ≤ A z) (n : ℕ) : n ≤ N → ∀ z,
      ENNReal.ofReal (state a b A L ω ((n : ℝ), true) z) =
        ⨅ x, ENNReal.ofReal (A x) + cost a b Set.univ (hush (columns s) (blocks ω)) 0 n x z := by
  induction n with
  | zero =>
    intro _ z
    have h1 : L (((0 : ℕ) : ℝ), true) ω = [] := by
      refine h.record.none _ ω h.simple fun e _ w hw hb' ↦ ?_
      obtain ⟨i, hi⟩ := hw
      have h2 := (h.unit e i).1
      have h3 : w ≤ ((0 : ℕ) : ℝ) := before_true.1 hb'
      rw [Nat.cast_zero] at h3
      have h4 : (0 : ℝ) ≤ (e.2 : ℝ) := Nat.cast_nonneg _
      linarith
    have h2 : state a b A L ω (((0 : ℕ) : ℝ), true) = A := by
      unfold state
      rw [h1]
      rfl
    rw [h2]
    simp only [cost_zero]
    refine le_antisymm (le_iInf fun x ↦ ?_) (iInf_le_of_le z (le_of_eq ?_))
    · exact (ENNReal.ofReal_le_ofReal (fair_le_toll hA x z)).trans ENNReal.ofReal_add_le
    · rw [toll_self, ENNReal.ofReal_zero, add_zero]
  | succ n ih =>
    intro hn z
    obtain ⟨U, hU⟩ : ∃ U : ℤ → ℝ≥0∞, U = fun y ↦
      unitCost a b Set.univ (fun i ↦ hush (columns s) (blocks ω) (i, n)) y z := ⟨_, rfl⟩
    have h1 := ofReal_state_succ ha hb h hA hA0 (Nat.lt_of_succ_le hn) z
    have h2 : ∀ x, cost a b Set.univ (hush (columns s) (blocks ω)) 0 (n + 1) x z =
        ⨅ y, cost a b Set.univ (hush (columns s) (blocks ω)) 0 n x y + U y := by
      intro x
      rw [cost_succ, hU]
      refine iInf_congr fun y ↦ congrArg₂ (· + ·) rfl ?_
      exact congrArg (fun q : ℕ ↦ unitCost a b {i | (i, q) ∈ (Set.univ : Set (ℤ × ℕ))}
        (fun i ↦ hush (columns s) (blocks ω) (i, q)) y z) (Nat.zero_add n)
    calc ENNReal.ofReal (state a b A L ω (((n + 1 : ℕ) : ℝ), true) z)
        = ⨅ y, ENNReal.ofReal (state a b A L ω ((n : ℝ), true) y) + U y := by rw [h1, hU]
      _ = ⨅ y, ⨅ x, ENNReal.ofReal (A x) +
            cost a b Set.univ (hush (columns s) (blocks ω)) 0 n x y + U y :=
          iInf_congr fun y ↦ by rw [ih (Nat.le_of_succ_le hn) y, ENNReal.iInf_add]
      _ = ⨅ x, ⨅ y, ENNReal.ofReal (A x) +
            cost a b Set.univ (hush (columns s) (blocks ω)) 0 n x y + U y := iInf_comm
      _ = ⨅ x, ENNReal.ofReal (A x) +
            cost a b Set.univ (hush (columns s) (blocks ω)) 0 (n + 1) x z :=
          iInf_congr fun x ↦ by
            rw [h2, ENNReal.add_iInf]
            exact iInf_congr fun y ↦ add_assoc _ _ _

end KExclusionFlux.KExclusion.Price
