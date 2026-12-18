import GroupApproximation.Growth.Words.Connection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# Separation: strictly ordered paths are taken to the two sides of any flip

Let `h ≤ g` on the closed window, different somewhere, and let `(a, b)` be a flip where `a` has the same
ends as `h`. One word of rings takes `h` to `a` and `g` to a path that is at least `b`. Since rings keep
the order, it is enough to do this for some path between `h` and `g` in the place of `g`:

* if the two paths meet nowhere, take `h + 2`: all steps are common;
* if they meet, but one end is different, take the path that is `h` on one side of the last (or first)
  meeting point and `h + 2` on the other side: it has all steps but one in common with `h`, and this
  special step can be moved next to the flip;
* if both ends are the same, take `h` with one minimum flipped up, and use the word for flips.

This is the combinatorial step in the proof that a small perturbation of a strictly monotone reversible
window move keeps the order.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Words

/-! ### Order for sequences -/

/-- The first `m + 1` steps are `±1`. -/
def StepSeq (m : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ i, i < m + 1 → s (i + 1) = s i + 1 ∨ s (i + 1) = s i - 1

/-- Two sequences of steps `±1` with the same parity, the first one below the second. -/
def Below (m : ℕ) (s t : ℕ → ℤ) : Prop :=
  StepSeq m s ∧ StepSeq m t ∧ ∀ i, i ≤ m + 1 → s i ≤ t i ∧ (t i - s i) % 2 = 0

theorem stepSeq_act {m : ℕ} {s : ℕ → ℤ} (hs : StepSeq m s) (r : ℕ × Bool) :
    StepSeq m (act r s) := by
  obtain ⟨k, b⟩ := r
  intro i hi
  have h := hs i hi
  by_cases h1 : i = k
  · subst h1
    have h2 : act (i, b) s i = s i := act_of_ne (i, b) s (Nat.ne_of_lt (Nat.lt_succ_self i))
    rw [h2]
    cases b
    · rw [act_false]
      split_ifs <;> omega
    · rw [act_true]
      split_ifs <;> omega
  · by_cases h2 : i = k + 1
    · subst h2
      have h3 : act (k, b) s (k + 1 + 1) = s (k + 1 + 1) :=
        act_of_ne (k, b) s (Nat.succ_ne_self (k + 1))
      rw [h3]
      cases b
      · rw [act_false]
        split_ifs <;> omega
      · rw [act_true]
        split_ifs <;> omega
    · have h3 : act (k, b) s (i + 1) = s (i + 1) :=
        act_of_ne (k, b) s fun e => h1 (Nat.succ.inj e)
      have h4 : act (k, b) s i = s i := act_of_ne (k, b) s h2
      rw [h3, h4]
      exact h

/-- A ring keeps the order. -/
theorem below_act {m : ℕ} {s t : ℕ → ℤ} (h : Below m s t) {r : ℕ × Bool} (hr : r.1 < m) :
    Below m (act r s) (act r t) := by
  obtain ⟨hs, ht, hst⟩ := h
  refine ⟨stepSeq_act hs r, stepSeq_act ht r, fun i hi => ?_⟩
  obtain ⟨k, b⟩ := r
  replace hr : k < m := hr
  by_cases h1 : i = k + 1
  · subst h1
    have a0 := hst k (by omega)
    have a1 := hst (k + 1) hi
    have a2 := hst (k + 1 + 1) (by omega)
    have b0 := hs k (by omega)
    have b1 := hs (k + 1) (by omega)
    have c0 := ht k (by omega)
    have c1 := ht (k + 1) (by omega)
    cases b
    · rw [act_false, act_false]
      split_ifs <;> constructor <;> omega
    · rw [act_true, act_true]
      split_ifs <;> constructor <;> omega
  · rw [act_of_ne (k, b) s h1, act_of_ne (k, b) t h1]
    exact hst i hi

/-- A word of rings keeps the order. -/
theorem below_runSeq {m : ℕ} (w : List (ℕ × Bool)) : (∀ r ∈ w, r.1 < m) → ∀ {s t : ℕ → ℤ},
    Below m s t → Below m (runSeq w s) (runSeq w t) := by
  induction w with
  | nil =>
    intro _ s t h
    exact h
  | cons r w ih =>
    intro hw s t h
    have h1 := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) (below_act h (hw r (by simp)))
    exact h1

/-! ### Auxiliary facts -/

theorem two_mul_choose_two_le (n : ℕ) : 2 * n.choose 2 ≤ n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    rw [choose_two_succ, e]
    omega

theorem exists_last {P : ℕ → Prop} (n : ℕ) : (∃ i, i ≤ n ∧ P i) →
    ∃ j, j ≤ n ∧ P j ∧ ∀ i, j < i → i ≤ n → ¬P i := by
  induction n with
  | zero =>
    rintro ⟨i, hi, h⟩
    exact ⟨i, hi, h, fun j h1 h2 => absurd h1 (by omega)⟩
  | succ n ih =>
    rintro ⟨i, hi, h⟩
    by_cases hP : P (n + 1)
    · exact ⟨n + 1, le_rfl, hP, fun j h1 h2 => absurd h1 (by omega)⟩
    · have hin : i ≠ n + 1 := fun e => hP (e ▸ h)
      obtain ⟨j, hj, hPj, hlast⟩ := ih ⟨i, by omega, h⟩
      refine ⟨j, by omega, hPj, fun q h1 h2 => ?_⟩
      by_cases hq : q = n + 1
      · rw [hq]
        exact hP
      · exact hlast q h1 (by omega)

theorem exists_first {P : ℕ → Prop} (h : ∃ i, P i) : ∃ j, P j ∧ ∀ i, i < j → ¬P i := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hi => Nat.find_min h hi⟩

theorem exists_split_one : ∀ (k : ℕ) (l : List Bool), k + 1 ≤ l.length →
    ∃ (u : List Bool) (p : Bool) (v : List Bool), l = u ++ p :: v ∧ u.length = k
  | 0, p :: v, _ => ⟨[], p, v, rfl, rfl⟩
  | 0, [], h => absurd h (by simp)
  | k + 1, [], h => absurd h (by simp)
  | k + 1, a :: l, h => by
    rw [List.length_cons] at h
    obtain ⟨u, p, v, e, hu⟩ := exists_split_one k l (by omega)
    exact ⟨a :: u, p, v, by rw [e, List.cons_append], by rw [List.length_cons, hu]⟩

/-- Adding a constant does not change the steps. -/
theorem hasSteps_of_add {s t : ℕ → ℤ} {d : ℤ} {l : List Bool} : ∀ {k : ℕ}, HasSteps s k l →
    (∀ i, k ≤ i → i ≤ k + l.length → t i = s i + d) → HasSteps t k l := by
  induction l with
  | nil => exact fun _ _ => trivial
  | cons b l ih =>
    intro k h e
    rw [List.length_cons] at e
    refine ⟨?_, ih h.2 fun i h1 h2 => e i (by omega) (by omega)⟩
    have h1 := h.1
    have h2 := e k (by omega) (by omega)
    have h3 := e (k + 1) (by omega) (by omega)
    omega

theorem hasPairs_common {s t : ℕ → ℤ} {l : List Bool} :
    HasPairs (l.map dup) s t ↔ HasSteps s 0 l ∧ HasSteps t 0 l := by
  unfold HasPairs
  rw [map_fst_dup, map_snd_dup]

theorem hasPairs_shift {s t : ℕ → ℤ} {c : Bool} {u v : List Bool} :
    HasPairs (u.map dup ++ (c, !c) :: v.map dup) s t ↔
      HasSteps s 0 (u ++ c :: v) ∧ HasSteps t 0 (u ++ (!c) :: v) := by
  unfold HasPairs
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons, map_fst_dup, map_fst_dup,
    map_snd_dup, map_snd_dup]

/-- After the word, the sequence with the steps of `A` and the same start is `A`. -/
theorem runSeq_eq {m : ℕ} {w : List (ℕ × Bool)} {s A : ℕ → ℤ} {l : List Bool}
    (hl : l.length = m + 1) (h : HasSteps (runSeq w s) 0 l) (hA : HasSteps A 0 l)
    (h0 : A 0 = s 0) : ∀ i, i ≤ m + 1 → runSeq w s i = A i := by
  intro i hi
  have h1 := hasSteps_sub hA h i (Nat.zero_le i) (by omega)
  rw [runSeq_zero] at h1
  omega

/-! ### The three cases -/

section Cases

variable {m : ℕ} {s t t₀ A : ℕ → ℤ}

/-- The paths meet nowhere: a parallel path in between. -/
theorem separate_parallel {l l' : List Bool} (hl : l.length = m + 1) (hl' : l'.length = m + 1)
    (hs : HasSteps s 0 l) (hA : HasSteps A 0 l') (h0 : A 0 = s 0) (h1 : A (m + 1) = s (m + 1))
    (ht₀ : ∀ i, t₀ i = s i + 2) :
    ∃ w : List (ℕ × Bool), w.length ≤ (m + 2) ^ 2 ∧ (∀ r ∈ w, r.1 < m) ∧
      (∀ i, i ≤ m + 1 → runSeq w s i = A i) ∧ ∀ i, i ≤ m + 1 → runSeq w t₀ i = A i + 2 := by
  have hperm := perm_of_ends hs hA hl hl' h0.symm h1.symm
  have ht : HasSteps t₀ 0 l := hasSteps_of_add hs fun i _ _ => ht₀ i
  obtain ⟨w, hw, hwm, hP⟩ := go_common hl hperm _ _ (hasPairs_common.2 ⟨hs, ht⟩)
  obtain ⟨hPs, hPt⟩ := hasPairs_common.1 hP
  refine ⟨w, ?_, hwm, runSeq_eq hl' hPs hA h0, fun i hi => ?_⟩
  · have h2 := two_mul_choose_two_le (m + 1)
    have e : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    have e' : (m + 2) ^ 2 = m * m + 4 * m + 4 := by ring
    rw [e] at h2
    rw [e']
    omega
  · have h2 := hasSteps_sub hA hPt i (Nat.zero_le i) (by omega)
    rw [runSeq_zero, ht₀ 0] at h2
    omega

/-- One end is different: a path in between that has all steps but one in common. -/
theorem separate_shift {c : Bool} {u v U W : List Bool} (hlen : u.length + v.length = m)
    (hlen' : U.length + W.length = m) (hs : HasSteps s 0 (u ++ c :: v))
    (ht₀ : HasSteps t₀ 0 (u ++ (!c) :: v)) (hA : HasSteps A 0 (U ++ c :: W)) (h0 : A 0 = s 0)
    (h1 : A (m + 1) = s (m + 1)) :
    ∃ w : List (ℕ × Bool), w.length ≤ (m + 2) ^ 2 ∧ (∀ r ∈ w, r.1 < m) ∧
      (∀ i, i ≤ m + 1 → runSeq w s i = A i) ∧
      (∀ i, i ≤ U.length → runSeq w t₀ i = A i + (t₀ 0 - s 0)) ∧
      ∀ i, U.length + 1 ≤ i → i ≤ m + 1 →
        runSeq w t₀ i = A i + (t₀ 0 - s 0) + (step (!c) - step c) := by
  have hl : (u ++ c :: v).length = m + 1 := by
    rw [List.length_append, List.length_cons]
    omega
  have hl' : (U ++ c :: W).length = m + 1 := by
    rw [List.length_append, List.length_cons]
    omega
  have hperm := perm_of_ends hs hA hl hl' h0.symm h1.symm
  obtain ⟨w, hw, hwm, hP⟩ := go_shift c hlen hperm _ _ (hasPairs_shift.2 ⟨hs, ht₀⟩)
  obtain ⟨hPs, hPt⟩ := hasPairs_shift.1 hP
  have hrun0 : runSeq w t₀ 0 = t₀ 0 := runSeq_zero w t₀
  rw [hasSteps_append, Nat.zero_add, hasSteps_cons] at hPt
  have hA' := hA
  rw [hasSteps_append, Nat.zero_add, hasSteps_cons] at hA'
  obtain ⟨hT1, hT2, hT3⟩ := hPt
  obtain ⟨hA1, hA2, hA3⟩ := hA'
  have left : ∀ i, i ≤ U.length → runSeq w t₀ i = A i + (t₀ 0 - s 0) := by
    intro i hi
    have h2 := hasSteps_sub hA1 hT1 i (Nat.zero_le i) (by omega)
    omega
  refine ⟨w, ?_, hwm, runSeq_eq hl' hPs hA h0, left, fun i hi hi' => ?_⟩
  · have h2 := two_mul_choose_two_le (m + 1)
    have e : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    have e' : (m + 2) ^ 2 = m * m + 4 * m + 4 := by ring
    rw [e] at h2
    rw [e']
    omega
  · have h2 := hasSteps_sub hA3 hT3 i hi (by omega)
    have h3 := left U.length le_rfl
    omega

/-- Both ends are the same: a path in between that is one flip higher. -/
theorem separate_flip {u v U W : List Bool} (hlen : u.length + v.length + 1 = m)
    (hlen' : U.length + W.length + 1 = m) (hs : HasSteps s 0 (u ++ false :: true :: v))
    (hA : HasSteps A 0 (U ++ false :: true :: W)) (h0 : A 0 = s 0) (h1 : A (m + 1) = s (m + 1)) :
    ∃ w : List (ℕ × Bool), w.length ≤ (m + 2) ^ 2 ∧ (∀ r ∈ w, r.1 < m) ∧
      (∀ i, i ≤ m + 1 → runSeq w s i = A i) ∧
      ∀ i, i ≤ m + 1 → A i + (if i = U.length + 1 then 2 else 0) ≤
        runSeq w (act (u.length, true) s) i := by
  have hl : (u ++ false :: true :: v).length = m + 1 := by
    rw [List.length_append, List.length_cons, List.length_cons]
    omega
  have hl' : (U ++ false :: true :: W).length = m + 1 := by
    rw [List.length_append, List.length_cons, List.length_cons]
    omega
  have hperm := perm_of_ends hs hA hl hl' h0.symm h1.symm
  have ht₀ : HasSteps (act (u.length, true) s) 0 (u ++ true :: false :: v) :=
    hasSteps_act_true hs fun h => Bool.false_ne_true h.1
  obtain ⟨w, hw, hwm, hP⟩ := go_flip hlen hperm _ _ (hasPairs_flip.2 ⟨hs, ht₀⟩)
  obtain ⟨hPs, hPt⟩ := hasPairs_flip.1 hP
  have hrun0 : runSeq w (act (u.length, true) s) 0 = A 0 := by
    rw [runSeq_zero, h0]
    exact act_of_ne (u.length, true) s (Nat.succ_ne_zero u.length).symm
  rw [hasSteps_append, Nat.zero_add, hasSteps_cons, hasSteps_cons] at hPt
  have hA' := hA
  rw [hasSteps_append, Nat.zero_add, hasSteps_cons, hasSteps_cons] at hA'
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hPt
  obtain ⟨hA1, hA2, hA3, hA4⟩ := hA'
  have et : step true = 1 := rfl
  have ef : step false = -1 := rfl
  have h3 := hasSteps_sub hA1 hT1 U.length (Nat.zero_le _) (by omega)
  refine ⟨w, ?_, hwm, runSeq_eq hl' hPs hA h0, fun i hi => ?_⟩
  · have h2 := two_mul_choose_two_le m
    have e' : (m + 2) ^ 2 = m * m + 4 * m + 4 := by ring
    rw [e']
    omega
  · by_cases hi1 : i ≤ U.length
    · have h2 := hasSteps_sub hA1 hT1 i (Nat.zero_le i) (by omega)
      rw [if_neg (by omega)]
      omega
    · by_cases hi2 : i = U.length + 1
      · rw [if_pos hi2, hi2]
        omega
      · have h2 := hasSteps_sub hA4 hT4 i (by omega) (by omega)
        rw [if_neg hi2]
        omega

/-- If both ends are the same, some minimum of the lower path can rise and stays below the upper
one. -/
theorem Below.exists_min (h : Below m s t) (h0 : s 0 = t 0) (h1 : s (m + 1) = t (m + 1))
    (hne : ∃ i, i ≤ m + 1 ∧ s i ≠ t i) :
    ∃ k, k < m ∧ s k = s (k + 1) + 1 ∧ s (k + 1 + 1) = s (k + 1) + 1 ∧ s (k + 1) + 2 ≤ t (k + 1) := by
  obtain ⟨hs, ht, hst⟩ := h
  have hS : ((Finset.range (m + 2)).filter fun i => s i < t i).Nonempty := by
    obtain ⟨i, hi, hsi⟩ := hne
    have h2 := (hst i hi).1
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ s hS
  obtain ⟨hjm, hlt⟩ := Finset.mem_filter.1 hj
  rw [Finset.mem_range] at hjm
  have hj0 : j ≠ 0 := fun e => by
    rw [e, h0] at hlt
    exact lt_irrefl _ hlt
  have hj1 : j ≠ m + 1 := fun e => by
    rw [e, h1] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have key : ∀ i, i ≤ m + 1 → s i < t i → s (k + 1) ≤ s i := fun i hi h2 =>
    hmin i (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h2⟩)
  have a0 := hst k (by omega)
  have a1 := hst (k + 1) (by omega)
  have a2 := hst (k + 1 + 1) (by omega)
  have b0 := hs k (by omega)
  have b1 := hs (k + 1) (by omega)
  have c0 := ht k (by omega)
  have c1 := ht (k + 1) (by omega)
  have k0 := key k (by omega)
  have k2 := key (k + 1 + 1) (by omega)
  refine ⟨k, by omega, ?_, ?_, by omega⟩
  · by_contra hcon
    have h2 : s k < t k := by omega
    have h3 := k0 h2
    omega
  · by_contra hcon
    have h2 : s (k + 1 + 1) < t (k + 1 + 1) := by omega
    have h3 := k2 h2
    omega

/-- **Separation**, for sequences. -/
theorem separate {U W : List Bool} (hlen' : U.length + W.length + 1 = m) (h : Below m s t)
    (hne : ∃ i, i ≤ m + 1 ∧ s i ≠ t i) (hA : HasSteps A 0 (U ++ false :: true :: W))
    (h0 : A 0 = s 0) (h1 : A (m + 1) = s (m + 1)) :
    ∃ w : List (ℕ × Bool), w.length ≤ (m + 2) ^ 2 ∧ (∀ r ∈ w, r.1 < m) ∧
      (∀ i, i ≤ m + 1 → runSeq w s i = A i) ∧
      ∀ i, i ≤ m + 1 → A i + (if i = U.length + 1 then 2 else 0) ≤ runSeq w t i := by
  have hl' : (U ++ false :: true :: W).length = m + 1 := by
    rw [List.length_append, List.length_cons, List.length_cons]
    omega
  obtain ⟨hs, ht, hst⟩ := h
  have et : step true = 1 := rfl
  have ef : step false = -1 := rfl
  -- it is enough to find a path in between
  have finish : ∀ t₀ : ℕ → ℤ, StepSeq m t₀ → (∀ i, i ≤ m + 1 → t₀ i ≤ t i ∧ (t i - t₀ i) % 2 = 0) →
      (∃ w : List (ℕ × Bool), w.length ≤ (m + 2) ^ 2 ∧ (∀ r ∈ w, r.1 < m) ∧
        (∀ i, i ≤ m + 1 → runSeq w s i = A i) ∧
        ∀ i, i ≤ m + 1 → A i + (if i = U.length + 1 then 2 else 0) ≤ runSeq w t₀ i) →
      ∃ w : List (ℕ × Bool), w.length ≤ (m + 2) ^ 2 ∧ (∀ r ∈ w, r.1 < m) ∧
        (∀ i, i ≤ m + 1 → runSeq w s i = A i) ∧
        ∀ i, i ≤ m + 1 → A i + (if i = U.length + 1 then 2 else 0) ≤ runSeq w t i := by
    rintro t₀ hp hle ⟨w, hw, hwm, hws, hwt⟩
    have h2 := below_runSeq w hwm (⟨hp, ht, hle⟩ : Below m t₀ t)
    exact ⟨w, hw, hwm, hws, fun i hi => (hwt i hi).trans (h2.2.2 i hi).1⟩
  obtain ⟨l, hl, hsl⟩ := exists_hasSteps (s := s) (m + 1) 0 fun i _ hi => hs i (by omega)
  by_cases hmeet : ∃ i, i ≤ m + 1 ∧ s i = t i
  · by_cases hright : s (m + 1) = t (m + 1)
    · by_cases hleft : s 0 = t 0
      · -- both ends are the same
        obtain ⟨k, hk, hk0, hk2, hkt⟩ :=
          Below.exists_min (⟨hs, ht, hst⟩ : Below m s t) hleft hright hne
        obtain ⟨u, p, q, v, rfl, hu⟩ := exists_split k l (by omega)
        subst hu
        obtain ⟨rfl, rfl⟩ := steps_at_min hsl hk0 hk2
        rw [List.length_append, List.length_cons, List.length_cons] at hl
        refine finish (act (u.length, true) s) (stepSeq_act hs _) (fun i hi => ?_)
          (separate_flip (by omega) hlen' hsl hA h0 h1)
        have h2 := hst i hi
        by_cases hi1 : i = u.length + 1
        · rw [hi1, act_true, if_pos ⟨rfl, hk0, hk2⟩]
          rw [hi1] at h2
          omega
        · rw [act_of_ne (u.length, true) s hi1]
          exact h2
      · -- the left ends are different: go up to the first meeting point
        obtain ⟨j, ⟨hjm, hj⟩, hfirst⟩ := exists_first hmeet
        have hj0 : j ≠ 0 := fun e => hleft (e ▸ hj)
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have hgap : ∀ i, i < k + 1 → s i + 2 ≤ t i := fun i hi => by
          have h2 := hst i (by omega)
          have h3 : s i ≠ t i := fun e => hfirst i hi ⟨by omega, e⟩
          omega
        obtain ⟨u, p, v, rfl, hu⟩ := exists_split_one k l (by omega)
        subst hu
        rw [List.length_append, List.length_cons] at hl
        have hsl' := hsl
        rw [hasSteps_append, Nat.zero_add, hasSteps_cons] at hsl'
        obtain ⟨hu1, hu2, hu3⟩ := hsl'
        have hg := hgap u.length (by omega)
        have hstep := ht u.length (by omega)
        have hp : p = true := by
          cases p
          · exfalso
            omega
          · rfl
        subst hp
        obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ → ℤ, t₀ = fun i => if i < u.length + 1 then s i + 2 else s i :=
          ⟨_, rfl⟩
        have hlow : ∀ i, i < u.length + 1 → t₀ i = s i + 2 := fun i hi => by
          rw [ht₀]
          exact if_pos hi
        have hhigh : ∀ i, u.length + 1 ≤ i → t₀ i = s i := fun i hi => by
          rw [ht₀]
          exact if_neg (by omega)
        have ht₀s : HasSteps t₀ 0 (u ++ (!true) :: v) := by
          rw [hasSteps_append, Nat.zero_add, hasSteps_cons]
          refine ⟨hasSteps_of_add hu1 fun i _ hi => hlow i (by omega), ?_,
            hasSteps_congr hu3 fun i hi _ => hhigh i hi⟩
          have h2 := hlow u.length (by omega)
          have h3 := hhigh (u.length + 1) le_rfl
          have h4 : step (!true) = -1 := rfl
          omega
        have hsplit : U ++ false :: true :: W = (U ++ [false]) ++ true :: W := by
          rw [List.append_assoc, List.cons_append, List.nil_append]
        rw [hsplit] at hA
        obtain ⟨w, hw, hwm, hws, hwl, hwr⟩ := separate_shift (c := true) (m := m) (by omega)
          (by rw [List.length_append, List.length_singleton]; omega) hsl ht₀s hA h0 h1
        rw [List.length_append, List.length_singleton] at hwl hwr
        have h00 := hlow 0 (by omega)
        have h4 : step (!true) = -1 := rfl
        refine finish t₀ ?_ (fun i hi => ?_) ⟨w, hw, hwm, hws, fun i hi => ?_⟩
        · intro i hi
          have h2 := hs i hi
          by_cases hi1 : i < u.length
          · rw [hlow i (by omega), hlow (i + 1) (by omega)]
            omega
          · by_cases hi2 : i = u.length
            · rw [hi2, hlow u.length (by omega), hhigh (u.length + 1) le_rfl]
              omega
            · rw [hhigh i (by omega), hhigh (i + 1) (by omega)]
              exact h2
        · have h2 := hst i hi
          by_cases hi1 : i < u.length + 1
          · have h3 := hgap i hi1
            rw [hlow i hi1]
            omega
          · rw [hhigh i (by omega)]
            exact h2
        · by_cases hi1 : i ≤ U.length + 1
          · have h2 := hwl i hi1
            split_ifs <;> omega
          · have h2 := hwr i (by omega) hi
            rw [if_neg (by omega)]
            omega
    · -- the right ends are different: go up after the last meeting point
      obtain ⟨j, hjm, hj, hlast⟩ := exists_last (m + 1) hmeet
      have hjm' : j ≠ m + 1 := fun e => hright (e ▸ hj)
      have hgap : ∀ i, j < i → i ≤ m + 1 → s i + 2 ≤ t i := fun i hi hi' => by
        have h2 := hst i hi'
        have h3 : s i ≠ t i := hlast i hi hi'
        omega
      obtain ⟨u, p, v, rfl, hu⟩ := exists_split_one j l (by omega)
      subst hu
      rw [List.length_append, List.length_cons] at hl
      have hsl' := hsl
      rw [hasSteps_append, Nat.zero_add, hasSteps_cons] at hsl'
      obtain ⟨hu1, hu2, hu3⟩ := hsl'
      have hg := hgap (u.length + 1) (by omega) (by omega)
      have hstep := ht u.length (by omega)
      have hp : p = false := by
        cases p
        · rfl
        · exfalso
          omega
      subst hp
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ → ℤ, t₀ = fun i => if i < u.length + 1 then s i else s i + 2 :=
        ⟨_, rfl⟩
      have hlow : ∀ i, i < u.length + 1 → t₀ i = s i := fun i hi => by
        rw [ht₀]
        exact if_pos hi
      have hhigh : ∀ i, u.length + 1 ≤ i → t₀ i = s i + 2 := fun i hi => by
        rw [ht₀]
        exact if_neg (by omega)
      have ht₀s : HasSteps t₀ 0 (u ++ (!false) :: v) := by
        rw [hasSteps_append, Nat.zero_add, hasSteps_cons]
        refine ⟨hasSteps_congr hu1 fun i _ hi => hlow i (by omega), ?_,
          hasSteps_of_add hu3 fun i hi _ => hhigh i hi⟩
        have h2 := hlow u.length (by omega)
        have h3 := hhigh (u.length + 1) le_rfl
        have h4 : step (!false) = 1 := rfl
        omega
      obtain ⟨w, hw, hwm, hws, hwl, hwr⟩ := separate_shift (c := false) (m := m) (by omega)
        (by rw [List.length_cons]; omega) hsl ht₀s hA h0 h1
      have h00 := hlow 0 (by omega)
      have h4 : step (!false) = 1 := rfl
      refine finish t₀ ?_ (fun i hi => ?_) ⟨w, hw, hwm, hws, fun i hi => ?_⟩
      · intro i hi
        have h2 := hs i hi
        by_cases hi1 : i < u.length
        · rw [hlow i (by omega), hlow (i + 1) (by omega)]
          exact h2
        · by_cases hi2 : i = u.length
          · rw [hi2, hlow u.length (by omega), hhigh (u.length + 1) le_rfl]
            omega
          · rw [hhigh i (by omega), hhigh (i + 1) (by omega)]
            omega
      · have h2 := hst i hi
        by_cases hi1 : i < u.length + 1
        · rw [hlow i hi1]
          exact h2
        · have h3 := hgap i (by omega) hi
          rw [hhigh i (by omega)]
          omega
      · by_cases hi1 : i ≤ U.length
        · have h2 := hwl i hi1
          rw [if_neg (by omega)]
          omega
        · have h2 := hwr i (by omega) hi
          split_ifs <;> omega
  · -- the paths meet nowhere
    have hgap : ∀ i, i ≤ m + 1 → s i + 2 ≤ t i := fun i hi => by
      have h2 := hst i hi
      have h3 : s i ≠ t i := fun e => hmeet ⟨i, hi, e⟩
      omega
    obtain ⟨w, hw, hwm, hws, hwt⟩ :=
      separate_parallel (t₀ := fun i => s i + 2) hl hl' hsl hA h0 h1 fun _ => rfl
    refine finish (fun i => s i + 2) ?_ (fun i hi => ?_) ⟨w, hw, hwm, hws, fun i hi => ?_⟩
    · intro i hi
      have h2 := hs i hi
      change s (i + 1) + 2 = s i + 2 + 1 ∨ s (i + 1) + 2 = s i + 2 - 1
      omega
    · have h2 := hst i hi
      have h3 := hgap i hi
      change s i + 2 ≤ t i ∧ (t i - (s i + 2)) % 2 = 0
      omega
    · rw [hwt i hi]
      split_ifs <;> omega

end Cases

/-! ### Separation for profiles -/

variable {V : Type*} [AddCommGroupWithOne V] [DecidableEq V]

/-- **Separation.** Let `h ≤ g` on the closed window, with the same parity and different somewhere, and
let `(a, b)` be a flip in the window where `a` has the ends of `h`. A word of at most `(m + 2) ^ 2`
single rings at sites of the window takes `h` to `a`, and `g` to a path that is at least `b`. -/
theorem separation {m : ℕ} {x y : V} {h g a b : V → ℤ} (hV : Fits V m) (hh : PathOn x m h)
    (hg : PathOn x m g) (ha : PathOn x m a)
    (hle : ∀ i : ℕ, i ≤ m + 1 → h (x + (i : V)) ≤ g (x + (i : V))) (hpar : Even (g x - h x))
    (hne : ∃ i : ℕ, i ≤ m + 1 ∧ h (x + (i : V)) ≠ g (x + (i : V))) (h0 : a x = h x)
    (h1 : a (x + ((m + 1 : ℕ) : V)) = h (x + ((m + 1 : ℕ) : V))) (hy : y ∈ window x m)
    (hf : IsFlip y a b) :
    ∃ w : List (V × Bool), w.length ≤ (m + 2) ^ 2 ∧ (∀ r ∈ w, r.1 ∈ window x m) ∧
      (∀ i : ℕ, i ≤ m + 1 → runWord w h (x + (i : V)) = a (x + (i : V))) ∧
      ∀ i : ℕ, i ≤ m + 1 → b (x + (i : V)) ≤ runWord w g (x + (i : V)) := by
  obtain ⟨U, W, hlen, hyU, hA, -⟩ := exists_steps_of_isFlip hV ha hy hf
  have hs : StepSeq m (seq x h) := hh
  have ht : StepSeq m (seq x g) := hg
  have hparity : ∀ i : ℕ, i ≤ m + 1 → (seq x g i - seq x h i) % 2 = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [seq_zero, seq_zero]
      exact Int.even_iff.1 hpar
    | succ i ih =>
      intro hi
      have h2 := ih (by omega)
      have h3 := hs i (by omega)
      have h4 := ht i (by omega)
      omega
  have hbelow : Below m (seq x h) (seq x g) := ⟨hs, ht, fun i hi => ⟨hle i hi, hparity i hi⟩⟩
  obtain ⟨w, hw, hwm, hws, hwt⟩ := separate hlen hbelow hne hA
    (by rw [seq_zero, seq_zero, h0]) h1
  refine ⟨embedWord x w, ?_, embedWord_mem hwm, fun i hi => ?_, fun i hi => ?_⟩
  · rw [embedWord, List.length_map]
    exact hw
  · exact (seq_runWord hV w hwm h (seq x h) (fun _ _ => rfl) i hi).trans (hws i hi)
  · have h2 := seq_runWord hV w hwm g (seq x g) (fun _ _ => rfl) i hi
    have h3 := hwt i hi
    rw [← h2] at h3
    refine le_trans (le_of_eq ?_) h3
    rw [hf.2]
    by_cases hi1 : i = U.length + 1
    · rw [if_pos hi1, hi1, ← hyU, Function.update_self, hyU]
      rfl
    · rw [if_neg hi1, add_zero, Function.update_of_ne]
      · rfl
      · intro e
        rw [hyU] at e
        exact hi1 (site_inj hV x hi (by omega) e)

end GroupApproximation.Growth.Words
