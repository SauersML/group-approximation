/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Semi

/-!
# Which rings happen

If up to time `d` the clocks `l` ring, then the rings by then are the waiting times number `m` of
clock `k` for the pairs `(k, m)` in `positions l`, their times increase strictly along this list,
and their marks are those of `marks l`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace FiniteRangeExclusion.Bridge

variable {n : ℕ}

/-- The time, in units of the waiting times, of the ring number `m` of clock `k`. -/
noncomputable def timeOf (ω : Waits n) (q : Fin (n + 1) × ℕ) : ℝ :=
  ∑ i ∈ Finset.range (q.2 + 1), (ω q.1 i).1

/-- After one ring of clock `k`, its numbers move up by one. -/
def bump (k : Fin (n + 1)) (q : Fin (n + 1) × ℕ) : Fin (n + 1) × ℕ :=
  (q.1, if q.1 = k then q.2 + 1 else q.2)

/-- The clock and number of the successive rings. -/
def positions : List (Fin (n + 1)) → List (Fin (n + 1) × ℕ)
  | [] => []
  | k :: l => (k, 0) :: (positions l).map (bump k)

/-- All waiting times are positive. -/
def Positive (ω : Waits n) : Prop := ∀ k m, 0 < (ω k m).1

theorem after_self (k : Fin (n + 1)) (ω : Waits n) : after k ω k = fun m => ω k (m + 1) := by
  simp only [after, Fin.insertNth_apply_same]

theorem after_other {k j : Fin (n + 1)} (h : j ≠ k) (ω : Waits n) :
    after k ω j = cons (lower (ω k 0).1 (ω j 0)) fun m => ω j (m + 1) := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
  simp only [after, Fin.insertNth_apply_succAbove]

theorem after_positive {k : Fin (n + 1)} {ω : Waits n} (hp : Positive ω) (hf : FirstIs k ω) :
    Positive (after k ω) := by
  intro j m
  by_cases h : j = k
  · rw [h, after_self]
    exact hp k (m + 1)
  · rw [after_other h]
    cases m with
    | zero =>
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h
      have := hf i
      rw [hi] at this
      exact sub_pos.2 this
    | succ m => exact hp j (m + 1)

theorem timeOf_pos {ω : Waits n} (hp : Positive ω) (q : Fin (n + 1) × ℕ) : 0 < timeOf ω q :=
  Finset.sum_pos (fun i _ => hp q.1 i) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩

theorem timeOf_bump (k : Fin (n + 1)) (ω : Waits n) (q : Fin (n + 1) × ℕ) :
    timeOf ω (bump k q) = timeOf (after k ω) q + (ω k 0).1 := by
  obtain ⟨j, m⟩ := q
  unfold timeOf bump
  by_cases h : j = k
  · subst h
    simp only [if_true, after_self]
    rw [Finset.sum_range_succ' _ (m + 1)]
  · simp only [if_neg h, after_other h]
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ m]
    change _ = (∑ i ∈ Finset.range m, (ω j (i + 1)).1) + ((ω j 0).1 - (ω k 0).1) + (ω k 0).1
    ring

theorem bump_ne_zero (k : Fin (n + 1)) (q : Fin (n + 1) × ℕ) : bump k q ≠ (k, 0) := by
  unfold bump
  intro h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [if_pos h1] at h2
  exact Nat.succ_ne_zero _ h2

theorem bump_injective (k : Fin (n + 1)) : Function.Injective (bump k) := by
  intro q q' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine Prod.ext h1 ?_
  rw [h1] at h2
  split at h2 <;> omega

theorem exists_bump {k : Fin (n + 1)} {q : Fin (n + 1) × ℕ} (h : q ≠ (k, 0)) :
    ∃ q', bump k q' = q := by
  obtain ⟨j, m⟩ := q
  by_cases hj : j = k
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun hm => h ?_
      rw [hj, hm]
    exact ⟨(j, m'), by simp [bump, hj]⟩
  · exact ⟨(j, m), by simp [bump, hj]⟩

theorem mem_positions {d : ℝ} {l : List (Fin (n + 1))} {ω : Waits n} (hp : Positive ω)
    (h : Hist d l ω) (q : Fin (n + 1) × ℕ) : q ∈ positions l ↔ timeOf ω q ≤ d := by
  induction l generalizing d ω q with
  | nil =>
    refine ⟨fun h => absurd h List.not_mem_nil, fun hq => ?_⟩
    have h1 : (ω q.1 0).1 ≤ timeOf ω q :=
      Finset.single_le_sum (f := fun i => (ω q.1 i).1) (fun i _ => (hp q.1 i).le)
        (Finset.mem_range.2 (Nat.succ_pos _))
    exact absurd (h q.1) (not_lt.2 (h1.trans hq))
  | cons k l ih =>
    obtain ⟨hf, hle, hr⟩ := h
    have hp' := after_positive hp hf
    by_cases hq : q = (k, 0)
    · subst hq
      have : timeOf ω (k, 0) = (ω k 0).1 := by simp [timeOf]
      simp [positions, this, hle]
    · obtain ⟨q', rfl⟩ := exists_bump hq
      rw [positions, List.mem_cons, or_iff_right hq, List.mem_map_of_injective (bump_injective k),
        ih hp' hr, timeOf_bump]
      constructor <;> intro <;> linarith

theorem pairwise_positions {d : ℝ} {l : List (Fin (n + 1))} {ω : Waits n} (hp : Positive ω)
    (h : Hist d l ω) : (positions l).Pairwise fun q q' => timeOf ω q < timeOf ω q' := by
  induction l generalizing d ω with
  | nil => exact List.Pairwise.nil
  | cons k l ih =>
    obtain ⟨hf, _, hr⟩ := h
    have hp' := after_positive hp hf
    refine List.pairwise_cons.2 ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨q', _, rfl⟩ := List.mem_map.1 hq
      have : timeOf ω (k, 0) = (ω k 0).1 := by simp [timeOf]
      rw [this, timeOf_bump]
      have := timeOf_pos hp' q'
      linarith
    · refine List.pairwise_map.2 ((ih hp' hr).imp fun {q q'} hq => ?_)
      rw [timeOf_bump, timeOf_bump]
      linarith

/-- Running along the positions, with their own marks, is running along the list. -/
theorem foldl_positions {X : Type*} (a : Fin (n + 1) → ℝ) (move : Fin (n + 1) → X → X)
    (l : List (Fin (n + 1))) (ω : Waits n) (x : X) :
    (positions l).foldl (fun y q => step a move q.1 (ω q.1 q.2).2 y) x =
      runW a move l (marks l ω) x := by
  induction l generalizing ω x with
  | nil => rfl
  | cons k l ih =>
    simp only [positions, marks, runW, List.foldl_cons, List.foldl_map]
    rw [← ih]
    congr 1
    funext y q
    have hm : (ω (bump k q).1 (bump k q).2).2 = (after k ω q.1 q.2).2 := by
      obtain ⟨j, m⟩ := q
      unfold bump
      by_cases h : j = k
      · subst h
        simp only [if_true, after_self]
      · simp only [if_neg h, after_other h]
        cases m <;> rfl
    rw [hm]
    rfl

/-- Almost surely all waiting times are positive. -/
theorem ae_positive : ∀ᵐ ω ∂(waitLaw n), Positive ω := by
  unfold Positive
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro m
  have h0 : ∀ᵐ x ∂(expMeasure 1), (0 : ℝ) < x := by
    rw [ae_iff]
    have hs : MeasurableSet {x : ℝ | ¬ 0 < x} := (measurableSet_lt measurable_const
      measurable_id).compl
    rw [← lintegral_indicator_one hs, lintegral_expMeasure (measurable_one.indicator hs),
      setLIntegral_congr_fun measurableSet_Ioi (g := 0), lintegral_zero_fun]
    intro x hx
    have : x ∉ {x : ℝ | ¬ 0 < x} := fun h => h hx
    simp only [indicator_of_notMem this, mul_zero, Pi.zero_apply]
  have h1 : ∀ᵐ p ∂oneLaw, (0 : ℝ) < p.1 := Measure.quasiMeasurePreserving_fst.ae h0
  have h2 : MeasurePreserving (fun x : ℕ → ℝ × unitInterval => x m) clockSeq oneLaw :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => oneLaw) m
  have h3 : MeasurePreserving (fun ω : Waits n => ω k) (waitLaw n) clockSeq :=
    measurePreserving_eval (fun _ : Fin (n + 1) => clockSeq) k
  exact (h2.comp h3).quasiMeasurePreserving.ae h1

end FiniteRangeExclusion.Bridge
