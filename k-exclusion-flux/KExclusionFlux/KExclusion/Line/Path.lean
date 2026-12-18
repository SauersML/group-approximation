/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Neighbours.Path
public import KExclusionFlux.KExclusion.Statement

/-!
# K-exclusion: the clocks determine the course of events

The numbers of crossings follow a rule with neighbours: at a ring of the bond `i` the new number
depends only on the numbers at `i - 1`, `i` and `i + 1` (`jump`, `runs_iff`).  So the general result
for such rules applies: if the rings are `Sparse`, then there is exactly one course of events for
every start (`existsUnique_runs`).

This file has no probability in it.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped NNReal Topology

namespace KExclusionFlux.KExclusion

open Growth.Neighbours (Follows Sparse course move follows_course)

/-- The number of crossings of the bond `i` after a ring of this bond, if the numbers at `i - 1`,
`i`, `i + 1` were `a`, `b`, `c` just before. -/
def jump (K : ℕ) (η : ℤ → ℕ) (i : ℤ) (a b c : ℕ) : ℕ :=
  if 0 < (η (i + 1) : ℤ) + c - b ∧ (η i : ℤ) + b - a < K then b + 1 else b

theorem jump_le (K : ℕ) (η : ℤ → ℕ) (i : ℤ) (a b c : ℕ) : jump K η i a b c ≤ b + 1 := by
  unfold jump
  split
  · exact le_rfl
  · exact Nat.le_succ b

open Classical in
theorem move_jump (K : ℕ) (η c : ℤ → ℕ) (i : ℤ) :
    move (jump K η) c i = if CanMove K η c i then c i + 1 else c i := by
  have h₀ : i + 1 - 1 = i := by omega
  have h : (0 < (η (i + 1) : ℤ) + c (i + 1) - c i ∧ (η i : ℤ) + c i - c (i - 1) < K) ↔
      CanMove K η c i := by
    unfold CanMove load
    rw [h₀]
  unfold move jump
  by_cases h' : CanMove K η c i
  · rw [if_pos h', if_pos (h.2 h')]
  · rw [if_neg h', if_neg fun h'' ↦ h' (h.1 h'')]

variable {K : ℕ} {η : ℤ → ℕ} {ω : Clocks}

/-- The courses of events are the paths of the rule `jump` that start with zero crossings. -/
theorem runs_iff {c : ℝ≥0 → ℤ → ℕ} :
    Runs K η ω c ↔ Follows (jump K η) (fun _ ↦ 0) (RingsAt ω) c := by
  constructor
  · intro h
    exact ⟨h.start, h.still, fun i t hr ↦ (h.ring i t hr).mono fun s hs ↦
      hs.trans (move_jump K η (c s) i).symm⟩
  · intro h
    exact ⟨h.start, h.still, fun i t hr ↦ (h.ring i t hr).mono fun s hs ↦
      hs.trans (move_jump K η (c s) i)⟩

/-- **For such readings of the clocks there is exactly one course of events, from every start.** -/
theorem existsUnique_runs (K : ℕ) (η : ℤ → ℕ) (hω : Sparse (RingsAt ω)) :
    ∃! c, Runs K η ω c :=
  ⟨course (jump K η) (fun _ ↦ 0) (RingsAt ω), runs_iff.2 (follows_course hω), fun _ hc ↦
    funext fun t ↦ funext fun i ↦ (runs_iff.1 hc).eq_course hω t i⟩

/-- The number of crossings in the statement is that of the path. -/
theorem crossed_eq (hω : Sparse (RingsAt ω)) (T : ℝ≥0) :
    crossed K η T ω = course (jump K η) (fun _ ↦ 0) (RingsAt ω) T 0 := by
  have h := existsUnique_runs K η hω
  unfold crossed
  rw [dif_pos h]
  exact (runs_iff.1 h.choose_spec.1).eq_course hω T 0

end KExclusionFlux.KExclusion
