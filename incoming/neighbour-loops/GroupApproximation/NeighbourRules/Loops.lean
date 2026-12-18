import GroupApproximation.NeighbourRules.Plane

/-!
# The lemma on loops: rings lower the integral along the shift

Heights `h : ℤ → ℤ` are nondecreasing.  A ring at `k` replaces `h k` by
`g (h (k - 1)) (h k) (h (k + 1))`, where the rule `g` keeps the order, commutes with constants,
moves a place by at most `R`, and moves no place beyond its neighbours (`Rule`, `Rule.Within`).

The *shift* by `l` is a path of profiles: place after place from the left, the height at the place
`r` goes from `h r` to `h (r + 1) + l` in unit steps (`shift`, `stage`).  Let `L` be the list of all
later rings, each with its own rule, and `Q` the profile that they make.  For places `i < j` and a
nondecreasing `ψ` a step from `p` to `p'` on this path has the weight
`(Q p' j - Q p j) * ψ (Q p j - Q p i)`, and `along` is the sum of the weights along the path.

**The lemma** (`sum_along_ringAt_le`).  Let `R ≤ l + 1`.  Sum over all places `k` the integral along
the shift of the profile after a ring at `k`.  This is at most the sum over `k` of the integrals
along the shift of `h`, if the ring at `k` is applied to every profile on the path.

*The sums are finite.*  `m` and `n` are places such that `Q p i` and `Q p j` depend only on the
heights between them (`Sees`).  Such places exist for every list (`sees_of_length`).  Then all rings
at `k ≤ m` and `n < k`, and all stages `r < m` and `n < r`, contribute the same on both sides.

*The condition.*  `R ≤ l + 1` is needed: for every `l ≥ 0` the lemma fails for a rule that moves a
place by up to `l + 2` (file `Sharp`).  For real heights and integrals the condition would be
`R ≤ l`; one unit is gained because the heights are whole and every step is weighed at its start.
For `l < 0` the condition leaves only the ring that changes nothing.

*Proof.*  Behind the ring, the ring at `k` on the path does what the ring at `k + 1` does before it
(`stage_rung_of_gt`), so most stages cancel.  What is left sorts into planes, in which only the
heights at `r` and `r + 1` move, and in each plane it is one closed loop (`Plane.one_loop`).

*Credit.*  To move a profile to its translate one place after the other and to read off a sign in a
plane is the proof of Lemma 3.1 in *Strong KPZ universality for last-passage percolation*, version
of 16 December 2026, repository `nitromannitol/KPZ-universality`: an AI-generated text, unverified
by its own words, produced with agents run by A. Bou-Rabee, Z. Yang and L. Zhang.  There a whole row
is updated at once.  The form for one particle at a time and general rules is written out in
`research/neighbour-rules-have-diffusive-distances-proof.md` of this repository.
-/

set_option autoImplicit false

open Finset (Ico Icc Ioc)

namespace GroupApproximation.NeighbourRules

/-! ### The shift of a profile -/

/-- The profile on the shift of `h` by `l` at the moment when the place `r` has the height `x`: the
places before `r` are shifted, those after `r` are not. -/
def shift (l : ℤ) (h : ℤ → ℤ) (r x : ℤ) : ℤ → ℤ := fun q ↦
  if q < r then h (q + 1) + l else if q = r then x else h q

section Shift

variable {l : ℤ} {h : ℤ → ℤ} {r x q : ℤ}

theorem shift_lt (hq : q < r) : shift l h r x q = h (q + 1) + l :=
  if_pos hq

theorem shift_self : shift l h r x r = x := by
  unfold shift
  rw [if_neg (lt_irrefl r), if_pos rfl]

theorem shift_gt (hq : r < q) : shift l h r x q = h q := by
  unfold shift
  rw [if_neg (show ¬ q < r by omega), if_neg (show ¬ q = r by omega)]

/-- Two stages of the shift differ only at their two places. -/
theorem shift_succ (h₁ : q ≠ r) (h₂ : q ≠ r + 1) (y : ℤ) :
    shift l h (r + 1) x q = shift l h r y q := by
  rcases lt_or_gt_of_ne h₁ with hq | hq
  · rw [shift_lt (show q < r + 1 by omega), shift_lt hq]
  · rw [shift_gt (show r + 1 < q by omega), shift_gt hq]

theorem shift_ne (h₁ : q ≠ r) (y : ℤ) : shift l h r x q = shift l h r y q := by
  rcases lt_or_gt_of_ne h₁ with hq | hq
  · rw [shift_lt hq, shift_lt hq]
  · rw [shift_gt hq, shift_gt hq]

end Shift

section Rings

variable (G : Rule) (l : ℤ) (h : ℤ → ℤ) (r x : ℤ)

/-- A ring that comes much later than the moving place: ring and shift commute. -/
theorem ringAt_shift_of_lt {k : ℤ} (hr : r + 1 < k) :
    G.ringAt k (shift l h r x) = shift l (G.ringAt k h) r x := by
  funext q
  by_cases hq : q = k
  · rw [hq, G.ring_self, shift_gt (show r < k - 1 by omega), shift_gt (show r < k by omega),
      shift_gt (show r < k + 1 by omega), shift_gt (show r < k by omega), G.ring_self]
  · rw [G.ring_ne hq]
    rcases lt_trichotomy q r with h₁ | h₁ | h₁
    · rw [shift_lt h₁, shift_lt h₁, G.ring_ne (show q + 1 ≠ k by omega)]
    · rw [h₁, shift_self, shift_self]
    · rw [shift_gt h₁, shift_gt h₁, G.ring_ne hq]

/-- A ring at `k` on the shifted part is a ring at `k + 1` before the shift. -/
theorem ringAt_shift_of_gt {k : ℤ} (hr : k + 1 < r) :
    G.ringAt k (shift l h r x) = shift l (G.ringAt (k + 1) h) r x := by
  funext q
  by_cases hq : q = k
  · rw [hq, G.ring_self, shift_lt (show k - 1 < r by omega), shift_lt (show k < r by omega),
      shift_lt (show k + 1 < r by omega), shift_lt (show k < r by omega), G.ring_self, G.add,
      sub_add_cancel, add_sub_cancel_right]
  · rw [G.ring_ne hq]
    rcases lt_trichotomy q r with h₁ | h₁ | h₁
    · rw [shift_lt h₁, shift_lt h₁, G.ring_ne (show q + 1 ≠ k + 1 by omega)]
    · rw [h₁, shift_self, shift_self]
    · rw [shift_gt h₁, shift_gt h₁, G.ring_ne (show q ≠ k + 1 by omega)]

theorem ringAt_succ :
    G.ringAt (r + 1) h (r + 1) = G.g (h r) (h (r + 1)) (h (r + 1 + 1)) := by
  rw [G.ring_self, add_sub_cancel_right]

/-! In the plane `r` all profiles have the form `two (shift l h r 0) r u v`. -/

theorem ringAt_shift₁ : G.ringAt (r + 1) (shift l h r x) =
    two (shift l h r 0) r x (G.g x (h (r + 1)) (h (r + 1 + 1))) := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ ?_
  · rw [G.ring_ne h₂, shift_ne h₁ 0]
  · rw [G.ring_ne (show r ≠ r + 1 by omega), shift_self]
  · rw [ringAt_succ, shift_self, shift_gt (show r < r + 1 by omega),
      shift_gt (show r < r + 1 + 1 by omega)]

theorem ringAt_shift₂ : G.ringAt (r + 1) (shift l h (r + 1) x) =
    two (shift l h r 0) r (h (r + 1) + l) (G.g (h (r + 1) + l) x (h (r + 1 + 1))) := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ ?_
  · rw [G.ring_ne h₂, shift_succ h₁ h₂ 0]
  · rw [G.ring_ne (show r ≠ r + 1 by omega), shift_lt (show r < r + 1 by omega)]
  · rw [ringAt_succ, shift_lt (show r < r + 1 by omega), shift_self,
      shift_gt (show r + 1 < r + 1 + 1 by omega)]

theorem ringAt_shift₃ : G.ringAt r (shift l h (r + 1) x) =
    two (shift l h r 0) r (G.g (h r + l) (h (r + 1) + l) x) x := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ ?_
  · rw [G.ring_ne h₁, shift_succ h₁ h₂ 0]
  · rw [G.ring_self, shift_lt (show r - 1 < r + 1 by omega), shift_lt (show r < r + 1 by omega),
      shift_self, sub_add_cancel]
  · rw [G.ring_ne (show r + 1 ≠ r by omega), shift_self]

theorem shift_eq_two : shift l h (r + 1) x = two (shift l h r 0) r (h (r + 1) + l) x :=
  eq_two (fun _ h₁ h₂ ↦ shift_succ h₁ h₂ 0) (shift_lt (by omega)) shift_self

theorem shift_eq_two' : shift l h r x = two (shift l h r 0) r x (h (r + 1)) :=
  eq_two (fun _ h₁ _ ↦ shift_ne h₁ 0) shift_self (shift_gt (by omega))

theorem shift_ringAt₁ : shift l (G.ringAt (r + 1) h) r x =
    two (shift l h r 0) r x (G.g (h r) (h (r + 1)) (h (r + 1 + 1))) := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) shift_self ?_
  · rcases lt_or_gt_of_ne h₁ with hq | hq
    · rw [shift_lt hq, shift_lt hq, G.ring_ne (show q + 1 ≠ r + 1 by omega)]
    · rw [shift_gt hq, shift_gt hq, G.ring_ne h₂]
  · rw [shift_gt (show r < r + 1 by omega), ringAt_succ]

theorem shift_ringAt₂ : shift l (G.ringAt (r + 1) h) (r + 1) x =
    two (shift l h r 0) r (G.g (h r) (h (r + 1)) (h (r + 1 + 1)) + l) x := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ shift_self
  · rcases lt_or_gt_of_ne h₁ with hq | hq
    · rw [shift_lt (show q < r + 1 by omega), shift_lt hq,
        G.ring_ne (show q + 1 ≠ r + 1 by omega)]
    · rw [shift_gt (show r + 1 < q by omega), shift_gt hq, G.ring_ne h₂]
  · rw [shift_lt (show r < r + 1 by omega), ringAt_succ]

end Rings

/-! ### Sums of weights along the shift -/

/-- Weights of steps between profiles for which every plane of two neighbouring places has the right
sign. -/
structure Flow (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) : Prop where
  plane : ∀ p r, Plane fun u v u' v' ↦ F (two p r u v) (two p r u' v')

/-- The sum of the weights while the place `r` moves. -/
def stage (l : ℤ) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ) (r : ℤ) : ℝ :=
  ∑ x ∈ Ico (h r) (h (r + 1) + l), F (shift l h r x) (shift l h r (x + 1))

/-- The weights if a ring at `k` is applied to every profile first. -/
def rung (G : Rule) (k : ℤ) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (p p' : ℤ → ℤ) : ℝ :=
  F (G.ringAt k p) (G.ringAt k p')

/-- The stage `r` with a ring at `k` applied to every profile on the path, minus the stage `r` of
the profile after the ring. -/
def gain (G : Rule) (l : ℤ) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ) (k r : ℤ) : ℝ :=
  stage l (rung G k F) h r - stage l F (G.ringAt k h) r

/-- The last part of the stage `r`: from the height that a ring at `r` gives at the moment when all
places up to `r` are shifted, up to the end of the stage.  It is empty if no place moves whose right
neighbour is not higher. -/
def edge (G : Rule) (l : ℤ) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ) (r : ℤ) : ℝ :=
  ∑ x ∈ Ico (G.g (h r + l) (h (r + 1) + l) (h (r + 1))) (h (r + 1) + l),
    F (shift l h r x) (shift l h r (x + 1))

section Stages

variable (G : Rule) (l : ℤ) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ)

/-- Before the ring nothing is gained. -/
theorem gain_of_lt {k r : ℤ} (hr : r + 1 < k) : gain G l F h k r = 0 := by
  have e : stage l (rung G k F) h r = stage l F (G.ringAt k h) r := by
    rw [stage, stage, G.ring_ne (show r ≠ k by omega), G.ring_ne (show r + 1 ≠ k by omega)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rung, ringAt_shift_of_lt G l h r x hr, ringAt_shift_of_lt G l h r (x + 1) hr]
  rw [gain, e, sub_self]

/-- Behind the ring, the ring at `k` on the path does what the ring at `k + 1` does before it. -/
theorem stage_rung_of_gt {k r : ℤ} (hr : k + 1 < r) :
    stage l (rung G k F) h r = stage l F (G.ringAt (k + 1) h) r := by
  rw [stage, stage, G.ring_ne (show r ≠ k + 1 by omega), G.ring_ne (show r + 1 ≠ k + 1 by omega)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rung, ringAt_shift_of_gt G l h r x hr, ringAt_shift_of_gt G l h r (x + 1) hr]

/-- So behind the rings a sum over neighbouring rings has only two terms. -/
theorem sum_gain {m t r : ℤ} (hmt : m ≤ t) :
    t < r → ∑ k ∈ Ico (m + 1) (t + 1), gain G l F h k r =
      stage l (rung G t F) h r - stage l (rung G m F) h r := by
  induction t, hmt using Int.leInduction with
  | base => exact fun _ ↦ by rw [sum_Ico_self, sub_self]
  | succ t ht ih =>
    intro hr
    rw [sum_Ico_succ _ (show m + 1 ≤ t + 1 by omega), ih (by omega), gain,
      ← stage_rung_of_gt G l F h hr]
    ring

variable {F l}

/-- **The plane `r`.** -/
theorem stage_le (hF : Flow F) {R : ℤ} (hG : G.Within R) (hl : 0 ≤ l) (hR : R ≤ l + 1) {r : ℤ}
    (h₁ : h r ≤ h (r + 1)) (h₂ : h (r + 1) ≤ h (r + 1 + 1)) :
    stage l F (G.ringAt (r + 1) h) r + stage l F (G.ringAt (r + 1) h) (r + 1) +
        stage l F h (r + 1) + edge G l F h r ≤
      stage l (rung G (r + 1) F) h r + stage l (rung G (r + 1) F) h (r + 1) +
        stage l (rung G r F) h (r + 1) + edge G l F h (r + 1) := by
  have key := (hF.plane (shift l h r 0) r).one_loop hG hl hR h₁ h₂
  have e₁ : stage l F (G.ringAt (r + 1) h) r =
      ∑ x ∈ Ico (h r) (G.g (h r) (h (r + 1)) (h (r + 1 + 1)) + l),
        F (two (shift l h r 0) r x (G.g (h r) (h (r + 1)) (h (r + 1 + 1))))
          (two (shift l h r 0) r (x + 1) (G.g (h r) (h (r + 1)) (h (r + 1 + 1)))) := by
    rw [stage, G.ring_ne (show r ≠ r + 1 by omega), ringAt_succ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_ringAt₁, shift_ringAt₁]
  have e₂ : stage l F (G.ringAt (r + 1) h) (r + 1) =
      ∑ x ∈ Ico (G.g (h r) (h (r + 1)) (h (r + 1 + 1))) (h (r + 1 + 1) + l),
        F (two (shift l h r 0) r (G.g (h r) (h (r + 1)) (h (r + 1 + 1)) + l) x)
          (two (shift l h r 0) r (G.g (h r) (h (r + 1)) (h (r + 1 + 1)) + l) (x + 1)) := by
    rw [stage, ringAt_succ, G.ring_ne (show r + 1 + 1 ≠ r + 1 by omega)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_ringAt₂, shift_ringAt₂]
  have e₃ : stage l F h (r + 1) = ∑ x ∈ Ico (h (r + 1)) (h (r + 1 + 1) + l),
      F (two (shift l h r 0) r (h (r + 1) + l) x)
        (two (shift l h r 0) r (h (r + 1) + l) (x + 1)) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_eq_two l h r x, shift_eq_two l h r (x + 1)]
  have e₄ : stage l (rung G (r + 1) F) h r = ∑ x ∈ Ico (h r) (h (r + 1) + l),
      F (two (shift l h r 0) r x (G.g x (h (r + 1)) (h (r + 1 + 1))))
        (two (shift l h r 0) r (x + 1) (G.g (x + 1) (h (r + 1)) (h (r + 1 + 1)))) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rung, ringAt_shift₁, ringAt_shift₁]
  have e₅ : stage l (rung G (r + 1) F) h (r + 1) =
      ∑ x ∈ Ico (h (r + 1)) (h (r + 1 + 1) + l),
        F (two (shift l h r 0) r (h (r + 1) + l) (G.g (h (r + 1) + l) x (h (r + 1 + 1))))
          (two (shift l h r 0) r (h (r + 1) + l)
            (G.g (h (r + 1) + l) (x + 1) (h (r + 1 + 1)))) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rung, ringAt_shift₂, ringAt_shift₂]
  have e₆ : stage l (rung G r F) h (r + 1) = ∑ x ∈ Ico (h (r + 1)) (h (r + 1 + 1) + l),
      F (two (shift l h r 0) r (G.g (h r + l) (h (r + 1) + l) x) x)
        (two (shift l h r 0) r (G.g (h r + l) (h (r + 1) + l) (x + 1)) (x + 1)) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rung, ringAt_shift₃, ringAt_shift₃]
  have e₇ : edge G l F h r =
      ∑ x ∈ Ico (G.g (h r + l) (h (r + 1) + l) (h (r + 1))) (h (r + 1) + l),
        F (two (shift l h r 0) r x (h (r + 1))) (two (shift l h r 0) r (x + 1) (h (r + 1))) := by
    rw [edge]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← shift_eq_two' l h r x, ← shift_eq_two' l h r (x + 1)]
  have e₈ : edge G l F h (r + 1) =
      ∑ x ∈ Ico (G.g (h (r + 1) + l) (h (r + 1 + 1) + l) (h (r + 1 + 1))) (h (r + 1 + 1) + l),
        F (two (shift l h r 0) r (h (r + 1) + l) x)
          (two (shift l h r 0) r (h (r + 1) + l) (x + 1)) := by
    rw [edge]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_eq_two l h r x, shift_eq_two l h r (x + 1)]
  rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈]
  exact key

variable {h}

/-- **The lemma on loops with both ends.**  One ring at each place `k` with `m < k ≤ t`, and the
stages `m ≤ r ≤ t`.  The first sum is what a ring at `m` would change; the two edges are what is
open at the left and at the right end. -/
theorem loops_ends (hF : Flow F) {R : ℤ} (hG : G.Within R) (hl : 0 ≤ l) (hR : R ≤ l + 1)
    (hh : Monotone h) {m t : ℤ} (hmt : m ≤ t) :
    ∑ r ∈ Ico (m + 1) (t + 1), (stage l F h r - stage l (rung G m F) h r) + edge G l F h m ≤
      ∑ k ∈ Ico (m + 1) (t + 1), ∑ r ∈ Ico m (t + 1), gain G l F h k r + edge G l F h t := by
  induction t, hmt using Int.leInduction with
  | base => rw [sum_Ico_self, sum_Ico_self]
  | succ t ht ih =>
    have e₁ : ∑ k ∈ Ico (m + 1) (t + 1), ∑ r ∈ Ico m (t + 1 + 1), gain G l F h k r =
        ∑ k ∈ Ico (m + 1) (t + 1), ∑ r ∈ Ico m (t + 1), gain G l F h k r +
          (stage l (rung G t F) h (t + 1) - stage l (rung G m F) h (t + 1)) := by
      rw [← sum_gain G l F h ht (show t < t + 1 by omega), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ sum_Ico_succ _ (by omega)
    have e₂ : ∑ r ∈ Ico m t, gain G l F h (t + 1) r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ gain_of_lt G l F h (by
        have := (Finset.mem_Ico.1 hr).2
        omega)
    have e₃ : ∑ r ∈ Ico m (t + 1 + 1), gain G l F h (t + 1) r =
        gain G l F h (t + 1) t + gain G l F h (t + 1) (t + 1) := by
      rw [sum_Ico_succ _ (show m ≤ t + 1 by omega), sum_Ico_succ _ ht, e₂, zero_add]
    have e₄ := stage_le G h hF hG hl hR (hh (show t ≤ t + 1 by omega))
      (hh (show t + 1 ≤ t + 1 + 1 by omega))
    have e₅ : gain G l F h (t + 1) t =
      stage l (rung G (t + 1) F) h t - stage l F (G.ringAt (t + 1) h) t := rfl
    have e₆ : gain G l F h (t + 1) (t + 1) =
      stage l (rung G (t + 1) F) h (t + 1) - stage l F (G.ringAt (t + 1) h) (t + 1) := rfl
    rw [sum_Ico_succ _ (show m + 1 ≤ t + 1 by omega), sum_Ico_succ _ (show m + 1 ≤ t + 1 by omega),
      e₁, e₃, e₅, e₆]
    linarith

end Stages

/-! ### The weights that are used -/

/-- The weight of a step after the later rings `L`. -/
def weightAfter (L : List (Rule × ℤ)) (ψ : ℤ → ℝ) (i j : ℤ) (p p' : ℤ → ℤ) : ℝ :=
  weight ψ i j (rings L p) (rings L p')

theorem flow_weightAfter (L : List (Rule × ℤ)) {ψ : ℤ → ℝ} (hψ : Monotone ψ) {i j : ℤ}
    (hij : i < j) : Flow (weightAfter L ψ i j) where
  plane p r :=
    { same := fun _ _ ↦ weight_of_eq rfl
      curl := fun u v ↦ (Square.rings L (square_two p r u v)).curl hψ hij
      diag := fun u v ↦ (Square.rings L (square_two p r u v)).diag hψ }

/-- The integral along the shift of `h`, while the places `r` with `m ≤ r ≤ n` move: the sum of
`(Q p' j - Q p j) * ψ (Q p j - Q p i)` over the steps from `p` to `p'`, where `Q` is what the rings
`L` make of a profile. -/
def along (l : ℤ) (L : List (Rule × ℤ)) (ψ : ℤ → ℝ) (i j m n : ℤ) (h : ℤ → ℤ) : ℝ :=
  ∑ r ∈ Icc m n, stage l (weightAfter L ψ i j) h r

/-- After the rings `L` the height at `i` depends only on the heights between `m` and `n`. -/
def Sees (L : List (Rule × ℤ)) (m n i : ℤ) : Prop :=
  ∀ p p' : ℤ → ℤ, (∀ q, m < q → q < n → p q = p' q) → rings L p i = rings L p' i

/-- Such places exist: every ring of the list takes one more place on each side. -/
theorem sees_of_length {L : List (Rule × ℤ)} {m n i : ℤ} (hm : m + L.length < i)
    (hn : i + L.length < n) : Sees L m n i :=
  fun _ _ h ↦ rings_congr L fun q h₁ h₂ ↦ h q (by omega) (by omega)

/-- **The lemma on loops.**  One ring lowers the integral along the shift, on the sum over all
places where it can happen.  On the left the ring at `k` comes before the shift, on the right it
comes after it, as the first one of the later rings. -/
theorem sum_along_ringAt_le {G : Rule} {R l : ℤ} (hG : G.Within R) (hR : R ≤ l + 1)
    (L : List (Rule × ℤ)) {ψ : ℤ → ℝ} (hψ : Monotone ψ) {i j : ℤ} (hij : i < j) {h : ℤ → ℤ}
    (hh : Monotone h) {m n : ℤ} (hi : Sees L m n i) (hj : Sees L m n j) :
    ∑ k ∈ Ioc m n, along l L ψ i j m n (G.ringAt k h) ≤
      ∑ k ∈ Ioc m n, along l ((G, k) :: L) ψ i j m n h := by
  rcases le_or_gt n m with hnm | hmn
  · rw [Finset.Ioc_eq_empty (not_lt.2 hnm), Finset.sum_empty, Finset.sum_empty]
  rcases lt_or_ge l 0 with hl | hl
  · -- then `R ≤ 0`, and the ring changes nothing
    have g : ∀ a b c, G.g a b c = b := fun a b c ↦ by
      have h₁ := hG.le_add a b c
      have h₂ := hG.sub_le a b c
      omega
    have e : ∀ (k : ℤ) (p : ℤ → ℤ), G.ringAt k p = p := fun k p ↦ funext fun q ↦ by
      by_cases hq : q = k
      · rw [hq, G.ring_self, g]
      · exact G.ring_ne hq p
    have e' : ∀ k : ℤ, weightAfter ((G, k) :: L) ψ i j = weightAfter L ψ i j := fun k ↦ by
      funext p p'
      change weight ψ i j (rings L (G.ringAt k p)) (rings L (G.ringAt k p')) =
        weight ψ i j (rings L p) (rings L p')
      rw [e, e]
    refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [e, along, along, e']
  -- a step at a place that is not seen has no weight
  have zero : ∀ p p' : ℤ → ℤ, (∀ q, m < q → q < n → p q = p' q) → weightAfter L ψ i j p p' = 0 :=
    fun p p' hp ↦ weight_of_eq (hj p p' hp).symm
  have e₁ : edge G l (weightAfter L ψ i j) h m = 0 :=
    Finset.sum_eq_zero fun x _ ↦ zero _ _ fun q hq _ ↦ shift_ne (show q ≠ m by omega) _
  have e₂ : edge G l (weightAfter L ψ i j) h n = 0 :=
    Finset.sum_eq_zero fun x _ ↦ zero _ _ fun q _ hq ↦ shift_ne (show q ≠ n by omega) _
  -- a ring at `m` is not seen
  have e₃ : ∑ r ∈ Ico (m + 1) (n + 1), (stage l (weightAfter L ψ i j) h r -
      stage l (rung G m (weightAfter L ψ i j)) h r) = 0 := by
    have ring_m : ∀ p : ℤ → ℤ, ∀ q, m < q → q < n → G.ringAt m p q = p q :=
      fun p q hq _ ↦ G.ring_ne (show q ≠ m by omega) p
    have e : rung G m (weightAfter L ψ i j) = weightAfter L ψ i j := by
      funext p p'
      rw [rung, weightAfter, weightAfter, weight, weight, hi _ _ (ring_m p), hj _ _ (ring_m p),
        hj _ _ (ring_m p')]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [e, sub_self]
  have key := loops_ends G (flow_weightAfter L hψ hij) hG hl hR hh hmn.le
  have i₁ : Ico (m + 1) (n + 1) = Ioc m n := by
    ext x
    rw [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have i₂ : Ico m (n + 1) = Icc m n := by
    ext x
    rw [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [e₁, e₂, e₃, i₁, i₂, zero_add, add_zero] at key
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  refine key.trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
  rw [along, along, ← Finset.sum_sub_distrib]
  rfl

/-- The same with explicit ends, for every list of later rings. -/
theorem sum_along_ringAt_le_of_length {G : Rule} {R l : ℤ} (hG : G.Within R)
    (hR : R ≤ l + 1) (L : List (Rule × ℤ)) {ψ : ℤ → ℝ} (hψ : Monotone ψ) {i j : ℤ} (hij : i < j)
    {h : ℤ → ℤ} (hh : Monotone h) {m n : ℤ} (hm : m + L.length < i) (hn : j + L.length < n) :
    ∑ k ∈ Ioc m n, along l L ψ i j m n (G.ringAt k h) ≤
      ∑ k ∈ Ioc m n, along l ((G, k) :: L) ψ i j m n h :=
  sum_along_ringAt_le hG hR L hψ hij hh (sees_of_length hm (by omega))
    (sees_of_length (by omega) hn)

end GroupApproximation.NeighbourRules
