import GroupApproximation.KExclusion.Both.Down
import Mathlib.Tactic.Linarith

/-!
# Rings down lower the integral along the shift, up to a term at each end

This is the counterpart of `loops` in `KExclusion/Numbers/Loops` for rings that lower a height.  The
path is the same: place after place from the left, the height at `r` goes up from `h r` to
`h (r + 1) + 1`.  `gainDown k r` compares the stage `r` with a ring down at `k` on every profile of
the path and the stage `r` of the profile after this ring.

*The additional term.*  Take the profile on the path at the moment when the place `r` has just
moved, and let a ring down come at `r`.  `held r` is the weight of the step from the profile after
this ring back to the one before it.  For rings up it is zero, because at this moment the right
neighbour of `r` is not higher.  A ring down may lower the place `r`, and then the plane `r` alone
has no sign: it has one with `held r` on the one side and `held (r + 1)` on the other
(`plane_le`).  Summed over the planes these terms cancel, except the one at the left end, which
helps, and the one at the right end, `held (n - 1)`, which is needed: without it the inequality
is false for some profiles (`loops_down`).

*Credit.*  As in `KExclusion/Numbers/Loops`: the way of one place after the other and the sign in a
plane are the proof of Lemma 3.1 in *Strong KPZ universality for last-passage percolation*, version
of 16 December 2026, repository `nitromannitol/KPZ-universality`: an AI-generated text, unverified
by its own words, produced with agents run by A. Bou-Rabee, Z. Yang and L. Zhang.
-/

set_option autoImplicit false

open Finset (Ico)

namespace GroupApproximation.KExclusion.Both

open Numbers

/-! ### One plane -/

section Plane

variable {f : ℤ → ℤ → ℤ → ℤ → ℝ} {a b c : ℤ}

/-- The second place moves along a vertical line, and `held` closes the gap at its end. -/
theorem plane_side (P : Plane f) (G : Rule) (hbc : b ≤ c) :
    ∑ x ∈ Ico b (c + 1), f (b + 1) x (b + 1) (x + 1) =
      ∑ x ∈ Ico b (c + 1), f (b + 1) (low G (b + 1) x c) (b + 1) (low G (b + 1) (x + 1) c) +
        f (b + 1) (low G (b + 1) (c + 1) c) (b + 1) (c + 1) := by
  have k₀ : ∀ x, low G (b + 1) x c ≤ low G (b + 1) (x + 1) c := fun x ↦
    low_mono G le_rfl (by omega) le_rfl
  have k₁ : ∀ x, low G (b + 1) (x + 1) c ≤ low G (b + 1) x c + 1 := fun x ↦ by
    rw [← low_add]
    exact low_mono G (by omega) le_rfl (by omega)
  have hs : ∑ x ∈ Ico b (c + 1),
      f (b + 1) (low G (b + 1) x c) (b + 1) (low G (b + 1) (x + 1) c) =
        ∑ v ∈ Ico (low G (b + 1) b c) (low G (b + 1) (c + 1) c), f (b + 1) v (b + 1) (v + 1) :=
    (P.along (φ := fun x ↦ low G (b + 1) x c) k₀ k₁ (b + 1) (show b ≤ c + 1 by omega)).2
  rw [low_stop G (show b ≤ b + 1 by omega)] at hs
  have z₀ := le_low G (b + 1) (c + 1) c
  have z₁ := low_le G (b + 1) (c + 1) c
  rw [hs]
  rcases (show low G (b + 1) (c + 1) c = c ∨ low G (b + 1) (c + 1) c = c + 1 by omega)
    with hz | hz
  · rw [hz, sum_Ico_succ _ hbc]
  · rw [hz, P.same, add_zero]

/-- The case that the ring does not lower the second place: a column of unit squares is left. -/
theorem plane_stay (P : Plane f) (G : Rule) (hbc : b ≤ c) (hy : low G a b c = b) :
    ∑ x ∈ Ico a (b + 1), f x b (x + 1) b + ∑ x ∈ Ico b (c + 1), f (b + 1) x (b + 1) (x + 1) +
        f (low G (a + 1) (b + 1) b) b (b + 1) b ≤
      ∑ x ∈ Ico a (b + 1), f x (low G x b c) (x + 1) (low G (x + 1) b c) +
        ∑ x ∈ Ico b (c + 1),
          f (low G (a + 1) (b + 1) x) x (low G (a + 1) (b + 1) (x + 1)) (x + 1) := by
  have key : ∀ x, a ≤ x → low G x b c = b := fun x hx ↦ by
    have l₁ := low_le G x b c
    have l₂ : low G a b c ≤ low G x b c := low_mono G hx le_rfl le_rfl
    omega
  have h₁ : ∑ x ∈ Ico a (b + 1), f x (low G x b c) (x + 1) (low G (x + 1) b c) =
      ∑ x ∈ Ico a (b + 1), f x b (x + 1) b := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := (Finset.mem_Ico.1 hx).1
    rw [key x hx', key (x + 1) (by omega)]
  have hc : low G (a + 1) (b + 1) (c + 1) = b + 1 := by rw [low_add, hy]
  have m₀ : ∀ v, b ≤ low G (a + 1) (b + 1) v := fun v ↦ by
    have := le_low G (a + 1) (b + 1) v
    omega
  have m₁ : ∀ v, low G (a + 1) (b + 1) v ≤ b + 1 := fun v ↦ low_le G _ _ v
  have m₂ : ∀ v, low G (a + 1) (b + 1) v ≤ low G (a + 1) (b + 1) (v + 1) := fun v ↦
    low_mono G le_rfl le_rfl (by omega)
  rw [h₁]
  rcases (show low G (a + 1) (b + 1) b = b ∨ low G (a + 1) (b + 1) b = b + 1 by
    have := m₀ b
    have := m₁ b
    omega) with hu | hu
  · have h₂ : f b b (b + 1) b + ∑ v ∈ Ico b (c + 1), f (b + 1) v (b + 1) (v + 1) ≤
        ∑ v ∈ Ico b (c + 1),
            f (low G (a + 1) (b + 1) v) v (low G (a + 1) (b + 1) (v + 1)) (v + 1) +
          (if low G (a + 1) (b + 1) (c + 1) = b then f b (c + 1) (b + 1) (c + 1) else 0) :=
      P.col (φ := fun v ↦ low G (a + 1) (b + 1) v) m₀ m₁ m₂ hu (show b ≤ c + 1 by omega)
    rw [if_neg (show low G (a + 1) (b + 1) (c + 1) ≠ b by omega), add_zero] at h₂
    rw [hu]
    linarith
  · have key' : ∀ x, b ≤ x → low G (a + 1) (b + 1) x = b + 1 := fun x hx ↦ by
      have l₁ := m₁ x
      have l₂ : low G (a + 1) (b + 1) b ≤ low G (a + 1) (b + 1) x := low_mono G le_rfl le_rfl hx
      omega
    have h₂ : ∑ x ∈ Ico b (c + 1),
        f (low G (a + 1) (b + 1) x) x (low G (a + 1) (b + 1) (x + 1)) (x + 1) =
          ∑ x ∈ Ico b (c + 1), f (b + 1) x (b + 1) (x + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := (Finset.mem_Ico.1 hx).1
      rw [key' x hx', key' (x + 1) (by omega)]
    rw [h₂, hu, P.same, add_zero]

/-- The case that the ring lowers the second place, from `d + 1` to `d`: a row of unit squares is
left. -/
theorem plane_fall (P : Plane f) (G : Rule) {d : ℤ} (had : a ≤ d + 1) (hdc : d + 1 ≤ c)
    (hy : low G a (d + 1) c = d) :
    ∑ x ∈ Ico a (d + 1), f x d (x + 1) d + ∑ x ∈ Ico d (c + 1), f (d + 1) x (d + 1) (x + 1) +
        f (low G (a + 1) (d + 1 + 1) (d + 1)) (d + 1) (d + 1 + 1) (d + 1) ≤
      ∑ x ∈ Ico a (d + 1 + 1), f x (low G x (d + 1) c) (x + 1) (low G (x + 1) (d + 1) c) +
        ∑ x ∈ Ico (d + 1) (c + 1),
          f (low G (a + 1) (d + 1 + 1) x) x (low G (a + 1) (d + 1 + 1) (x + 1)) (x + 1) := by
  have key : ∀ x, x ≤ c + 1 → low G (a + 1) (d + 1 + 1) x = d + 1 := fun x hx ↦ by
    have l₁ := le_low G (a + 1) (d + 1 + 1) x
    have l₂ : low G (a + 1) (d + 1 + 1) x ≤ low G a (d + 1) c + 1 := by
      rw [← low_add]
      exact low_mono G le_rfl le_rfl hx
    omega
  have h₁ : ∑ x ∈ Ico (d + 1) (c + 1),
      f (low G (a + 1) (d + 1 + 1) x) x (low G (a + 1) (d + 1 + 1) (x + 1)) (x + 1) =
        ∑ x ∈ Ico (d + 1) (c + 1), f (d + 1) x (d + 1) (x + 1) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := (Finset.mem_Ico.1 hx).2
    rw [key x (by omega), key (x + 1) (by omega)]
  have m₀ : ∀ x, d ≤ low G x (d + 1) c := fun x ↦ by
    have := le_low G x (d + 1) c
    omega
  have s₁ : low G (d + 1) (d + 1) c = d + 1 := low_stop G le_rfl
  have s₂ : low G (d + 1 + 1) (d + 1) c = d + 1 := low_stop G (by omega)
  have h₂ : ∑ x ∈ Ico a (d + 1), f x d (x + 1) d +
        (if low G (d + 1) (d + 1) c = d then 0 else f (d + 1) d (d + 1) (d + 1)) ≤
      ∑ x ∈ Ico a (d + 1), f x (low G x (d + 1) c) (x + 1) (low G (x + 1) (d + 1) c) :=
    P.row (φ := fun x ↦ low G x (d + 1) c) m₀ (fun x ↦ low_le G x (d + 1) c)
      (fun x ↦ low_mono G (show x ≤ x + 1 by omega) le_rfl le_rfl) hy had
  rw [if_neg (show low G (d + 1) (d + 1) c ≠ d by omega)] at h₂
  rw [h₁, key (d + 1) (by omega), sum_Ico_succ _ had, s₁, s₂,
    sum_Ico_bot _ (show d < c + 1 by omega)]
  linarith

/-- **What is left over in one plane has a sign, for a ring down.**  The heights at three
neighbouring places are `a`, `b`, `c`.  The sums are those of `Plane.le`; the last term on each side
is the weight of the step that a ring down takes back at the end of a stage. -/
theorem plane_le (P : Plane f) (G : Rule) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ x ∈ Ico a (low G a b c + 1), f x (low G a b c) (x + 1) (low G a b c) +
        ∑ x ∈ Ico (low G a b c) (c + 1), f (low G a b c + 1) x (low G a b c + 1) (x + 1) +
        ∑ x ∈ Ico b (c + 1), f (b + 1) x (b + 1) (x + 1) +
        f (low G (a + 1) (b + 1) b) b (b + 1) b ≤
      ∑ x ∈ Ico a (b + 1), f x (low G x b c) (x + 1) (low G (x + 1) b c) +
        ∑ x ∈ Ico b (c + 1), f (b + 1) (low G (b + 1) x c) (b + 1) (low G (b + 1) (x + 1) c) +
        ∑ x ∈ Ico b (c + 1),
          f (low G (a + 1) (b + 1) x) x (low G (a + 1) (b + 1) (x + 1)) (x + 1) +
        f (b + 1) (low G (b + 1) (c + 1) c) (b + 1) (c + 1) := by
  have h₁ := plane_side P G hbc
  have y₀ := le_low G a b c
  have y₁ := low_le G a b c
  rcases (show low G a b c = b ∨ low G a b c + 1 = b by omega) with hy | hy
  · have h₂ := plane_stay P G hbc hy
    rw [hy]
    linarith
  · obtain ⟨d, hd⟩ : ∃ d : ℤ, d = low G a b c := ⟨_, rfl⟩
    rw [← hd] at hy
    subst hy
    have h₂ := plane_fall P G hab hbc hd.symm
    rw [← hd]
    linarith

end Plane

/-! ### Rings down and the shift -/

section Rings

variable (G : Rule) (h : ℤ → ℤ) (r x : ℤ)

/-- A ring that comes much later than the moving place: ring and shift commute. -/
theorem down_shift_of_lt {k : ℤ} (hr : r + 1 < k) :
    down G k (shift h r x) = shift (down G k h) r x := by
  funext q
  by_cases hq : q = k
  · rw [hq, down_self, shift_gt (show r < k - 1 by omega), shift_gt (show r < k by omega),
      shift_gt (show r < k + 1 by omega), shift_gt (show r < k by omega), down_self]
  · rw [down_ne G hq]
    rcases lt_trichotomy q r with h₁ | h₁ | h₁
    · rw [shift_lt h₁, shift_lt h₁, down_ne G (show q + 1 ≠ k by omega)]
    · rw [h₁, shift_self, shift_self]
    · rw [shift_gt h₁, shift_gt h₁, down_ne G hq]

/-- A ring at `k` on the shifted part is a ring at `k + 1` before the shift. -/
theorem down_shift_of_gt {k : ℤ} (hr : k + 1 < r) :
    down G k (shift h r x) = shift (down G (k + 1) h) r x := by
  funext q
  by_cases hq : q = k
  · rw [hq, down_self, shift_lt (show k - 1 < r by omega), shift_lt (show k < r by omega),
      shift_lt (show k + 1 < r by omega), shift_lt (show k < r by omega), down_self, low_add,
      sub_add_cancel, add_sub_cancel_right]
  · rw [down_ne G hq]
    rcases lt_trichotomy q r with h₁ | h₁ | h₁
    · rw [shift_lt h₁, shift_lt h₁, down_ne G (show q + 1 ≠ k + 1 by omega)]
    · rw [h₁, shift_self, shift_self]
    · rw [shift_gt h₁, shift_gt h₁, down_ne G (show q ≠ k + 1 by omega)]

theorem down_succ : down G (r + 1) h (r + 1) = low G (h r) (h (r + 1)) (h (r + 1 + 1)) := by
  rw [down_self, add_sub_cancel_right]

/-! In the plane `r` all profiles have the form `two (shift h r 0) r u v`. -/

theorem down_shift₁ : down G (r + 1) (shift h r x) =
    two (shift h r 0) r x (low G x (h (r + 1)) (h (r + 1 + 1))) := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ ?_
  · rw [down_ne G h₂, shift_ne h₁ 0]
  · rw [down_ne G (show r ≠ r + 1 by omega), shift_self]
  · rw [down_succ, shift_self, shift_gt (show r < r + 1 by omega),
      shift_gt (show r < r + 1 + 1 by omega)]

theorem down_shift₂ : down G (r + 1) (shift h (r + 1) x) =
    two (shift h r 0) r (h (r + 1) + 1) (low G (h (r + 1) + 1) x (h (r + 1 + 1))) := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ ?_
  · rw [down_ne G h₂, shift_succ h₁ h₂ 0]
  · rw [down_ne G (show r ≠ r + 1 by omega), shift_lt (show r < r + 1 by omega)]
  · rw [down_succ, shift_lt (show r < r + 1 by omega), shift_self,
      shift_gt (show r + 1 < r + 1 + 1 by omega)]

theorem down_shift₃ : down G r (shift h (r + 1) x) =
    two (shift h r 0) r (low G (h r + 1) (h (r + 1) + 1) x) x := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ ?_
  · rw [down_ne G h₁, shift_succ h₁ h₂ 0]
  · rw [down_self, shift_lt (show r - 1 < r + 1 by omega), shift_lt (show r < r + 1 by omega),
      shift_self, sub_add_cancel]
  · rw [down_ne G (show r + 1 ≠ r by omega), shift_self]

theorem shift_down₁ : shift (down G (r + 1) h) r x =
    two (shift h r 0) r x (low G (h r) (h (r + 1)) (h (r + 1 + 1))) := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) shift_self ?_
  · rcases lt_or_gt_of_ne h₁ with hq | hq
    · rw [shift_lt hq, shift_lt hq, down_ne G (show q + 1 ≠ r + 1 by omega)]
    · rw [shift_gt hq, shift_gt hq, down_ne G h₂]
  · rw [shift_gt (show r < r + 1 by omega), down_succ]

theorem shift_down₂ : shift (down G (r + 1) h) (r + 1) x =
    two (shift h r 0) r (low G (h r) (h (r + 1)) (h (r + 1 + 1)) + 1) x := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ shift_self
  · rcases lt_or_gt_of_ne h₁ with hq | hq
    · rw [shift_lt (show q < r + 1 by omega), shift_lt hq,
        down_ne G (show q + 1 ≠ r + 1 by omega)]
    · rw [shift_gt (show r + 1 < q by omega), shift_gt hq, down_ne G h₂]
  · rw [shift_lt (show r < r + 1 by omega), down_succ]

end Rings

/-! ### Sums of weights along the shift -/

/-- The weights if a ring down at `k` is applied to every profile first. -/
def rungDown (G : Rule) (k : ℤ) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (p p' : ℤ → ℤ) : ℝ :=
  F (down G k p) (down G k p')

/-- The stage `r` with a ring down at `k` applied to every profile on the path, minus the stage `r`
of the profile after the ring. -/
def gainDown (G : Rule) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ) (k r : ℤ) : ℝ :=
  stage (rungDown G k F) h r - stage F (down G k h) r

/-- The weight of the step that a ring down at `r` takes back, at the moment when the place `r` has
just moved. -/
def held (G : Rule) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ) (r : ℤ) : ℝ :=
  F (down G r (shift h (r + 1) (h (r + 1)))) (shift h (r + 1) (h (r + 1)))

section Stages

variable (G : Rule) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ)

/-- Before the ring nothing is gained. -/
theorem gainDown_of_lt {k r : ℤ} (hr : r + 1 < k) : gainDown G F h k r = 0 := by
  have e : stage (rungDown G k F) h r = stage F (down G k h) r := by
    rw [stage, stage, down_ne G (show r ≠ k by omega), down_ne G (show r + 1 ≠ k by omega)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rungDown, down_shift_of_lt G h r x hr, down_shift_of_lt G h r (x + 1) hr]
  rw [gainDown, e, sub_self]

/-- Behind the ring, the ring at `k` on the path does what the ring at `k + 1` does before it. -/
theorem stage_rungDown_of_gt {k r : ℤ} (hr : k + 1 < r) :
    stage (rungDown G k F) h r = stage F (down G (k + 1) h) r := by
  rw [stage, stage, down_ne G (show r ≠ k + 1 by omega), down_ne G (show r + 1 ≠ k + 1 by omega)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rungDown, down_shift_of_gt G h r x hr, down_shift_of_gt G h r (x + 1) hr]

/-- So behind the rings a sum over neighbouring rings has only two terms. -/
theorem sum_gainDown {m l r : ℤ} (hml : m ≤ l) :
    l < r → ∑ k ∈ Ico (m + 1) (l + 1), gainDown G F h k r =
      stage (rungDown G l F) h r - stage (rungDown G m F) h r := by
  induction l, hml using Int.leInduction with
  | base => exact fun _ ↦ by rw [sum_Ico_self, sub_self]
  | succ l hl ih =>
    intro hr
    rw [sum_Ico_succ _ (show m + 1 ≤ l + 1 by omega), ih (by omega), gainDown,
      ← stage_rungDown_of_gt G F h hr]
    ring

/-- The term `held r`, read in the plane `r`. -/
theorem held_eq (r : ℤ) : held G F h r =
    F (two (shift h r 0) r (low G (h r + 1) (h (r + 1) + 1) (h (r + 1))) (h (r + 1)))
      (two (shift h r 0) r (h (r + 1) + 1) (h (r + 1))) := by
  rw [held, down_shift₃, shift_eq_two h r (h (r + 1))]

/-- The term `held (r + 1)`, read in the plane `r`. -/
theorem held_succ_eq (r : ℤ) : held G F h (r + 1) =
    F (two (shift h r 0) r (h (r + 1) + 1)
        (low G (h (r + 1) + 1) (h (r + 1 + 1) + 1) (h (r + 1 + 1))))
      (two (shift h r 0) r (h (r + 1) + 1) (h (r + 1 + 1) + 1)) := by
  rw [held, ← shift_next h (r + 1), down_shift₂, shift_eq_two h r (h (r + 1 + 1) + 1)]

variable {F}

/-- **The plane `r`.** -/
theorem stage_down_le (hF : Flow F) {r : ℤ} (h₁ : h r ≤ h (r + 1))
    (h₂ : h (r + 1) ≤ h (r + 1 + 1)) :
    stage F (down G (r + 1) h) r + stage F (down G (r + 1) h) (r + 1) + stage F h (r + 1) +
        held G F h r ≤
      stage (rungDown G (r + 1) F) h r + stage (rungDown G (r + 1) F) h (r + 1) +
        stage (rungDown G r F) h (r + 1) + held G F h (r + 1) := by
  have key := plane_le (hF.plane (shift h r 0) r) G h₁ h₂
  have e₁ : stage F (down G (r + 1) h) r =
      ∑ x ∈ Ico (h r) (low G (h r) (h (r + 1)) (h (r + 1 + 1)) + 1),
        F (two (shift h r 0) r x (low G (h r) (h (r + 1)) (h (r + 1 + 1))))
          (two (shift h r 0) r (x + 1) (low G (h r) (h (r + 1)) (h (r + 1 + 1)))) := by
    rw [stage, down_ne G (show r ≠ r + 1 by omega), down_succ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_down₁, shift_down₁]
  have e₂ : stage F (down G (r + 1) h) (r + 1) =
      ∑ x ∈ Ico (low G (h r) (h (r + 1)) (h (r + 1 + 1))) (h (r + 1 + 1) + 1),
        F (two (shift h r 0) r (low G (h r) (h (r + 1)) (h (r + 1 + 1)) + 1) x)
          (two (shift h r 0) r (low G (h r) (h (r + 1)) (h (r + 1 + 1)) + 1) (x + 1)) := by
    rw [stage, down_succ, down_ne G (show r + 1 + 1 ≠ r + 1 by omega)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_down₂, shift_down₂]
  have e₃ : stage F h (r + 1) = ∑ x ∈ Ico (h (r + 1)) (h (r + 1 + 1) + 1),
      F (two (shift h r 0) r (h (r + 1) + 1) x)
        (two (shift h r 0) r (h (r + 1) + 1) (x + 1)) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_eq_two h r x, shift_eq_two h r (x + 1)]
  have e₄ : stage (rungDown G (r + 1) F) h r = ∑ x ∈ Ico (h r) (h (r + 1) + 1),
      F (two (shift h r 0) r x (low G x (h (r + 1)) (h (r + 1 + 1))))
        (two (shift h r 0) r (x + 1) (low G (x + 1) (h (r + 1)) (h (r + 1 + 1)))) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rungDown, down_shift₁, down_shift₁]
  have e₅ : stage (rungDown G (r + 1) F) h (r + 1) =
      ∑ x ∈ Ico (h (r + 1)) (h (r + 1 + 1) + 1),
        F (two (shift h r 0) r (h (r + 1) + 1) (low G (h (r + 1) + 1) x (h (r + 1 + 1))))
          (two (shift h r 0) r (h (r + 1) + 1)
            (low G (h (r + 1) + 1) (x + 1) (h (r + 1 + 1)))) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rungDown, down_shift₂, down_shift₂]
  have e₆ : stage (rungDown G r F) h (r + 1) = ∑ x ∈ Ico (h (r + 1)) (h (r + 1 + 1) + 1),
      F (two (shift h r 0) r (low G (h r + 1) (h (r + 1) + 1) x) x)
        (two (shift h r 0) r (low G (h r + 1) (h (r + 1) + 1) (x + 1)) (x + 1)) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rungDown, down_shift₃, down_shift₃]
  rw [e₁, e₂, e₃, e₄, e₅, e₆, held_eq G F h r, held_succ_eq G F h r]
  exact key

variable {h}

/-- `loops_down`, with the right end written as `t + 1`. -/
theorem loops_down_succ (hF : Flow F) (hh : Monotone h) {m t : ℤ} (hmt : m ≤ t) :
    ∑ r ∈ Ico (m + 1) (t + 1), (stage F h r - stage (rungDown G m F) h r) + held G F h m ≤
      ∑ k ∈ Ico (m + 1) (t + 1), ∑ r ∈ Ico m (t + 1), gainDown G F h k r + held G F h t := by
  induction t, hmt using Int.leInduction with
  | base => rw [sum_Ico_self, sum_Ico_self]
  | succ t ht ih =>
    have e₁ : ∑ k ∈ Ico (m + 1) (t + 1), ∑ r ∈ Ico m (t + 1 + 1), gainDown G F h k r =
        ∑ k ∈ Ico (m + 1) (t + 1), ∑ r ∈ Ico m (t + 1), gainDown G F h k r +
          (stage (rungDown G t F) h (t + 1) - stage (rungDown G m F) h (t + 1)) := by
      rw [← sum_gainDown G F h ht (show t < t + 1 by omega), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ sum_Ico_succ _ (by omega)
    have e₂ : ∑ r ∈ Ico m t, gainDown G F h (t + 1) r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ gainDown_of_lt G F h (by
        have := (Finset.mem_Ico.1 hr).2
        omega)
    have e₃ : ∑ r ∈ Ico m (t + 1 + 1), gainDown G F h (t + 1) r =
        gainDown G F h (t + 1) t + gainDown G F h (t + 1) (t + 1) := by
      rw [sum_Ico_succ _ (show m ≤ t + 1 by omega), sum_Ico_succ _ ht, e₂, zero_add]
    have e₄ := stage_down_le G h hF (hh (show t ≤ t + 1 by omega))
      (hh (show t + 1 ≤ t + 1 + 1 by omega))
    have e₅ : gainDown G F h (t + 1) t =
      stage (rungDown G (t + 1) F) h t - stage F (down G (t + 1) h) t := rfl
    have e₆ : gainDown G F h (t + 1) (t + 1) =
      stage (rungDown G (t + 1) F) h (t + 1) - stage F (down G (t + 1) h) (t + 1) := rfl
    rw [sum_Ico_succ _ (show m + 1 ≤ t + 1 by omega), sum_Ico_succ _ (show m + 1 ≤ t + 1 by omega),
      e₁, e₃, e₅, e₆]
    linarith

/-- **Rings down lower the integral along the shift, up to a term at each end.**  One ring down at
each place `k` with `m < k < n`, the stages `m ≤ r < n`.  As in `Numbers.loops`, with two more
terms.  The one at the left end, `held m`, helps if the weights are not negative.  The one at the
right end, `held (n - 1)`, can't be left out; it is zero if a ring at `n - 1` is not felt. -/
theorem loops_down (hF : Flow F) (hh : Monotone h) {m n : ℤ} (hmn : m < n) :
    ∑ r ∈ Ico (m + 1) n, (stage F h r - stage (rungDown G m F) h r) + held G F h m ≤
      ∑ k ∈ Ico (m + 1) n, ∑ r ∈ Ico m n, gainDown G F h k r + held G F h (n - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [add_sub_cancel_right]
  exact loops_down_succ G hF hh (by omega)

end Stages

end GroupApproximation.KExclusion.Both
