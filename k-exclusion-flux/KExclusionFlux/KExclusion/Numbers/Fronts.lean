/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Numbers.Loops

/-!
# How far a ring is felt

A change of a profile passes from a place to its right neighbour only when the clock there rings.
So if two profiles agree right of `f`, then after a ring at `k` they agree right of `front k f`,
which is `f + 1` if `k = f + 1`, and `f` otherwise. After the rings of a list they agree right of
`fronts L f` (`Rule.rings_congr`). A front moves by at most one place for each ring of one clock.

This says when the term at the left end in `loops` is zero: if the front that starts at `m` has not
come to `i` (`stage_rung_eq`). Then the rings between `m` and `n` together lower the integral along
the shift (`sum_gain_nonneg`), for a profile `h` that is nondecreasing. The statements on fronts use
nothing about the order of the profiles, and on the way of the shift they are not always ordered.

The same holds to the left (`Rule.rings_congr_left`). That is what is needed at the right end, where
the shift stops before the place `n`.

The argument is the usual one for particle systems with finite range (T. E. Harris 1972).
-/

@[expose] public section

set_option autoImplicit false

open Finset (Ico)

namespace KExclusionFlux.KExclusion.Numbers

/-- Two profiles that agree right of `f` agree right of `front k f` after a ring at `k`. -/
def front (k f : ℤ) : ℤ :=
  if k = f + 1 then k else f

/-- The front after the rings of a list, the first one first. -/
def fronts : List ℤ → ℤ → ℤ
  | [], f => f
  | k :: L, f => fronts L (front k f)

theorem le_front (k f : ℤ) : f ≤ front k f := by
  unfold front
  split_ifs <;> omega

theorem front_le (k f : ℤ) : front k f ≤ f + 1 := by
  unfold front
  split_ifs <;> omega

theorem le_fronts (L : List ℤ) : ∀ f, f ≤ fronts L f := by
  induction L with
  | nil => exact fun _ ↦ le_rfl
  | cons k L ih => exact fun f ↦ (le_front k f).trans (ih (front k f))

theorem Rule.ringAt_congr (G : Rule) {p p' : ℤ → ℤ} {f : ℤ} (h : ∀ q, f < q → p q = p' q)
    (k : ℤ) : ∀ q, front k f < q → G.ringAt k p q = G.ringAt k p' q := by
  intro q hq
  have h₁ := le_front k f
  by_cases hk : q = k
  · have h₂ : k ≠ f + 1 := by
      intro h₃
      rw [front, if_pos h₃] at hq
      omega
    rw [hk, G.ring_self, G.ring_self, h (k - 1) (by omega), h k (by omega), h (k + 1) (by omega)]
  · rw [G.ring_ne hk, G.ring_ne hk]
    exact h q (by omega)

/-- **A change is felt only behind the front.** -/
theorem Rule.rings_congr (G : Rule) (L : List ℤ) :
    ∀ {p p' : ℤ → ℤ} {f : ℤ}, (∀ q, f < q → p q = p' q) →
      ∀ q, fronts L f < q → G.rings L p q = G.rings L p' q := by
  induction L with
  | nil => exact fun h ↦ h
  | cons k L ih => exact fun h ↦ ih (G.ringAt_congr h k)

/-! ### The same to the left -/

/-- Two profiles that agree left of `f` agree left of `back k f` after a ring at `k`. -/
def back (k f : ℤ) : ℤ :=
  if k = f - 1 then k else f

/-- The front to the left after the rings of a list, the first one first. -/
def backs : List ℤ → ℤ → ℤ
  | [], f => f
  | k :: L, f => backs L (back k f)

theorem back_le (k f : ℤ) : back k f ≤ f := by
  unfold back
  split_ifs <;> omega

theorem le_back (k f : ℤ) : f - 1 ≤ back k f := by
  unfold back
  split_ifs <;> omega

theorem Rule.ringAt_congr_left (G : Rule) {p p' : ℤ → ℤ} {f : ℤ} (h : ∀ q, q < f → p q = p' q)
    (k : ℤ) : ∀ q, q < back k f → G.ringAt k p q = G.ringAt k p' q := by
  intro q hq
  have h₁ := back_le k f
  by_cases hk : q = k
  · have h₂ : k ≠ f - 1 := by
      intro h₃
      rw [back, if_pos h₃] at hq
      omega
    rw [hk, G.ring_self, G.ring_self, h (k - 1) (by omega), h k (by omega), h (k + 1) (by omega)]
  · rw [G.ring_ne hk, G.ring_ne hk]
    exact h q (by omega)

/-- **A change on the right is felt only behind the front that runs to the left.** -/
theorem Rule.rings_congr_left (G : Rule) (L : List ℤ) :
    ∀ {p p' : ℤ → ℤ} {f : ℤ}, (∀ q, q < f → p q = p' q) →
      ∀ q, q < backs L f → G.rings L p q = G.rings L p' q := by
  induction L with
  | nil => exact fun h ↦ h
  | cons k L ih => exact fun h ↦ ih (G.ringAt_congr_left h k)

/-! ### The left end of the shift -/

/-- If the front from `m` has not come to `i`, a ring at `m` before all others is not felt at `i`
and `j`, whatever the profile. -/
theorem stage_rung_eq (G : Rule) (L : List ℤ) (ψ : ℤ → ℝ) {i j m : ℤ} (hij : i < j)
    (hi : fronts L m < i) (h : ℤ → ℤ) (r : ℤ) :
    stage (rung G m (weightAfter G L ψ i j)) h r = stage (weightAfter G L ψ i j) h r := by
  have key : ∀ (p : ℤ → ℤ) (q : ℤ), i ≤ q → G.rings L (G.ringAt m p) q = G.rings L p q :=
    fun p q hq ↦ G.rings_congr L (f := m)
      (fun q' hq' ↦ G.ring_ne (show q' ≠ m by omega) p) q (by omega)
  rw [stage, stage]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rung, weightAfter, weightAfter, weight, weight, key _ j hij.le, key _ j hij.le,
    key _ i le_rfl]

/-- **Rings lower the integral along the shift**, if the front from the left end has not come to
`i`. -/
theorem sum_gain_nonneg (G : Rule) (L : List ℤ) {ψ : ℤ → ℝ} (hψ : Monotone ψ) {i j m n : ℤ}
    (hij : i < j) (hmn : m < n) (hi : fronts L m < i) {h : ℤ → ℤ} (hh : Monotone h) :
    0 ≤ ∑ k ∈ Ico (m + 1) n, ∑ r ∈ Ico m n, gain G (weightAfter G L ψ i j) h k r := by
  refine le_trans (le_of_eq ?_) (loops G (flow_weightAfter G L hψ hij) hh hmn)
  refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
  rw [stage_rung_eq G L ψ hij hi, sub_self]

end KExclusionFlux.KExclusion.Numbers
