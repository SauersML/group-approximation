/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Neighbours.Record
public import KExclusionFlux.KExclusion.Line.Boxes
public import KExclusionFlux.KExclusion.Means

/-!
# K-exclusion: the mean number of crossings in a box is the rise of a mean height

There are two descriptions of the process with the clocks of finitely many bonds.  In
`KExclusion/Line` the clocks show times, and `crossings` counts the particles that have crossed a
bond.  In `KExclusion/Means` heights are moved by a list of rings, and `meanHeight` is the mean over
these lists.

If `h` is a height function whose steps are the numbers of particles at the start, then `h` plus the
numbers of crossings is the height later on (`run_box_add`).  So the mean number of crossings up to
the time `T` is the rise of the mean height up to `T`, which is the mean height at `T` minus the
height at the start (`integral_crossings`).  For a fixed `T` the mean number of crossings on the
whole line is the limit of these rises in the boxes (`tendsto_meanHeight`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace KExclusionFlux.KExclusion

open Growth.Line (field rates)
open Growth.Neighbours (asRings course_only_eq move)

/-! ### The clocks -/

theorem law_eq_field : law = field (rates fun _ : ℤ ↦ (1 : ℝ)) := by
  unfold law
  refine congrArg field (funext fun e ↦ ?_)
  unfold rates
  rw [ENNReal.ofReal_one, one_smul, Nat.cast_add, Nat.cast_one]

/-! ### Heights and crossings -/

variable {K : ℕ} {η : ℤ → ℕ} {h : ℤ → ℝ}

/-- The steps of `h` are the numbers of particles at the start. -/
def StepsOf (η : ℤ → ℕ) (h : ℤ → ℝ) : Prop :=
  ∀ x, h x - h (x - 1) = η x

theorem StepsOf.admissible (hh : StepsOf η h) (hη : ∀ i, η i ≤ K) : Admissible (K : ℝ) h := by
  have h1 : ∀ n : ℤ, h (n + 1) - h n = η (n + 1) := by
    intro n
    have h2 := hh (n + 1)
    rwa [add_sub_cancel_right] at h2
  constructor
  · refine monotone_int_of_le_succ fun n ↦ ?_
    have h2 : (0 : ℝ) ≤ η (n + 1) := Nat.cast_nonneg _
    linarith [h1 n]
  · refine monotone_int_of_le_succ fun n ↦ ?_
    have h2 : (η (n + 1) : ℝ) ≤ K := by exact_mod_cast hη (n + 1)
    have h3 : (K : ℝ) * ((n + 1 : ℤ) : ℝ) = K * (n : ℝ) + K := by
      push_cast
      ring
    rw [h3]
    linarith [h1 n]

/-- A ring raises the height by one exactly if a particle crosses. -/
theorem ringAt_add (hh : StepsOf η h) {c : ℤ → ℕ}
    (hc : Admissible (K : ℝ) fun x ↦ h x + (c x : ℝ)) (i : ℤ) :
    ringAt (K : ℝ) i (fun x ↦ h x + (c x : ℝ)) =
      fun x ↦ h x + ((Function.update c i (move (jump K η) c i) x : ℕ) : ℝ) := by
  funext x
  rcases eq_or_ne x i with rfl | hx
  · rw [ringAt_same, Function.update_self]
    have a1 : h (x + 1) - h x = η (x + 1) := by
      have h2 := hh (x + 1)
      rwa [add_sub_cancel_right] at h2
    have a2 := hh x
    have b1 : h x + (c x : ℝ) ≤ h (x + 1) + (c (x + 1) : ℝ) := hc.up (by omega : x ≤ x + 1)
    have b2 : (K : ℝ) * ((x - 1 : ℤ) : ℝ) - (h (x - 1) + (c (x - 1) : ℝ)) ≤
        (K : ℝ) * (x : ℝ) - (h x + (c x : ℝ)) := hc.room (by omega : x - 1 ≤ x)
    have b3 : (K : ℝ) * ((x - 1 : ℤ) : ℝ) = K * (x : ℝ) - K := by
      push_cast
      ring
    rw [b3] at b2
    have goal : min (h x + (c x : ℝ) + 1) (min (h (x + 1) + (c (x + 1) : ℝ))
        (h (x - 1) + (c (x - 1) : ℝ) + K)) =
          h x + ((jump K η x (c (x - 1)) (c x) (c (x + 1)) : ℕ) : ℝ) := by
      unfold jump
      by_cases hm : 0 < (η (x + 1) : ℤ) + c (x + 1) - c x ∧ (η x : ℤ) + c x - c (x - 1) < K
      · have p1 : (1 : ℤ) ≤ (η (x + 1) : ℤ) + c (x + 1) - c x := by omega
        have p2 : (η x : ℤ) + c x - c (x - 1) + 1 ≤ K := by omega
        have q1 : (1 : ℝ) ≤ (η (x + 1) : ℝ) + c (x + 1) - c x := by exact_mod_cast p1
        have q2 : (η x : ℝ) + c x - c (x - 1) + 1 ≤ K := by exact_mod_cast p2
        rw [if_pos hm, min_eq_left (le_min (by linarith) (by linarith)), Nat.cast_add, Nat.cast_one]
        ring
      · rw [if_neg hm]
        refine le_antisymm ?_ (le_min (by linarith) (le_min b1 (by linarith)))
        rcases not_and_or.1 hm with hm | hm
        · have p1 : (η (x + 1) : ℤ) + c (x + 1) - c x ≤ 0 := by omega
          have q1 : (η (x + 1) : ℝ) + c (x + 1) - c x ≤ 0 := by exact_mod_cast p1
          exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
        · have p2 : (K : ℤ) ≤ (η x : ℤ) + c x - c (x - 1) := by omega
          have q2 : (K : ℝ) ≤ (η x : ℝ) + c x - c (x - 1) := by exact_mod_cast p2
          exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
    exact goal
  · rw [ringAt_of_ne (K : ℝ) hx, Function.update_of_ne hx]

/-- **The height after a list of rings is the height at the start plus the crossings.** -/
theorem run_box_add (hh : StepsOf η h) (s : Finset ℤ) (q : ℤ → ℝ) (l : List s) :
    ∀ c : ℤ → ℕ, Admissible (K : ℝ) (fun x ↦ h x + (c x : ℝ)) →
      (box (K : ℝ) s).run (fun x ↦ h x + (c x : ℝ)) l =
        fun x ↦ h x + (((asRings (jump K η) s q).run c l x : ℕ) : ℝ) := by
  induction l with
  | nil => exact fun _ _ ↦ rfl
  | cons i l ih =>
    intro c hc
    have h1 := ringAt_add hh hc i
    have h2 := hc.ringAt (Nat.cast_nonneg K) i
    rw [h1] at h2
    have h3 : (box (K : ℝ) s).run (fun x ↦ h x + (c x : ℝ)) (i :: l) =
        (box (K : ℝ) s).run (ringAt (K : ℝ) i fun x ↦ h x + (c x : ℝ)) l := rfl
    rw [h3, h1]
    exact ih _ h2

/-! ### The means -/

/-- **The mean number of crossings up to the time `T`, with the clocks in `s`, is the rise of the
mean height up to the time `T`.** -/
theorem integral_crossings (hη : ∀ i, η i ≤ K) (hh : StepsOf η h) (s : Finset ℤ) (T : ℝ≥0)
    (z : ℤ) : ∫ ω, (crossings K η (s : Set ℤ) T z ω : ℝ) ∂law =
      meanHeight (K : ℝ) s T z h - h z := by
  obtain ⟨N, hN⟩ := exists_nat_ge T
  have hq : ∀ _ : ℤ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  obtain ⟨L, hL⟩ := Growth.Line.exists_record hq s N
  have hN' : (T : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ∫ ω, (box (K : ℝ) s).run h (L ((T : ℝ), true) ω) z ∂law =
      meanHeight (K : ℝ) s T z h := by
    rw [law_eq_field]
    exact hL.mean hq T.coe_nonneg hN' (R := box (K : ℝ) s) (fun _ ↦ rfl)
      (tame_height (K : ℝ) s z) h
  have h0 : (fun x ↦ h x + ((0 : ℕ) : ℝ)) = h := by
    funext x
    rw [Nat.cast_zero, add_zero]
  have hA : Admissible (K : ℝ) fun x ↦ h x + ((0 : ℕ) : ℝ) := by
    rw [h0]
    exact hh.admissible hη
  have h2 : ∀ᵐ ω ∂law, (box (K : ℝ) s).run h (L ((T : ℝ), true) ω) z =
      (crossings K η (s : Set ℤ) T z ω : ℝ) + h z := by
    have e1 := Growth.Line.ae_simple_rates fun _ : ℤ ↦ (1 : ℝ)
    have e2 := Growth.Line.ae_rates_mem fun _ : ℤ ↦ (1 : ℝ)
    rw [← law_eq_field] at e1 e2
    filter_upwards [e1, e2, ae_sparse] with ω g1 g2 g3
    have g4 := course_only_eq (u := jump K η) (x₀ := fun _ ↦ 0) hL g1 g2 g3 (fun _ _ ↦ Iff.rfl)
      (fun _ ↦ 1) hN z
    have g5 : (box (K : ℝ) s).run (fun x ↦ h x + ((0 : ℕ) : ℝ)) (L ((T : ℝ), true) ω) z =
        h z + (((asRings (jump K η) s fun _ ↦ 1).run (fun _ ↦ 0)
          (L ((T : ℝ), true) ω) z : ℕ) : ℝ) :=
      congrFun (run_box_add hh s (fun _ ↦ 1) (L ((T : ℝ), true) ω) (fun _ ↦ 0) hA) z
    rw [h0] at g5
    rw [g5, add_comm]
    exact congrArg (fun n : ℕ ↦ (n : ℝ) + h z) g4.symm
  have h3 : ∫ ω, ((crossings K η (s : Set ℤ) T z ω : ℝ) + h z) ∂law =
      ∫ ω, (crossings K η (s : Set ℤ) T z ω : ℝ) ∂law + h z := by
    rw [integral_add (integrable_crossings _ T z) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [integral_congr_ae h2, h3] at h1
  linarith

/-- **On the whole line the mean number of crossings up to the time `T` is the limit of the rises of
the mean height in the boxes.**  This is for a fixed time `T`; nothing is said here about large
`T`. -/
theorem tendsto_meanHeight (hη : ∀ i, η i ≤ K) (hh : StepsOf η h) (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ meanHeight (K : ℝ) (Finset.Icc (-(n : ℤ)) n) T 0 h - h 0) atTop
      (𝓝 (∫ ω, (crossed K η T ω : ℝ) ∂law)) := by
  refine (tendsto_integral_crossed T).congr fun n ↦ ?_
  rw [← integral_crossings hη hh, Finset.coe_Icc]

end KExclusionFlux.KExclusion
