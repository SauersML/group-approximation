/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A clipped logarithm of the factorial

`clipFact lo hi` is `log m!` up to a constant for `lo ≤ m ≤ hi`, and is continued outside with a
constant slope. Its increments are `log` of the clipped argument, so it has bounded first
differences and small second differences on all of `ℤ`. It replaces the smooth cut of part (b) of
Lemma 5 of the paper on surfaces.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Words

/-- The argument, clipped to `[lo, hi]`. -/
def clip (lo hi : ℕ) (m : ℤ) : ℤ := max (lo : ℤ) (min m hi)

/-- The logarithm of the factorial, up to the constant `log lo!`, continued with constant slopes. -/
noncomputable def clipFact (lo hi : ℕ) (m : ℤ) : ℝ :=
  if m ≤ lo then (m - lo) * Real.log lo
  else if m ≤ hi then Real.log m.toNat.factorial - Real.log lo.factorial
  else Real.log hi.factorial - Real.log lo.factorial + (m - hi) * Real.log hi

theorem log_factorial_succ (n : ℕ) :
    Real.log (n + 1).factorial = Real.log (n + 1 : ℕ) + Real.log n.factorial := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul]
  · exact_mod_cast Nat.succ_ne_zero n
  · exact_mod_cast n.factorial_ne_zero

theorem clipFact_of_mem {lo hi : ℕ} {m : ℤ} (h1 : (lo : ℤ) ≤ m) (h2 : m ≤ hi) :
    clipFact lo hi m = Real.log m.toNat.factorial - Real.log lo.factorial := by
  unfold clipFact
  split_ifs with h
  · have e : m = lo := le_antisymm h h1
    subst e
    simp
  · rfl

theorem clipFact_succ {lo hi : ℕ} (h : lo ≤ hi) (m : ℤ) :
    clipFact lo hi (m + 1) - clipFact lo hi m = Real.log (clip lo hi (m + 1) : ℝ) := by
  have hz : (lo : ℤ) ≤ hi := by exact_mod_cast h
  by_cases h1 : m + 1 ≤ lo
  · have e : clip lo hi (m + 1) = lo := by unfold clip; omega
    rw [e]
    unfold clipFact
    rw [if_pos h1, if_pos (by omega : m ≤ lo)]
    push_cast
    ring
  by_cases h2 : m + 1 ≤ hi
  · have e : clip lo hi (m + 1) = m + 1 := by unfold clip; omega
    rw [e, clipFact_of_mem (by omega) h2, clipFact_of_mem (by omega) (by omega)]
    have hm : (m + 1).toNat = m.toNat + 1 := by omega
    rw [hm, log_factorial_succ]
    have hc : ((m.toNat + 1 : ℕ) : ℝ) = ((m + 1 : ℤ) : ℝ) := by
      have : ((m.toNat + 1 : ℕ) : ℤ) = m + 1 := by omega
      exact_mod_cast this
    rw [hc]
    ring
  · have e : clip lo hi (m + 1) = hi := by unfold clip; omega
    rw [e]
    have hm1 : clipFact lo hi (m + 1) = Real.log hi.factorial - Real.log lo.factorial +
        (((m + 1 : ℤ) : ℝ) - hi) * Real.log hi := by
      unfold clipFact
      rw [if_neg h1, if_neg h2]
    have hm0 : clipFact lo hi m = Real.log hi.factorial - Real.log lo.factorial +
        ((m : ℝ) - hi) * Real.log hi := by
      by_cases h3 : m ≤ hi
      · have e' : m = hi := by omega
        rw [clipFact_of_mem (by omega) h3, e']
        simp
      · unfold clipFact
        rw [if_neg (by omega), if_neg h3]
    rw [hm1, hm0]
    push_cast
    ring

/-- A function on `ℤ` whose unit steps are at most `c` is `c`-Lipschitz. -/
theorem abs_sub_le_of_steps {f : ℤ → ℝ} {c : ℝ} (h : ∀ m, |f (m + 1) - f m| ≤ c) (x k : ℤ) :
    |f (x + k) - f x| ≤ |(k : ℝ)| * c := by
  have nat : ∀ (n : ℕ) (x : ℤ), |f (x + n) - f x| ≤ n * c := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h (x + n)
      have e : x + ((n + 1 : ℕ) : ℤ) = x + n + 1 := by push_cast; ring
      rw [e]
      refine (abs_sub_le _ (f (x + n)) _).trans ?_
      push_cast
      linarith
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using nat n x
  · have h1 := nat n (x + -(n : ℤ))
    rw [neg_add_cancel_right] at h1
    rw [abs_sub_comm]
    simpa using h1

section

variable {lo hi : ℕ} (hlo : 0 < lo) (h : lo ≤ hi)
include hlo h

theorem clip_bounds (m : ℤ) : (lo : ℝ) ≤ clip lo hi m ∧ (clip lo hi m : ℝ) ≤ hi ∧
    (0 : ℝ) < clip lo hi m := by
  have h1 : (lo : ℤ) ≤ clip lo hi m := le_max_left _ _
  have h2 : clip lo hi m ≤ hi := by
    unfold clip
    have : (lo : ℤ) ≤ hi := by exact_mod_cast h
    omega
  have h1' : (lo : ℝ) ≤ clip lo hi m := by exact_mod_cast h1
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  exact ⟨h1', by exact_mod_cast h2, hlo'.trans_le h1'⟩

/-- The logarithm of the clipped argument is `1 / lo`-Lipschitz. -/
theorem abs_log_clip_step (m : ℤ) :
    |Real.log (clip lo hi (m + 1) : ℝ) - Real.log (clip lo hi m : ℝ)| ≤ 1 / lo := by
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  obtain ⟨a1, -, a3⟩ := clip_bounds hlo h m
  obtain ⟨b1, -, b3⟩ := clip_bounds hlo h (m + 1)
  have hstep : clip lo hi m ≤ clip lo hi (m + 1) ∧ clip lo hi (m + 1) ≤ clip lo hi m + 1 := by
    unfold clip
    omega
  have s1 : (clip lo hi m : ℝ) ≤ clip lo hi (m + 1) := by exact_mod_cast hstep.1
  have s2 : (clip lo hi (m + 1) : ℝ) ≤ clip lo hi m + 1 := by exact_mod_cast hstep.2
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log a3 s1)),
    ← Real.log_div b3.ne' a3.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos b3 a3)).trans ?_
  rw [div_sub_one a3.ne']
  exact div_le_div₀ zero_le_one (by linarith) hlo' a1

/-- The first difference of `clipFact` over a step `k` is `k` logarithms, each in
`[log lo, log hi]`. -/
theorem abs_clipFact_sub_sub (x k : ℤ) {c C : ℝ} (hC : ∀ y : ℝ, (lo : ℝ) ≤ y → y ≤ hi →
    |Real.log y - c| ≤ C) :
    |clipFact lo hi (x + k) - clipFact lo hi x - k * c| ≤ |(k : ℝ)| * C := by
  have h1 := abs_sub_le_of_steps (f := fun m : ℤ ↦ clipFact lo hi m - m * c) (c := C)
    (fun m ↦ by
      have e : clipFact lo hi (m + 1) - ((m + 1 : ℤ) : ℝ) * c - (clipFact lo hi m - m * c) =
          Real.log (clip lo hi (m + 1) : ℝ) - c := by
        rw [← clipFact_succ h m]
        push_cast
        ring
      rw [e]
      exact hC _ (clip_bounds hlo h _).1 (clip_bounds hlo h _).2.1) x k
  have e : clipFact lo hi (x + k) - ((x + k : ℤ) : ℝ) * c - (clipFact lo hi x - x * c) =
      clipFact lo hi (x + k) - clipFact lo hi x - k * c := by
    push_cast
    ring
  rwa [e] at h1

/-- The second differences of `clipFact`. -/
theorem abs_clipFact_second (x j k : ℤ) :
    |clipFact lo hi (x + k + j) - clipFact lo hi (x + k) -
        (clipFact lo hi (x + j) - clipFact lo hi x)| ≤ |(k : ℝ)| * (|(j : ℝ)| * (1 / lo)) := by
  refine abs_sub_le_of_steps (f := fun m ↦ clipFact lo hi (m + j) - clipFact lo hi m)
    (fun m ↦ ?_) x k
  have e : clipFact lo hi (m + 1 + j) - clipFact lo hi (m + 1) -
      (clipFact lo hi (m + j) - clipFact lo hi m) =
      Real.log (clip lo hi (m + 1 + j) : ℝ) - Real.log (clip lo hi (m + 1) : ℝ) := by
    rw [← clipFact_succ h m, show m + 1 + j = m + j + 1 by ring, ← clipFact_succ h (m + j)]
    ring
  rw [e, show m + 1 + j = m + 1 + j by rfl]
  exact abs_sub_le_of_steps (f := fun y ↦ Real.log (clip lo hi y : ℝ)) (c := 1 / lo)
    (abs_log_clip_step hlo h) (m + 1) j

end

end ColdIsing.Words
