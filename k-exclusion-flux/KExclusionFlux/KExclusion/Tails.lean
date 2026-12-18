/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Analytic.Clocks
public import KExclusionFlux.Growth.Rings.Tails
public import KExclusionFlux.KExclusion.Means

/-!
# Exponential moments of the heights in K-exclusion

For finitely many bonds with clocks and an admissible start, the height at a place at the time `T`
deviates from its mean at most like a Poisson variable with the mean `T` (`semi_exp_height_le`).
Up to any time `S ≥ 1`, the mean of the `n`-th power of the deviation is at most `C n * √S ^ n`,
with `C n = 2 * e * n !` (`semi_abs_height_pow_le`).  The bounds don't depend on `K`, on the number
of clocks, or on the start.
-/

@[expose] public section

set_option autoImplicit false

open scoped Nat

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K : ℝ} {h : ℤ → ℝ}

/-- The rule on the admissible heights. -/
noncomputable def admissibleBox (hK : 0 ≤ K) (s : Finset ℤ) : Rings {h | Admissible K h} s :=
  (box K s).restrict {h | Admissible K h} fun i _ hh ↦ Admissible.ringAt hh hK i

theorem semi_admissibleBox (hK : 0 ≤ K) (s : Finset ℤ) (t : ℝ) (f : (ℤ → ℝ) → ℝ)
    (h : {h | Admissible K h}) :
    (admissibleBox hK s).semi t (fun g ↦ f g) h = (box K s).semi t f h :=
  semi_restrict _ _ _ t f h

theorem tame_admissibleBox (hK : 0 ≤ K) (s : Finset ℤ) (z : ℤ) :
    (admissibleBox hK s).Tame fun g ↦ (g : ℤ → ℝ) z := by
  intro h
  obtain ⟨C, B, hC, hB, h1⟩ := tame_height K s z h
  refine ⟨C, B, hC, hB, fun l ↦ ?_⟩
  have h2 : (((admissibleBox hK s).run h l : {h | Admissible K h}) : ℤ → ℝ) = (box K s).run h l :=
    coe_run_restrict _ _ _ h l
  change |(((admissibleBox hK s).run h l : {h | Admissible K h}) : ℤ → ℝ) z| ≤ _
  rw [h2]
  exact h1 l

/-- A single ring has a small influence on every mean height. -/
theorem smallRaise_admissibleBox (hK : 0 ≤ K) (s : Finset ℤ) (z : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    (admissibleBox hK s).SmallRaise
      ((admissibleBox hK s).semi r fun g ↦ (g : ℤ → ℝ) z) := by
  have e : ∀ g, (admissibleBox hK s).semi r (fun g ↦ (g : ℤ → ℝ) z) g = meanHeight K s r z g :=
    fun g ↦ semi_admissibleBox hK s r (fun g ↦ g z) g
  refine ⟨fun i g ↦ ?_, fun i g ↦ ?_, fun g ↦ ?_⟩
  · rw [e, e]
    exact (meanHeight_ringAt g.2 hr s z i).1
  · rw [e, e]
    exact (meanHeight_ringAt g.2 hr s z i).2
  · have h1 : (admissibleBox hK s).gen ((admissibleBox hK s).semi r fun g ↦ (g : ℤ → ℝ) z) g =
        meanRaise K s r z g := by
      rw [← sum_meanHeight_ringAt, ← Finset.sum_coe_sort s, gen_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [e, e]
      exact one_mul _
    rw [h1]
    exact (meanRaise_mem g.2 hK hr s z).2

/-- **Exponential moments of a height.** -/
theorem semi_exp_height_le (hh : Admissible K h) (hK : 0 ≤ K) (s : Finset ℤ) (z : ℤ) {T : ℝ}
    (hT : 0 ≤ T) (θ : ℝ) :
    (box K s).semi T (fun g ↦ Real.exp (θ * g z)) h ≤
      Real.exp (θ * meanHeight K s T z h + T * (Real.exp θ - 1 - θ)) := by
  have h1 := semi_exp_le (R := admissibleBox hK s) (fun _ ↦ zero_le_one) hT
    (tame_admissibleBox hK s z) (fun r hr _ ↦ smallRaise_admissibleBox hK s z hr) θ ⟨h, hh⟩
  rw [semi_admissibleBox hK s T (fun g ↦ g z) ⟨h, hh⟩] at h1
  exact (semi_admissibleBox hK s T (fun g ↦ Real.exp (θ * g z)) ⟨h, hh⟩).symm.trans_le h1

/-- **Moments of a height.**  Up to any time `S ≥ 1`, the deviation from the mean has at most the
size of the square root of `S`. -/
theorem semi_abs_height_pow_le (hh : Admissible K h) (hK : 0 ≤ K) (s : Finset ℤ) (z : ℤ)
    {t S : ℝ} (ht : 0 ≤ t) (htS : t ≤ S) (hS : 1 ≤ S) (n : ℕ) :
    (box K s).semi t (fun g ↦ |g z - meanHeight K s t z h| ^ n) h ≤
      2 * Real.exp 1 * (n ! : ℝ) * Real.sqrt S ^ n := by
  have h1 := semi_abs_pow_le (R := admissibleBox hK s) (fun _ ↦ zero_le_one) ht htS hS
    (tame_admissibleBox hK s z) (fun r hr _ ↦ smallRaise_admissibleBox hK s z hr) n ⟨h, hh⟩
  rw [semi_admissibleBox hK s t (fun g ↦ g z) ⟨h, hh⟩] at h1
  exact (semi_admissibleBox hK s t (fun g ↦ |g z - meanHeight K s t z h| ^ n)
    ⟨h, hh⟩).symm.trans_le h1

end KExclusionFlux.KExclusion
