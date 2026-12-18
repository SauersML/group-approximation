/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Same

/-!
# Clocks that get new numbers at every ring

Suppose that a map `σ` of the states carries the rule `R` to the rule `R'`, but that the clock `i`
of `R` acts as the clock `e x i` of `R'`, where the change of the numbers `e x` depends on the state
`x`.  All that is asked is that each `e x` is a bijection of the clocks that keeps the rates.  Then
`σ` carries the means of `R` to those of `R'` (`semi_renumber`): independent Poisson clocks stay
independent Poisson clocks, if they are given new numbers at every moment, in a way that depends on
the past only.  The reason is that the generator is the same sum in another order.

For Poisson processes on the line this is a case of the characterization by S. Watanabe (1964).

Clocks whose rings do not change `σ x` may be left out (`semi_of_sum`).
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.Growth.Rings

variable {Ω Ω' I I' : Type*} {R : Rings Ω I} {R' : Rings Ω' I'} {σ : Ω → Ω'} {e : Ω → I ≃ I'}

/-- After the change of the numbers a list of rings is a list of the same length. -/
theorem exists_run_renumber (hm : ∀ x i, R'.move (e x i) (σ x) = σ (R.move i x)) (l : List I) :
    ∀ x, ∃ l' : List I', l'.length = l.length ∧ σ (R.run x l) = R'.run (σ x) l' := by
  induction l with
  | nil => exact fun _ ↦ ⟨[], rfl, rfl⟩
  | cons i l ih =>
    intro x
    obtain ⟨l', h1, h2⟩ := ih (R.move i x)
    refine ⟨e x i :: l', congrArg Nat.succ h1, ?_⟩
    have h3 : R'.run (σ x) (e x i :: l') = R'.run (R'.move (e x i) (σ x)) l' := rfl
    rw [h3, hm]
    exact h2

/-- If every ring of `R` is seen through `σ` as a ring of `R'` or not at all, a tame function of
`σ x` is a tame function of `x`. -/
theorem Tame.of_run {f : Ω' → ℝ} (hf : R'.Tame f)
    (hm : ∀ (l : List I) (x : Ω), ∃ l' : List I', l'.length ≤ l.length ∧
      σ (R.run x l) = R'.run (σ x) l') : R.Tame fun x ↦ f (σ x) := by
  intro x
  obtain ⟨C, B, hC, hB, h⟩ := hf (σ x)
  refine ⟨C, max B 1, hC, hB.trans (le_max_left _ _), fun l ↦ ?_⟩
  obtain ⟨l', h1, h2⟩ := hm l x
  have h3 : B ^ l'.length ≤ max B 1 ^ l.length :=
    (pow_le_pow_left₀ hB (le_max_left _ _) _).trans (pow_le_pow_right₀ (le_max_right _ _) h1)
  have h4 : |f (σ (R.run x l))| ≤ C * max B 1 ^ l.length := by
    rw [h2]
    exact (h l').trans (mul_le_mul_of_nonneg_left h3 hC)
  exact h4

theorem Tame.renumber {f : Ω' → ℝ} (hf : R'.Tame f)
    (hm : ∀ x i, R'.move (e x i) (σ x) = σ (R.move i x)) : R.Tame fun x ↦ f (σ x) :=
  hf.of_run fun l x ↦ (exists_run_renumber hm l x).imp fun _ h ↦ ⟨h.1.le, h.2⟩

/-- Rings without effect are left out of the list. -/
theorem exists_run_sum {J : Type*} {R : Rings Ω (I' ⊕ J)}
    (hm : ∀ x i, σ (R.move (Sum.inl i) x) = R'.move i (σ x))
    (h0 : ∀ x j, σ (R.move (Sum.inr j) x) = σ x) (l : List (I' ⊕ J)) :
    ∀ x, ∃ l' : List I', l'.length ≤ l.length ∧ σ (R.run x l) = R'.run (σ x) l' := by
  induction l with
  | nil => exact fun _ ↦ ⟨[], le_rfl, rfl⟩
  | cons k l ih =>
    intro x
    obtain ⟨l', h1, h2⟩ := ih (R.move k x)
    rcases k with i | j
    · refine ⟨i :: l', Nat.succ_le_succ h1, ?_⟩
      have h3 : R'.run (σ x) (i :: l') = R'.run (R'.move i (σ x)) l' := rfl
      rw [h3, ← hm]
      exact h2
    · refine ⟨l', h1.trans (Nat.le_succ _), ?_⟩
      rw [h0] at h2
      exact h2

variable [Fintype I] [Fintype I']

/-- The generator is the same sum in another order. -/
theorem gen_renumber (hr : ∀ x i, R'.rate (e x i) = R.rate i)
    (hm : ∀ x i, R'.move (e x i) (σ x) = σ (R.move i x)) (f : Ω' → ℝ) (x : Ω) :
    R'.gen f (σ x) = R.gen (fun y ↦ f (σ y)) x := by
  have h1 : R'.gen f (σ x) =
      ∑ i, R'.rate (e x i) * (f (R'.move (e x i) (σ x)) - f (σ x)) :=
    (Equiv.sum_comp (e x) fun j ↦ R'.rate j * (f (R'.move j (σ x)) - f (σ x))).symm
  rw [h1, gen_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hr, hm]

/-- **New numbers for the clocks at every ring do not change the means.** -/
theorem semi_renumber (hr : ∀ x i, R'.rate (e x i) = R.rate i)
    (hm : ∀ x i, R'.move (e x i) (σ x) = σ (R.move i x)) {f : Ω' → ℝ} (hf : R'.Tame f) (t : ℝ)
    (x : Ω) : R.semi t (fun y ↦ f (σ y)) x = R'.semi t f (σ x) :=
  (semi_of_gen (gen_renumber hr hm) hf (hf.renumber hm) t x).symm

/-- **Clocks without effect may be left out.** -/
theorem semi_of_sum {J : Type*} [Fintype J] {R : Rings Ω (I' ⊕ J)}
    (hr : ∀ i, R.rate (Sum.inl i) = R'.rate i)
    (hm : ∀ x i, σ (R.move (Sum.inl i) x) = R'.move i (σ x))
    (h0 : ∀ x j, σ (R.move (Sum.inr j) x) = σ x) {f : Ω' → ℝ} (hf : R'.Tame f) (t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ f (σ y)) x = R'.semi t f (σ x) := by
  refine (semi_of_gen (fun f x ↦ ?_) hf (hf.of_run (exists_run_sum hm h0)) t x).symm
  have h1 : R.gen (fun y ↦ f (σ y)) x =
      ∑ i, R.rate (Sum.inl i) * (f (σ (R.move (Sum.inl i) x)) - f (σ x)) +
        ∑ j, R.rate (Sum.inr j) * (f (σ (R.move (Sum.inr j) x)) - f (σ x)) :=
    Fintype.sum_sum_type _
  have h2 : ∑ j, R.rate (Sum.inr j) * (f (σ (R.move (Sum.inr j) x)) - f (σ x)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h0, sub_self, mul_zero]
  rw [h1, h2, add_zero, gen_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hr, hm]

end KExclusionFlux.Growth.Rings
