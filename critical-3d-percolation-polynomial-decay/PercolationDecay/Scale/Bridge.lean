/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Path.Comparison
public import PercolationDecay.Z3.ConditionalQuality

/-!
# Finitely determined events as finite sums
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
open OAI PercolationDecay.Net

namespace PercolationDecay

variable {E : Type} [DecidableEq E]

theorem finiteLaw_eq_ex (J : Finset E) (p : E → Set.Icc (0 : ℝ) 1) (A : Set (J → Bool)) :
    (ProductCylinder.finiteLaw J p).real A
      = ex (fun e : J => (p e : ℝ)) (fun ω => ind (ω ∈ A)) := by
  have single : ∀ ω : J → Bool, (ProductCylinder.finiteLaw J p).real {ω}
      = wt (fun e : J => (p e : ℝ)) ω := by
    intro ω
    unfold ProductCylinder.finiteLaw wt
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine prod_congr rfl fun e _ => ?_
    rw [← measureReal_def]
    cases h : ω e <;>
      simp [bernoulliMeasure_def, measureReal_def, unitInterval.coe_toNNReal]
  have hA : A = ↑(univ.filter fun ω => ω ∈ A) := by
    ext ω; simp
  conv_lhs => rw [hA]
  rw [← sum_measureReal_singleton]
  unfold ex ind
  rw [sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ A <;> simp [h, single]

/-- The probability of an event that depends only on the edges in `J`. -/
theorem law_eq_ex (J : Finset E) (p : E → Set.Icc (0 : ℝ) 1) (A : Set (E → Bool))
    (hA : ∀ ω ω', (∀ e ∈ J, ω' e = ω e) → (ω' ∈ A ↔ ω ∈ A)) :
    (ProductCylinder.law p).real A
      = ex (fun e : J => (p e : ℝ)) (fun ξ => ind (ProductCylinder.extend J ξ ∈ A)) := by
  rw [measureReal_def, ProductCylinder.probability_determined J p A hA, ← measureReal_def,
    finiteLaw_eq_ex]
  rfl

theorem ex_lipschitz {F : Type*} [Fintype F] [DecidableEq F] {f : (F → Bool) → ℝ}
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) {p p' : F → ℝ} (hp : IsProb p)
    (hp' : IsProb p') : ex p f ≤ ex p' f + ∑ e, |p e - p' e| := by
  have bound : ∀ q : F → ℝ, IsProb q → 0 ≤ ex q f ∧ ex q f ≤ 1 := fun q hq =>
    ⟨ex_nonneg hq h0, (ex_mono hq fun ω _ => h1 ω).trans_eq (ex_const q 1)⟩
  have main : ∀ s : Finset F, ∀ p : F → ℝ, IsProb p → (∀ e ∉ s, p e = p' e) →
      ex p f ≤ ex p' f + ∑ e ∈ s, |p e - p' e| := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro p _ h
      have : p = p' := funext fun e => h e (notMem_empty e)
      simp [this]
    | insert a s ha ih =>
      intro p hp h
      set q := Function.update p a (p' a) with hq
      have hqp : IsProb q := by
        intro e
        by_cases he : e = a
        · subst he; simpa [hq] using hp' e
        · rw [hq, Function.update_of_ne he]; exact hp e
      have step := ih q hqp fun e he => by
        by_cases hea : e = a
        · subst hea; simp [hq]
        · rw [hq, Function.update_of_ne hea]
          exact h e (by rw [mem_insert, not_or]; exact ⟨hea, he⟩)
      have sums : ∑ e ∈ s, |q e - p' e| = ∑ e ∈ s, |p e - p' e| :=
        sum_congr rfl fun e he => by
          rw [hq, Function.update_of_ne (fun h : e = a => ha (h ▸ he))]
      have one : ex p f ≤ ex q f + |p a - p' a| := by
        have u0 : IsProb (Function.update p a 0) := by
          intro e
          by_cases he : e = a
          · subst he; simp
          · rw [Function.update_of_ne he]; exact hp e
        have u1 : IsProb (Function.update p a 1) := by
          intro e
          by_cases he : e = a
          · subst he; simp
          · rw [Function.update_of_ne he]; exact hp e
        have e1 := ex_affine p a f
        have e2 := ex_affine q a f
        have i0 : Function.update q a 0 = Function.update p a 0 := by
          rw [hq, Function.update_idem]
        have i1 : Function.update q a 1 = Function.update p a 1 := by
          rw [hq, Function.update_idem]
        have qa : q a = p' a := by rw [hq, Function.update_self]
        rw [i0, i1, qa] at e2
        have d : ex p f - ex q f = (p a - p' a)
            * (ex (Function.update p a 1) f - ex (Function.update p a 0) f) := by
          rw [e1, e2]; ring
        have b0 := bound _ u0
        have b1 := bound _ u1
        have : |ex (Function.update p a 1) f - ex (Function.update p a 0) f| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2]
        have := mul_le_mul_of_nonneg_left this (abs_nonneg (p a - p' a))
        rw [← abs_mul, mul_one] at this
        linarith [le_abs_self ((p a - p' a)
          * (ex (Function.update p a 1) f - ex (Function.update p a 0) f))]
      rw [sum_insert ha]
      linarith
  have := main univ p hp fun e he => (he (mem_univ e)).elim
  exact this

/-- Changing one parameter for finitely many edges. -/
theorem law_lipschitz (J : Finset E) (a b : Set.Icc (0 : ℝ) 1) (A : Set (E → Bool))
    (hA : ∀ ω ω', (∀ e ∈ J, ω' e = ω e) → (ω' ∈ A ↔ ω ∈ A)) :
    (ProductCylinder.law (fun _ => a)).real A
      ≤ (ProductCylinder.law (fun _ => b)).real A + J.card * |(a : ℝ) - b| := by
  rw [law_eq_ex J _ A hA, law_eq_ex J _ A hA]
  refine (ex_lipschitz (p' := fun _ : J => (b : ℝ)) (fun _ => ind_nonneg _)
    (fun _ => ind_le_one _) (fun _ => a.2) (fun _ => b.2)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]

end PercolationDecay
