/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.Core
public import FullDeckCutoff.TotalVariationBounds

/-!
# The deck as a Markov chain on a finite set

The interchange process is a chain in continuous time on the finite set of all orders of the deck, in the sense of
`FullDeckCutoff`.

* `isGenerator_deckGenerator`: `deckGenerator w` is a generator.
* `deckLaw_eq_semigroup`: `deckLaw w t` is its semigroup. So its rows are probabilities (`deckLaw_nonneg`,
  `sum_deckLaw`).
* `deckDistance_eq_tv`: `deckDistance` is the total variation distance from the uniform law. So it is at most `1`
  (`deckDistance_le_one`), and every event gives a lower bound (`le_deckDistance`).
-/

@[expose] public section


set_option autoImplicit false

open Equiv (Perm)

namespace FullDeckCutoff

variable {V : Type*} [Fintype V] [DecidableEq V] {w : V → V → ℝ}

lemma deckLap_offDiag (hw : ∀ x y, 0 ≤ w x y) {σ τ : Perm V} (h : σ ≠ τ) : deckLap w σ τ ≤ 0 := by
  simp only [deckLap, deckGenerator, Matrix.neg_apply, Matrix.of_apply, if_neg h.symm, sub_zero]
  refine neg_nonpos.2 (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) ?_))
  split_ifs <;> norm_num

theorem isGenerator_deckGenerator (hw : ∀ x y, 0 ≤ w x y) :
    FiniteMarkov.IsGenerator (deckGenerator w) where
  nonneg σ τ h := by
    have h1 := deckLap_offDiag hw h
    rw [deckLap, Matrix.neg_apply] at h1
    linarith
  sum_eq_zero σ := by
    have h : ∀ x y, ∑ τ : Perm V, w x y * ((if τ = σ * Equiv.swap x y then 1 else 0) -
        (if τ = σ then 1 else 0)) = 0 := by
      intro x y
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    simp only [deckGenerator, Matrix.of_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => h x y

theorem deckLaw_eq_semigroup (w : V → V → ℝ) (t : ℝ) (σ τ : Perm V) :
    deckLaw w t σ τ = FiniteMarkov.semigroup (deckGenerator w) t σ τ := rfl

lemma deckLaw_nonneg (hw : ∀ x y, 0 ≤ w x y) {t : ℝ} (ht : 0 ≤ t) (σ τ : Perm V) :
    0 ≤ deckLaw w t σ τ := by
  rw [deckLaw_eq_semigroup]
  exact (isGenerator_deckGenerator hw).semigroup_nonneg ht σ τ

lemma sum_deckLaw (w : V → V → ℝ) (t : ℝ) (σ : Perm V) : ∑ τ, deckLaw w t σ τ = 1 := by
  simp only [deckLaw_eq]; exact sum_deckHeat w _ σ

lemma sum_uniform : ∑ _τ : Perm V, (1 : ℝ) / (Fintype.card V).factorial = 1 := by
  have h : ((Fintype.card V).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one_div_cancel h]

theorem deckDistance_eq_tv (w : V → V → ℝ) (t : ℝ) (σ : Perm V) :
    deckDistance w t σ =
      FiniteMarkov.tv (deckLaw w t σ) (fun _ => 1 / (Fintype.card V).factorial) := by
  change (1 / 2) * ∑ τ, |deckLaw w t σ τ - 1 / (Fintype.card V).factorial| =
    (∑ τ, |deckLaw w t σ τ - 1 / (Fintype.card V).factorial|) / 2
  ring

lemma deckDistance_le_one (hw : ∀ x y, 0 ≤ w x y) {t : ℝ} (ht : 0 ≤ t) (σ : Perm V) :
    deckDistance w t σ ≤ 1 := by
  rw [deckDistance_eq_tv]
  exact FiniteMarkov.tv_le_one ⟨deckLaw_nonneg hw ht σ, sum_deckLaw w t σ⟩
    ⟨fun _ => one_div_nonneg.2 (Nat.cast_nonneg _), sum_uniform⟩

/-- Every event gives a lower bound for the total variation distance. -/
lemma le_deckDistance (w : V → V → ℝ) (t : ℝ) (σ : Perm V) (E : Finset (Perm V)) :
    ∑ τ ∈ E, deckLaw w t σ τ - ∑ _τ ∈ E, (1 : ℝ) / (Fintype.card V).factorial ≤
      deckDistance w t σ := by
  rw [deckDistance_eq_tv]
  exact FiniteMarkov.sum_sub_sum_le_tv ((sum_deckLaw w t σ).trans sum_uniform.symm) E

end FullDeckCutoff
