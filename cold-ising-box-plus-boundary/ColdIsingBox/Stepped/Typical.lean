/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.WordModel
public import ColdIsingBox.Stepped.WordStep

/-!
# The variance of the typical classes

Lemma L18 of `DESIGN-P7.md`: a word model on more classes, whose mass vanishes outside the
typical ones, bounds the variance over the typical classes.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset FiniteMarkov ColdIsing.Words
open ColdIsing.Frame (avg vari)

variable {A : Type*} [Fintype A] [DecidableEq A] {ι : Type*}

/-- **L18.**  `keys'` may be larger than the typical `keys`. -/
theorem WordModel.mass_mul_vari_le_typical {W : Kinds A} {keys keys' : Finset ι}
    {mass : ι → ℝ} (hsub : keys ⊆ keys')
    (M : WordModel W keys' (fun κ ↦ if κ ∈ keys then mass κ else 0)) (good : W.Good)
    (mass_nonneg : ∀ κ ∈ keys, 0 ≤ mass κ) (g : ι → ℝ) (G : List (Bool ⊕ A) → ℝ)
    (hG : ∀ w ∈ W.full, G w = g (M.key w)) :
    (∑ κ ∈ keys, mass κ) * vari keys mass g ≤
      M.b * (M.total * variance (W.trueLaw M.rho) (fun x ↦ G x.1)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ι → ℝ, ∀ κ, μ κ = if κ ∈ keys then mass κ else 0 := ⟨_, fun _ ↦ rfl⟩
  have μ0 : ∀ κ ∈ keys', 0 ≤ μ κ := by
    intro κ _
    rw [hμ]
    split_ifs with h
    · exact mass_nonneg κ h
    · exact le_rfl
  have restrict : ∀ f : ι → ℝ, ∑ κ ∈ keys', μ κ * f κ = ∑ κ ∈ keys, mass κ * f κ := by
    intro f
    rw [← sum_subset hsub fun κ _ hκ ↦ by
      rw [hμ, if_neg hκ, zero_mul]]
    exact sum_congr rfl fun κ hκ ↦ by rw [hμ, if_pos hκ]
  have total : ∑ κ ∈ keys', μ κ = ∑ κ ∈ keys, mass κ := by
    have := restrict fun _ ↦ 1
    simpa only [mul_one] using this
  have nu : ∀ κ ∈ keys', 0 ≤ (if κ ∈ keys then mass κ else 0) := fun κ hκ ↦ hμ κ ▸ μ0 κ hκ
  have e : μ = fun κ ↦ if κ ∈ keys then mass κ else 0 := funext hμ
  refine le_trans ?_ (M.mass_mul_vari_le good nu g G hG)
  have key : (∑ κ ∈ keys, mass κ) * vari keys mass g ≤ (∑ κ ∈ keys', μ κ) * vari keys' μ g := by
    refine (mass_mul_vari_le_sum keys mass g mass_nonneg (avg keys' μ g)).trans ?_
    rw [← restrict]
    rcases (sum_nonneg μ0).eq_or_lt with h | h
    · rw [← h, zero_mul]
      have z := (sum_eq_zero_iff_of_nonneg μ0).1 h.symm
      exact (sum_eq_zero fun κ hκ ↦ by rw [z κ hκ, zero_mul]).le
    · exact (ColdIsing.Flat.sum_sq_avg h g).le
  rw [e] at key
  exact key

end ColdIsing.Stepped
