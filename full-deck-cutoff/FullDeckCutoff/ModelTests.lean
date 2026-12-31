/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.Main

/-!
# Tests of the definitions

Facts that would fail if one of the definitions of `Defs` said something else than intended. Except for the first
item, which the lower bound uses, nothing in the proof of the theorems uses them.

* `deckLaw_nonneg`, `sum_deckLaw` (in `DeckLaw`): the rows of `deckLaw` are probabilities.
* `deckLaw_zero`, `deckDistance_zero`: at time `0` the deck is in its first order, at distance `1 - 1 / N!`.
* `deckDistance_start`: the distance from uniform is the same from every start.
* `gap_productRates`: the gap of a product is the smallest gap of its factors, so its relaxation time is the
  largest relaxation time of a factor.
* `spectralGap_cube`: the gap of the hypercube with rate `1` on each edge is `2`.
-/

@[expose] public section


set_option autoImplicit false

open Matrix
open Equiv (Perm)

namespace FullDeckCutoff

noncomputable section

section Deck

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At time `0` nothing has moved. -/
lemma deckLaw_zero (w : V → V → ℝ) (σ τ : Perm V) : deckLaw w 0 σ τ = if σ = τ then 1 else 0 := by
  rw [deckLaw, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]

/-- A deck in a known order has distance `1 - 1 / N!` from uniform. -/
theorem deckDistance_zero (w : V → V → ℝ) (σ : Perm V) :
    deckDistance w 0 σ = 1 - 1 / (Fintype.card V).factorial := by
  set c : ℝ := 1 / ((Fintype.card V).factorial : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  have h1 : ∀ τ : Perm V, |deckLaw w 0 σ τ - c| = (if σ = τ then 1 - 2 * c else 0) + c := by
    intro τ
    rw [deckLaw_zero]
    split_ifs
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c)]
      ring
    · rw [zero_sub, abs_neg, abs_of_nonneg hc0, zero_add]
  have h2 : ∑ _τ : Perm V, c = 1 := by
    rw [hc]
    exact sum_uniform
  rw [deckDistance]
  simp only [← hc, h1]
  rw [Finset.sum_add_distrib, h2, Finset.sum_ite_eq, if_pos (Finset.mem_univ σ)]
  ring

/-- The distance from uniform is the same from every start. -/
theorem deckDistance_start (w : V → V → ℝ) (t : ℝ) (σ : Perm V) :
    deckDistance w t σ = deckDistance w t 1 := by
  rw [deckDistance, deckDistance]
  congr 1
  refine (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_).symm
  have h := mem_renamingInvariant.1 (deckHeat_mem_renamingInvariant w (-t)) σ 1 τ
  rw [mul_one] at h
  change |deckLaw w t 1 τ - _| = |deckLaw w t σ (σ * τ) - _|
  rw [deckLaw_eq, deckLaw_eq, h]

end Deck

section Gap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*} [∀ i, Fintype (W i)]
  [∀ i, DecidableEq (W i)] {w : ∀ i, W i → W i → ℝ}

/-- The gap of a product is the smallest gap of its factors. -/
theorem gap_productRates [Nonempty ι] (hw : ∀ i, IsNetwork (w i))
    (h2 : ∀ i, 2 ≤ Fintype.card (W i)) :
    IsLeast (Set.range fun i => spectralGap (w i)) (spectralGap (productRates w)) := by
  have hNe : ∀ i, Nonempty (W i) := fun i => (hw i).connected.nonempty
  have hnet := productRates_isNetwork hw
  have hcard : 2 ≤ Fintype.card (∀ i, W i) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (h2 i).trans
      (Fintype.card_le_of_surjective (fun x : ∀ i, W i => x i) (Function.surjective_eval i))
  obtain ⟨h0, f, hf, h⟩ := hnet.exists_gap_eigenfunction hcard
  have hg := gapAtLeast_spectralGap hnet.symm hnet.nonneg
  have hle : ∀ i, spectralGap (productRates w) ≤ spectralGap (w i) := fun i => by
    obtain ⟨h3, f', hf', h'⟩ := (hw i).exists_gap_eigenfunction (h2 i)
    exact gapAtLeast_factor hg i f' _ hf' h' h3.ne'
  obtain ⟨i, φ, hφ, h1⟩ :=
    exists_factor_eigenfunction hw h0.ne' (fun i => gapAtLeast_factor hg i) hf h
  refine ⟨⟨i, le_antisymm ?_ (hle i)⟩, ?_⟩
  · exact gapAtLeast_spectralGap (hw i).symm (hw i).nonneg φ _ hφ h1 h0.ne'
  · rintro _ ⟨j, rfl⟩
    exact hle j

/-- The gap of the hypercube with rate `1` on each edge is `2`. -/
theorem spectralGap_cube {n : ℕ} (hn : 1 ≤ n) : spectralGap (hammingRates Bool n) = 2 := by
  rw [spectralGap_hammingRates (by rw [Fintype.card_bool]) hn, Fintype.card_bool]
  norm_num

end Gap

end

end FullDeckCutoff
