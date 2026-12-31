/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Ends

/-!
# Words with quiet ends and given letters

Part (a) of Lemma 5 of the paper on surfaces for words: the letters of `c : Fin n → L` are
arranged so that no defect stands in the first or last `l` places. The variance for the uniform
law on these words is at most `72 n^7` times the sum of the mean squared changes under the allowed
exchanges of adjacent letters.
-/

@[expose] public section

set_option autoImplicit false

open Finset Equiv

namespace ColdIsing.Words

variable {n : ℕ} {L : Type*} [DecidableEq L]

/-- The words with the letters of `c` and no defect in the ends. -/
def quietWords (c : Fin n → L) (D : L → Prop) [DecidablePred D] (l : ℕ) : Finset (Fin n → L) :=
  (univ.image fun σ : Perm (Fin n) ↦ c ∘ σ).filter fun w ↦ ∀ k, D (w k) → k ∈ inner n l

/-- **Words with quiet ends.** -/
theorem variance_le_quietWords (c : Fin n → L) (D : L → Prop) [DecidablePred D] (l : ℕ)
    (hD : (univ.filter fun k ↦ D (c k)).card < (inner n l).card) (f : (Fin n → L) → ℝ) :
    ∑ w ∈ quietWords c D l,
        (f w - (∑ v ∈ quietWords c D l, f v) / (quietWords c D l).card) ^ 2 ≤
      72 * (n : ℝ) ^ 7 * ∑ p ∈ adjacent n,
        ∑ w ∈ quietWords c D l with w ∘ swap p.1 p.2 ∈ quietWords c D l,
          (f w - f (w ∘ swap p.1 p.2)) ^ 2 := by
  set S : Finset (Fin n) := univ.filter fun k ↦ D (c k) with hS
  set O := quietWords c D l with hO
  have hmem : ∀ σ : Perm (Fin n), σ ∈ quiet S l ↔ c ∘ σ ∈ O := by
    intro σ
    rw [hO, quietWords, mem_filter, mem_quiet]
    constructor
    · intro h
      exact ⟨mem_image_of_mem _ (mem_univ _),
        fun k hk ↦ h k (mem_filter.2 ⟨mem_univ _, hk⟩)⟩
    · exact fun h k hk ↦ h.2 k (mem_filter.1 hk).2
  set N := (univ.filter fun π : Perm (Fin n) ↦ c ∘ π = c).card with hN
  have hfib : ∀ w ∈ O, ((quiet S l).filter fun σ : Perm (Fin n) ↦ c ∘ σ = w).card = N := by
    intro w hw
    obtain ⟨σ₀, -, e⟩ := mem_image.1 (mem_filter.1 hw).1
    have himg : (quiet S l).filter (fun σ : Perm (Fin n) ↦ c ∘ σ = w) =
        (univ.filter fun π : Perm (Fin n) ↦ c ∘ π = c).image (· * σ₀) := by
      ext σ
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨-, h⟩
        refine ⟨σ * σ₀⁻¹, mem_filter.2 ⟨mem_univ _, funext fun k ↦ ?_⟩,
          inv_mul_cancel_right σ σ₀⟩
        have h1 := congrFun (h.trans e.symm) (σ₀.symm k)
        simpa using h1
      · rintro ⟨π, hπ, rfl⟩
        have h1 : c ∘ (π * σ₀ : Perm (Fin n)) = w := by
          funext k
          rw [← e]
          exact congrFun (mem_filter.1 hπ).2 (σ₀ k)
        exact ⟨(hmem _).2 (h1 ▸ hw), h1⟩
    rw [himg, card_image_of_injective _ (mul_left_injective σ₀)]
  have hsum : ∀ h : (Fin n → L) → ℝ,
      ∑ σ ∈ quiet S l, h (c ∘ σ) = N * ∑ w ∈ O, h w := by
    intro h
    rw [← sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin n) ↦ c ∘ σ) (t := O)
      fun σ hσ ↦ (hmem σ).1 hσ, mul_sum]
    refine sum_congr rfl fun w hw ↦ ?_
    rw [sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.1 hσ).2], sum_const, hfib w hw,
      nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := by
    have h1 : (1 : Perm (Fin n)) ∈ univ.filter fun π : Perm (Fin n) ↦ c ∘ π = c :=
      mem_filter.2 ⟨mem_univ _, rfl⟩
    exact_mod_cast card_pos.2 ⟨_, h1⟩
  have hcard : ((quiet S l).card : ℝ) = N * O.card := by
    have h := hsum fun _ ↦ 1
    simpa using h
  have hmean : (∑ σ ∈ quiet S l, f (c ∘ σ)) / (quiet S l).card =
      (∑ v ∈ O, f v) / O.card := by
    rw [hsum, hcard, mul_div_mul_left _ _ hNpos.ne']
  have hmove : ∀ ρ : Perm (Fin n), changeIn (fun σ ↦ f (c ∘ σ)) (quiet S l) ρ =
      N * ∑ w ∈ O with w ∘ ρ ∈ O, (f w - f (w ∘ ρ)) ^ 2 := by
    intro ρ
    unfold changeIn
    have e : ∀ σ : Perm (Fin n), σ * ρ ∈ quiet S l ↔ (c ∘ σ) ∘ ρ ∈ O := fun σ ↦ hmem (σ * ρ)
    rw [sum_filter, sum_filter,
      ← hsum fun w ↦ if w ∘ ρ ∈ O then (f w - f (w ∘ ρ)) ^ 2 else 0]
    refine sum_congr rfl fun σ _ ↦ ?_
    by_cases h : σ * ρ ∈ quiet S l
    · rw [if_pos h, if_pos ((e σ).1 h)]
      rfl
    · rw [if_neg h, if_neg fun c ↦ h ((e σ).2 c)]
  have h := variance_le_quiet (S := S) (l := l) hD fun σ ↦ f (c ∘ σ)
  rw [hmean, hsum fun w ↦ (f w - (∑ v ∈ O, f v) / O.card) ^ 2,
    sum_congr rfl fun (p : Fin n × Fin n) _ ↦ hmove (swap p.1 p.2), ← mul_sum, mul_left_comm] at h
  exact le_of_mul_le_mul_left h hNpos

end ColdIsing.Words
