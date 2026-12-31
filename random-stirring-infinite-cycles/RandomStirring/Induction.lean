/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.PinTest

/-!
# The induction over pins

From the return estimate and the pin test, by induction on the number of space-time grid points
without a pin: in every cube the line of a point misses the boundary with probability at most `p`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset
open Equiv (Perm)

namespace RandomStirring

variable {d : ℕ}

lemma exists_chosenTimes {δ : ℝ} (hδ : 0 < δ) : ∃ Θ : Finset ℝ, ChosenTimes Θ δ := by
  set M := ⌈1 / δ⌉₊ + 1 with hM
  have hM0 : (0 : ℝ) < M := by rw [hM]; positivity
  have hMδ : 1 / (M : ℝ) ≤ δ := by
    rw [div_le_iff₀ hM0, mul_comm, ← div_le_iff₀ hδ, hM]
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  refine ⟨(range M).image fun k : ℕ => (k : ℝ) / M, ?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hθ
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hM0]
    exact_mod_cast mem_range.1 hk
  · exact mem_image.2 ⟨0, mem_range.2 (by omega), by simp⟩
  · intro u hu
    set k := min ⌊u * M⌋₊ (M - 1) with hk
    have hkM : k < M := by omega
    have h1 : (k : ℝ) ≤ u * M := by
      refine (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le ?_)
      exact mul_nonneg hu.1 hM0.le
    have h2 : u * M ≤ k + 1 := by
      rcases le_total ⌊u * M⌋₊ (M - 1) with h | h
      · rw [hk, min_eq_left h]
        exact (Nat.lt_floor_add_one _).le
      · rw [hk, min_eq_right h]
        have : ((M - 1 : ℕ) : ℝ) + 1 = M := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [this]
        exact mul_le_of_le_one_left hM0.le hu.2
    refine ⟨(k : ℝ) / M, mem_image.2 ⟨k, mem_range.2 hkM, rfl⟩, ?_, ?_⟩
    · rwa [div_le_iff₀ hM0]
    · have : u - (k : ℝ) / M ≤ 1 / M := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hM0, add_comm]
        exact h2
      exact this.trans hMδ

/-- In every cube the line of a point at time `0` misses the boundary with probability at most
`p`. -/
theorem cube_bound (H : ReturnEstimate d) : ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 / 4 ∧
    ∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ β : ℝ, 5 * p ^ (-(11 : ℝ) / 10) ≤ β →
    ∀ (N : ℕ) (x : Box d N),
      (stirLaw d β).real {ω | Misses ω N (boundary d N) (x, 0)} ≤ p := by
  classical
  obtain ⟨L, hL, p₀, hp0, hp4, h⟩ := H
  refine ⟨p₀, hp0, hp4, fun p hp hpp β hβ N x => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)) hβ
  obtain ⟨Θ, hΘ⟩ := exists_chosenTimes (show 0 < p ^ (4 * d) / β from
    div_pos (pow_pos hp _) hβ0)
  set P : Finset (Box d N × ℝ) := univ ×ˢ Θ with hP
  have claim : ∀ n, ∀ F : Finset (Box d N × ℝ), (∀ q ∈ F, q.2 ∈ Θ) → (P \ F).card = n →
      PinBound d N β L p Θ (boundary d N ∪ ↑F) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro F hF hn τ hτ A hA hsp hAE
      set F' := F ∪ A.image fun x => (x, τ) with hF'
      have hF'Θ : ∀ q ∈ F', q.2 ∈ Θ := by
        intro q hq
        rcases mem_union.1 hq with hq | hq
        · exact hF q hq
        · obtain ⟨a, -, rfl⟩ := mem_image.1 hq; exact hτ
      have hlt : (P \ F').card < n := by
        rw [← hn]
        refine card_lt_card ((ssubset_iff_of_subset
          (sdiff_subset_sdiff subset_rfl subset_union_left)).2 ?_)
        obtain ⟨a, ha⟩ := hA
        refine ⟨(a, τ), mem_sdiff.2 ⟨mem_product.2 ⟨mem_univ _, hτ⟩, fun c => ?_⟩, fun c => ?_⟩
        · exact hAE a ha (Or.inr c)
        · exact (mem_sdiff.1 c).2 (mem_union_right _ (mem_image_of_mem _ ha))
      have r := h p hp hpp β hβ N Θ hΘ F hF τ hτ A hA hsp hAE (ih _ hlt F' hF'Θ rfl)
      have t := pin_test_proof (d := d) (N := N) β F (fun q hq => hΘ.1 _ (hF q hq))
        (boundary d N ∪ ↑F) (Or.inr rfl) τ (hΘ.1 τ hτ) A hA hAE
      refine t.trans (pow_le_pow_left₀ ?_ r _)
      exact div_nonneg (sum_nonneg fun _ _ => measureReal_nonneg) (Nat.cast_nonneg _)
  by_cases hx : (x, (0 : ℝ)) ∈ boundary d N
  · have : {ω : Rings d | Misses ω N (boundary d N) (x, 0)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω => hω _ hx (Equiv.Perm.SameCycle.refl _ _)
    rw [this, measureReal_empty]
    exact hp.le
  have b := claim _ ∅ (by simp) rfl 0 hΘ.2.1 {x} (singleton_nonempty x) (by
    intro c ρ hρ
    have h1 : (({x} : Finset (Box d N)).filter fun y => ∀ k, |((y.1 k - c k : ℤ) : ℝ)| ≤ ρ).card
        ≤ 1 := (card_filter_le _ _).trans (card_singleton _).le
    refine (Nat.cast_le.2 h1).trans ?_
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hL
      (Real.one_le_rpow (by linarith) (by norm_num))) (by
    intro y hy
    rw [mem_singleton.1 hy, coe_empty, Set.union_empty]
    exact hx)
  simpa using b

end RandomStirring
