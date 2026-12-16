/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.Glue
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# From finite models to approximations of a finite subset

If the relators of a presented group fix almost every point of a sequence of
finite sets and all words that are nontrivial in the group move almost every
point, then every finite subset of the group is approximated by permutations of
a finite set.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace HigmanSofic

variable {ι : Type} {R : Set (FreeGroup ι)} {Z : ℕ → Type}
  [∀ n, Finite (Z n)] [∀ n, Nonempty (Z n)]

/-- The counting form of the approximation. -/
theorem approx_of_model (Φ : ∀ n, FreeGroup ι →* Equiv.Perm (Z n)) (hR : Respects Φ R)
    (hmove : ∀ w, PresentedGroup.mk R w ≠ 1 → AE fun n z => Φ n w z ≠ z)
    (S : Finset (PresentedGroup R)) (N : ℕ) :
    ∃ (n : ℕ) (ψ : PresentedGroup R → Equiv.Perm (Fin n)), 0 < n ∧
      (∀ g ∈ S, ∀ h ∈ S, N * Nat.card {x // (ψ g * ψ h) x ≠ ψ (g * h) x} ≤ n) ∧
      ∀ g ∈ S, g ≠ 1 → N * Nat.card {x // ψ g x = x} ≤ n := by
  let word : PresentedGroup R → FreeGroup ι := fun g =>
    Classical.choose (PresentedGroup.mk_surjective R g)
  have hword : ∀ g, PresentedGroup.mk R (word g) = g := fun g =>
    Classical.choose_spec (PresentedGroup.mk_surjective R g)
  have h1 : ∀ᶠ n in atTop, ∀ g ∈ S, ∀ h ∈ S,
      N * Nat.card {z // ¬ Φ n (word g * word h) z = Φ n (word (g * h)) z} ≤
        Nat.card (Z n) := by
    refine (eventually_all_finset S).2 fun g _ => (eventually_all_finset S).2 fun h _ => ?_
    refine hR.of_mk_eq ?_ N
    rw [map_mul, hword, hword, hword]
  have h2 : ∀ᶠ n in atTop, ∀ g ∈ S, g ≠ 1 →
      N * Nat.card {z // ¬ Φ n (word g) z ≠ z} ≤ Nat.card (Z n) := by
    refine (eventually_all_finset S).2 fun g _ => ?_
    by_cases hg : g = 1
    · exact Eventually.of_forall fun n hg' => absurd hg hg'
    · exact (hmove (word g) (by rwa [hword]) N).mono fun n hn _ => hn
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  let e : Fin (Nat.card (Z n)) ≃ Z n := (Finite.equivFin (Z n)).symm
  refine ⟨Nat.card (Z n), fun g => pull e (Φ n (word g)), Nat.card_pos, ?_, ?_⟩
  · intro g hg h hh
    refine le_of_eq_of_le (congrArg (N * ·) (Nat.card_congr ?_)) (hn1 g hg h hh)
    refine e.subtypeEquiv fun x => ?_
    rw [← map_mul, ← map_mul, pull_apply, pull_apply]
    exact not_congr e.symm.injective.eq_iff
  · intro g hg hg1
    refine le_of_eq_of_le (congrArg (N * ·) (Nat.card_congr ?_)) (hn2 g hg hg1)
    refine e.subtypeEquiv fun x => ?_
    rw [pull_apply, Equiv.symm_apply_eq, not_not]

/-- A count of at most `n / N` points is a proportion below `δ` if `1 / N < δ`. -/
theorem proportion_lt {n N c : ℕ} {δ : ℝ} (hn : 0 < n) (hN : 0 < N) (hδ : 1 / (N : ℝ) < δ)
    (h : N * c ≤ n) : (c : ℝ) / n < δ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine lt_of_le_of_lt ((div_le_div_iff₀ hn' hN').2 ?_) hδ
  have h1 : ((N * c : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h
  rw [Nat.cast_mul] at h1
  linarith

/-- The same for the complementary count. -/
theorem lt_proportion {n N : ℕ} {δ : ℝ} (hn : 0 < n) (hN : 0 < N) (hδ : 1 / (N : ℝ) < δ)
    {σ : Equiv.Perm (Fin n)} (h : N * Nat.card {x // σ x = x} ≤ n) :
    1 - δ < (Nat.card {x // σ x ≠ x} : ℝ) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : Nat.card {x // σ x = x} + Nat.card {x // σ x ≠ x} = n := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl fun x => σ x = x), Nat.card_fin]
  have h2 := proportion_lt hn hN hδ h
  have h3 : (Nat.card {x // σ x = x} : ℝ) + Nat.card {x // σ x ≠ x} = n := by
    exact_mod_cast h1
  have h4 : (Nat.card {x // σ x = x} : ℝ) / n + (Nat.card {x // σ x ≠ x} : ℝ) / n = 1 := by
    rw [← add_div, h3, div_self hn'.ne']
  linarith

end HigmanSofic
