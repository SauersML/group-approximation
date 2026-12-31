/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Mixing.Chain

/-!
# The worst start

The dynamics is monotone. So the distance from equilibrium from any start is controlled by two
things: how far the dynamics from all plus is from equilibrium, and a process near equilibrium that
lies below the dynamics from all minus.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open ColdIsing.Stages

namespace ColdIsing.Mixing

noncomputable section

variable {d : ℕ}

theorem tv_any_start_le {b T P E : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (c : Stage d) (σ : c.Config)
    (hP : tv (fun τ ↦ semigroup (dyn b c) T (fun _ ↦ true) τ) (law b c) ≤ P)
    {ν : c.Config → ℝ} (hν : IsProbability ν) (hE : tv ν (law b c) ≤ E)
    (hle : ∀ f : c.Config → ℝ, Monotone f →
      mean ν f ≤ mean (fun τ ↦ semigroup (dyn b c) T (fun _ ↦ false) τ) f) :
    tv (fun τ ↦ semigroup (dyn b c) T σ τ) (law b c) ≤ 4 * c.free.card * (P + E) := by
  have hK := (isGenerator_dyn b c).isKernel_semigroup hT
  have hmono : ∀ σ τ : c.Config, σ ≤ τ → ∀ v, rule (weight b c) σ v ≤ rule (weight b c) τ v :=
    fun σ τ h v ↦ rule_le_of_fill_le hb (fill_le_fill h) v v rfl
  have h := tv_heatBath_le (p := rule (weight b c))
    (fun σ v ↦ rule_mem (weight_pos b c) σ v) hmono hT (isProbability_point σ)
    (isProbability_law b c)
  have e : push (law b c) (semigroup (heatBath (rule (weight b c))) T) = law b c :=
    (reversible_law b c).push_semigroup (isGenerator_dyn b c) T
  rw [e, push_point] at h
  have h1 : ∀ v ∈ (univ : Finset c.free),
      evolve (heatBath (rule (weight b c))) T (spinAt v) ⊤ -
        evolve (heatBath (rule (weight b c))) T (spinAt v) ⊥ ≤ 2 * (P + E) := by
    intro v _
    have hi : evolve (heatBath (rule (weight b c))) T (spinAt v) ⊤ =
        mean (fun τ ↦ semigroup (dyn b c) T (fun _ ↦ true) τ) (spinAt v) := rfl
    have lo : evolve (heatBath (rule (weight b c))) T (spinAt v) ⊥ =
        mean (fun τ ↦ semigroup (dyn b c) T (fun _ ↦ false) τ) (spinAt v) := rfl
    have h2 := mean_sub_le_tv (fun τ ↦ semigroup (dyn b c) T (fun _ ↦ true) τ) (law b c)
      (f := spinAt v) (spinAt_mem v)
    have h3 := mean_sub_le_tv (law b c) ν (f := spinAt v) (spinAt_mem v)
    have h4 : tv (law b c) ν = tv ν (law b c) := by
      unfold tv
      simp only [abs_sub_comm]
    have h5 := hle (spinAt v) (spinAt_mono v)
    rw [hi, lo]
    linarith
  have h2 := sum_le_card_nsmul _ _ _ h1
  rw [card_univ, Fintype.card_coe, nsmul_eq_mul] at h2
  refine h.trans ?_
  linarith

end

end ColdIsing.Mixing
