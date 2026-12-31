/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.Defs
import RandomStirring.Yard
import RandomStirring.PinTest
import RandomStirring.Main

/-!
# Random stirring: the proved theorems
-/

@[expose] public section

open MeasureTheory
open Equiv (Perm)

namespace RandomStirring

theorem first_returns_negatively_dependent {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (g : Fin M → Perm V) (a b : Fin M → V) (w : Fin M → ℝ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1)
    (S T : Finset V) (hTS : T ⊆ S) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ∑ ω, coinProb w ω * ∏ t ∈ T, h (firstReturn (yardPerm g a b ω) S t) ≤
      ∏ t ∈ T, ∑ ω, coinProb w ω * h (firstReturn (yardPerm g a b ω) S t) :=
  yard_negdep g a b w hw S T hTS h hh

theorem pin_test (d : ℕ) (β : ℝ) (N : ℕ) (F : Finset (Box d N × ℝ))
    (hF : ∀ q ∈ F, q.2 ∈ Set.Ico (0 : ℝ) 1) (E : Set (Box d N × ℝ))
    (hE : E = ↑F ∨ E = boundary d N ∪ ↑F) (τ : ℝ) (hτ : τ ∈ Set.Ico (0 : ℝ) 1)
    (X : Finset (Box d N)) (hX : X.Nonempty) (hXE : ∀ x ∈ X, (x, τ) ∉ E) :
    (stirLaw d β).real {ω | ∀ x ∈ X, Misses ω N E (x, τ)} ≤
      meanReturn d β N E τ X ^ X.card :=
  pin_test_proof β F hF E hE τ hτ X hX hXE

theorem infinite_cycles (d : ℕ) (hd : 3 ≤ d) (H : ReturnEstimate d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (∀ᵐ ω ∂stirLaw d β, ∃ σ : Perm (Site d), ∀ x y, Carries ω x 0 y ↔ y = σ x) ∧
      (stirLaw d β).real {ω | (cycleOf ω 0).Finite} ≤ (5 / β) ^ ((10 : ℝ) / 11) ∧
      (5 / β) ^ ((10 : ℝ) / 11) < 1 / 4 ∧
      ∀ᵐ ω ∂stirLaw d β, ∃ x : Site d, (cycleOf ω x).Infinite :=
  infinite_cycles_proof d hd H

end RandomStirring
