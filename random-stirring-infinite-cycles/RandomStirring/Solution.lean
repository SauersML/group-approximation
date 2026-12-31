/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.Defs
import RandomStirring.Yard

/-!
# Random stirring: the proved theorems
-/

@[expose] public section

open Equiv (Perm)

namespace RandomStirring

theorem first_returns_negatively_dependent {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (g : Fin M → Perm V) (a b : Fin M → V) (w : Fin M → ℝ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1)
    (S T : Finset V) (hTS : T ⊆ S) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ∑ ω, coinProb w ω * ∏ t ∈ T, h (firstReturn (yardPerm g a b ω) S t) ≤
      ∏ t ∈ T, ∑ ω, coinProb w ω * h (firstReturn (yardPerm g a b ω) S t) :=
  yard_negdep g a b w hw S T hTS h hh

end RandomStirring
