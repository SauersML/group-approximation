/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Full
public import HyperbolicLatticeCouplings.Taut.Lr.HasFixed

/-!
# Lattices with compact quotient have fixed points

The theorem of the file `Full`, in the form of `HasFixedLp`: discrete subgroups with compact
quotient of `Sp(n,1)`, `2 ≤ n`, have fixed points for the actions on `L ^ r` that come from an
action that preserves a measure.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Quaternion

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

theorem hasFixedLp_quaternion {n : ℕ} (hn : 2 ≤ n) {Γ : Subgroup (hypGroup ℍ[ℝ] n)}
    (hd : DiscreteTopology Γ)
    (hco : ∃ K : Set (hypGroup ℍ[ℝ] n), IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℝ} (hr : 2 < r)
    (hrn : r < rStar n) [Fact (1 ≤ ENNReal.ofReal r)] : HasFixedLp Γ H (ENNReal.ofReal r) :=
  fun _ _ _ _ _ _ _ π a hπ ha => exists_fixed_point_of_cocompact hn hd hco hr hrn π hπ a ha

end HyperbolicLatticeCouplings.Lib.Taut.Lr
