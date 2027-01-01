/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Rings.Rising

/-!
# Order, the class `Rising` and the adjoint: the three statements of the frame

`Frame/Statement.lean` states what the growth rules in a box have to do with order and with the
measure.  Here the three statements are connected with their proofs: `KeepsRising` and `TestRises`
from `Rising.lean`, `AdjointRule` from `BoxAdjoint.lean`.

The methods are standard: a Markov chain with bounded rates is written as a mixture over the number
and the labels of the rings of Poisson clocks, and two starts are compared by letting the same
clocks ring for both.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth

/-- Growth rules, and products, keep the class `Rising`, uniformly in the box. -/
theorem keeps_rising : KeepsRising := by
  intro m r D t₀
  obtain ⟨D', h⟩ := keepsRising m r D t₀
  exact ⟨D', fun N a b p q k t F G _ _ hp hpr hq hqr hk hkr ht htt hF hG ↦
    h N a b p q k t F G hp hpr hq hqr hk hkr ht htt hF hG⟩

/-- Test functions are in the class `Rising`. -/
theorem test_rises : TestRises :=
  fun A z K _ ↦ testRises A z K

/-- Turning the time round exchanges the rates up and down, up to the growth of the measure. -/
theorem adjoint_rule : AdjointRule :=
  fun N m a b p q k t M F G hN hp hq hk ht hF hG ↦
    adjointRule N m a b p q k t M F G hN hp hq hk ht hF hG

end FiniteRangeExclusion.Growth
