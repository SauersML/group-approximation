/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/CoInduction/Main.lean` in the repository
SauersML/group-approximation (commit 00b98d18d).
-/
module

public import BurtonKechris324.Main

/-!
# Burton and Kechris, Problem 3.24: the answer is no

`problem_3_24` is the compared theorem of `BurtonKechris324/Challenge.lean`. The second half is
`counterexampleOfInfiniteIndex` in `BurtonKechris324/Main.lean`. The first half follows from the
same example, with an arbitrary choice of representatives.

The steps of the proof, by file:

* `Counting`: a function with finite support that is almost invariant under a ping-pong has little
  mass on the two sets that play. No measure theory.
* `Walsh`, `Trig`: systems of characters with the values `1` and `-1`, and the passage from weak
  containment to coefficients.
* `Dual`, `Induced`: the action on the dual group and the characters of the co-induced action.
* `PingPong`: two shears of `𝔽₂[t]³`.
* `IntMean`: an invariant mean on the integers.
* `Main`: the example and the conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

/-- **Burton and Kechris, Problem 3.24.** The answer is no, and there is a counterexample in
which `Γ` is a normal subgroup of infinite index. -/
theorem problem_3_24 : ¬ Problem324 ∧ CounterexampleOfInfiniteIndex := by
  refine ⟨fun h => ?_, counterexampleOfInfiniteIndex⟩
  have hout : IsSection Γ (Quotient.out : Δ ⧸ Γ → Δ) := fun c => QuotientGroup.out_eq' c
  have := infinite_Γ
  exact not_containedInCoinduced hout
    (h Δ (TwoDual A) (haar A) haar_singleton Γ Quotient.out hout actsAmenably)

end BurtonKechris324
