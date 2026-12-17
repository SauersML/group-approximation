/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BurtonKechris324.Main

/-!
# Burton and Kechris, Problem 3.24: the answer is no

`problem_3_24` is the compared theorem of the file `Challenge`. Its three parts are
`IsCounterexample.not_problem324`, `isCounterexample_of_surjective` and
`isCounterexample_freeGroup`.

The steps of the proof, by file:

* `Counting`: a function with finite support that is almost invariant under a ping-pong has little
  mass on the two sets that play. No measure theory.
* `Walsh`, `Trig`: systems of characters with the values `1` and `-1`, and the passage from weak
  containment to coefficients.
* `Dual`, `Induced`: the action on the dual group and the characters of the co-induced action.
* `PingPong`: two shears of `𝔽₂[t]³`.
* `IntMean`: an invariant mean on the integers.
* `PullBack`: counterexamples pull back along surjective homomorphisms.
* `Main`: the examples and the conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

/-- **Burton and Kechris, Problem 3.24.** The answer is no. For every countable group `F` that
maps onto `SL₃(𝔽₂[t])` there is a counterexample with `Δ = F × ℤ` and `Γ = F × 1`, a normal
subgroup of infinite index. In particular there is one for the free group of countable rank. -/
theorem problem_3_24 :
    ¬ Problem324 ∧
      (∀ (F : Type) [Group F] [Countable F]
        (q : F →* Matrix.SpecialLinearGroup (Fin 3) (Polynomial (ZMod 2))), Function.Surjective q →
          IsCounterexample (F × Multiplicative ℤ) (firstFactor F)) ∧
      IsCounterexample (FreeGroup ℕ × Multiplicative ℤ) (firstFactor (FreeGroup ℕ)) :=
  ⟨isCounterexample.not_problem324, fun F _ _ q hq => isCounterexample_of_surjective F q hq,
    isCounterexample_freeGroup⟩

end BurtonKechris324
