# Random stirring has infinite cycles from dimension three on (conditional)

Put a particle on every point of the grid `Z^d`. Every edge has its own random clock of rate `1/2`, and when it rings, the two particles at its ends change places. After a time `β` the particles are permuted. Does this permutation have an infinite cycle when `β` is large? Up to now this was known from five dimensions on.

**The third theorem here is conditional.** It answers the question for every `d ≥ 3` *given* one estimate taken from a preprint of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (24 September 2026). That estimate is **not proved in Lean here**, and it is not a theorem printed in the preprint in this form: the preprint treats cycles of weight two, and the estimate is its Sections 4 to 7 with weight one, as described in the written proof. The first two theorems are unconditional.

## The theorems

* **Main theorems.** `RandomStirring.first_returns_negatively_dependent`, `RandomStirring.pin_test`, `RandomStirring.infinite_cycles`.
* `first_returns_negatively_dependent`: take a product of fixed permutations and independent random swaps of a finite set, a set `S`, and the first return map `σ` to `S`. For every `T ⊆ S` and `h ≥ 0`, `E ∏_{t∈T} h(σ t) ≤ ∏_{t∈T} E h(σ t)`.
* `pin_test`: for the stirring in a finite cube with time on a circle, the probability that all lines from a set `X` miss a set of pins (finitely many, possibly also the whole boundary at all times) is at most `r^|X|`, where `r` is the mean probability that a single line returns to `X` before it meets a pin.
* `infinite_cycles` (conditional on `ReturnEstimate d`): there is `β₀` with, for all `β ≥ β₀`: the stirring on `Z^d` almost surely defines a permutation; the cycle of the origin is finite with probability at most `(5/β)^(10/11) < 1/4`; and almost surely there is an infinite cycle.

## The hypothesis `ReturnEstimate d`

There are `L ≥ 1` and `p₀ < 1/4` such that for all `0 < p ≤ p₀`, `β ≥ 5 p^(-11/10)`, every cube, every finite set of times with gaps at most `p^(4d)/β` (times are divided by `β`), every set of pins `E` made of the boundary and of points at these times, and every nonempty sparse set `X` off `E` at one of these times: **if** sparse sets miss the pins `E ∪ X` with probability at most `p` to their size, **then** the mean probability that a line from `X` returns to `X` before it meets `E` is at most `p`. Sparse means: every ball of radius `ρ` has at most `L (1+ρ)^(1/100)` points. The written proof asserts the stronger bound `o(p)`.

## What is new, and what is not

The method and almost all of the analytic work are those of the OpenAI preprint. The written proof adds the inequality for first returns, which replaces the one step of the preprint that needs weight two, and the passage from cubes to `Z^d`. These parts, and the induction over pins, are what is proved here. No claim is made that the inequality is new.

## Credit

* **B. Tóth**, Lett. Math. Phys. 28 (1993): the question is printed as Tóth's conjecture by Elboim and Sly.
* **O. Angel**, *Random infinite permutations and the cyclic time random walk* (2003): the conjecture for transient graphs and the problem for `Z^d`.
* **G. Alon and G. Kozma**, arXiv:1009.3723: call it wide open in `Z^3`.
* **D. Elboim and A. Sly**, arXiv:2211.17023: infinite cycles for `d ≥ 5`.
* **OpenAI**, [the preprint above](https://github.com/openai/math/tree/main/preprints/Spontaneous-magnetization-in-the-quantum-Heisenberg-ferromagnet-September-24-2026).
* Lean 4 and Mathlib, with the work of all their contributors.

## What is not covered

* The return estimate, as said above.
* Limits in law of products of swaps are not part of the first theorem.
* Whether there is a single critical time, dimension two, and the lengths of the cycles.
* No human expert has reviewed this work.

The written proof is in the repository SauersML/group-approximation, pages `research/random-stirring-has-infinite-cycles-from-dimension-three.md` and `research/random-stirring-infinite-cycles-proof.md`, and `papers/random-stirring/`. AI agents, directed by Sauers, wrote the argument, the Lean proof and this text.
