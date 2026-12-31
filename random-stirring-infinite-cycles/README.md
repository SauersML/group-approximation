# Random stirring has infinite cycles from dimension three on

Put a particle on every point of the grid `Z^d`. Every edge has its own random clock of rate `1/2`, and when it rings, the two particles at its ends change places. After a time `β` the particles are permuted. Does this permutation have an infinite cycle when `β` is large? Up to now this was known from five dimensions on.

The answer is yes for every `d ≥ 3`, and all three theorems here are proved in Lean with no hypothesis beyond their statements. The third one rests on a port of the Lean proof that OpenAI published with the preprint *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (24 September 2026), changed from cycle weight two to cycle weight one.

## The theorems

* **Main theorems.** `RandomStirring.first_returns_negatively_dependent`, `RandomStirring.pin_test`, `RandomStirring.infinite_cycles`.
* `first_returns_negatively_dependent`: take a product of fixed permutations and independent random swaps of a finite set, a set `S`, and the first return map `σ` to `S`. For every `T ⊆ S` and `h ≥ 0`, `E ∏_{t∈T} h(σ t) ≤ ∏_{t∈T} E h(σ t)`.
* `pin_test`: for the stirring in a finite cube with time on a circle, the probability that all lines from a set `X` miss a set of pins (finitely many, possibly also the whole boundary at all times) is at most `r^|X|`, where `r` is the mean probability that a single line returns to `X` before it meets a pin.
* `infinite_cycles`: for every `d ≥ 3` there is `β₀` with, for all `β ≥ β₀`: the stirring on `Z^d` almost surely defines a permutation; the cycle of the origin is finite with probability at most `(5/β)^(10/11) < 1/4`; and almost surely there is an infinite cycle.

## What is new, and what is not

The method and almost all of the analytic work are those of the OpenAI preprint, and most of the Lean files under `RandomStirring/Heisenberg/` are OpenAI's, ported from [openai/math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/MathematicalPhysics/Heisenberg) at commit `0364b3e06d1c3b91010358658966a9ae79491f15` (Apache License 2.0; each file says so in its header, and LICENSE holds the licence). Those files concern a discrete model: the circle of time is cut into layers and each layer makes one swap with a small probability.

What this package adds:

* the inequality for first returns, and from it the pin test at weight one, which replaces the one step of the preprint that needs weight two (`Heisenberg/WeightOnePin.lean`);
* the change of weight from two to one in the ported files, and a version of the final pin bound for all large times instead of one (`PLAN.md` lists every change);
* the passage from the layers to independent Poisson clocks (`Bridge.lean`);
* the passage from cubes to `Z^d` and the zero-one law.

No claim is made that the inequality is new.

## Credit

* **B. Tóth**, Lett. Math. Phys. 28 (1993): the question is printed as Tóth's conjecture by Elboim and Sly.
* **O. Angel**, *Random infinite permutations and the cyclic time random walk* (2003): the conjecture for transient graphs and the problem for `Z^d`.
* **G. Alon and G. Kozma**, arXiv:1009.3723: call it wide open in `Z^3`.
* **D. Elboim and A. Sly**, arXiv:2211.17023: infinite cycles for `d ≥ 5`.
* **OpenAI**, [the preprint above](https://github.com/openai/math/tree/main/preprints/Spontaneous-magnetization-in-the-quantum-Heisenberg-ferromagnet-September-24-2026).
* Lean 4 and Mathlib, with the work of all their contributors.

## What is not covered

* The return estimate is proved for the discrete model only, which is what `infinite_cycles` needs. It is not stated or proved here in the continuous form of the written proof.
* The constant `β₀` is not explicit.
* Limits in law of products of swaps are not part of the first theorem.
* Whether there is a single critical time, dimension two, and the lengths of the cycles.
* No human expert has reviewed this work.

The written proof is in the repository SauersML/group-approximation, pages `research/random-stirring-has-infinite-cycles-from-dimension-three.md` and `research/random-stirring-infinite-cycles-proof.md`, and `papers/random-stirring/`. AI agents, directed by Sauers, wrote the argument, the Lean proof and this text.
