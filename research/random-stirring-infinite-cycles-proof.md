---
rg: 2
id: random-stirring-infinite-cycles-proof
kind: route
title: "Run the proof for cycles of weight two (OpenAI) with weight one; only the pin test needs a new proof, and it follows from negative dependence of first returns"
target: random-stirring-has-infinite-cycles-from-dimension-three
requires: [first-returns-of-random-swaps-are-negatively-dependent, quantum-heisenberg-ferromagnet-magnetizes]
---

**What this rests on.** [H] = OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*, 24 September 2026; numbers of sections, lemmas and formulas are those of [H]. Used is not only its theorem but its proof, Sections 2 to 7. Several AI agents with no part in the reduction have read it, in an earlier wording, against these sections; two of them followed the arguments of [H] themselves, Section 6 included, and found no wrong step. One of them also tested steps 2 and 3 and the return identities (4.11) and (4.16) exactly on 2679 small networks. **Least sure:** [H] itself. Careful reading is not a referee's report.

## Setting

As in [H], with one slot per site and weight 1 in place of 2 for every cycle. Then there is no change of measure: for every set `D` of pins the law `P_D` is the law `P_b` of the independent clocks. `B_D` is the set of slot-time points on cycles that miss `D`. `D_0` is the set of all boundary points of the cube at all times.

## Proof

**1. Counting marks (Lemma 2.4).** For weight 1 the mean number of `n`-tuples of distinct marks is that of a Poisson process. So (2.9) holds with factor 1 in place of `2^n`.

**2. Pin test (Proposition 3.1).** *Let `E` be a finite set of pins, or a finite set together with `D_0`, let `T` be a set of `m ≥ 1` points at one time, disjoint from `E`, and let `r` be the mean over `i ∈ T` of the probability that the line from `i` returns to `T` before it reaches `E`. Then `P(T ⊆ B_E) ≤ r^m`.*

For finite `E` cut the time circle at time 0 and at all times that occur in `E ∪ T`, as in Section 3.2, and let `V` be the union of one copy of the cube for every cut. Going from each cut to the next defines a random permutation of `V`. It is a limit in law of products of fixed permutations and independent random swaps (Lemma 3.4, second part). Its first return map `σ` to `E ∪ T` sends each pin to the next pin. By (3.3) `{T ⊆ B_E} = {σ(T) = T}`, and `r` is the expected share of points of `T` with `σ(i) ∈ T`. So Corollary 1 of `first-returns-of-random-swaps-are-negatively-dependent` gives the bound. The passage from finite sets of boundary cuts to `D_0` is the one at the end of Section 3.3, with all weights equal to 1.

**3. Exposed cycles (Proposition 4.1).** In (4.3) to (4.5) replace `2^{c_A}` by 1. The identity behind (4.5) becomes `1 = Σ_A 1_{F_A} 1_{G_P}`: exactly one `A` is the set of labels of all cycles that miss `P`. The conditional law of the rest is `Q_a( · | G_P)`, as before; it never contained the weight.

**4. Lemma 4.2, Proposition 4.3, Lemmas 4.4 and 4.5** speak only about `Q_a` and `Q_a( · | G_P)`, so they stay as they are. Where (4.11) and (4.16) average over the exposures, the outer law is the one of step 3, without the factor `2^{c_A}`.

**5. Sections 5 to 7** use the law of the pins only through the induction hypothesis (5.4), Lemma 2.4, Proposition 4.1 and Lemma 4.5. In detail: Lemma 5.1 uses Lemma 2.4 twice, and its bounds become smaller. Lemma 7.2 uses it for the actual marks, mixed with fresh ones; the factor `1 + 1/2` for each step becomes `1/2 + 1/2`. (7.2) uses Lemma 4.5. The mean values such as (7.12) follow from these. Everything else, and all of Section 6, holds for each fixed exposure and contains no law. So for a sparse set `T`, if (5.4) holds for the pins `E ∪ T`, then `r ≤ ε(p)` with `ε(p) = o(p)`, see (7.25).

**6. Closing the induction (Section 7.5).** Choose `p_* < 1/4` such that `ε(p) ≤ p` and the other final requirements of 7.5 hold for all `0 < p ≤ p_*`. Then step 2 gives `P(T ⊆ B_E) ≤ ε(p)^m ≤ p^m`. As in Theorem 7.5 it follows by induction on the number of grid points without a pin: for `0 < p ≤ p_*`, `β ≥ 5p^{−11/10}` and every cube, the cycle of a given point at time 0 misses the boundary of the cube with probability at most `p`.

**7. From cubes to `Z^d`.** All lines on `Z^d` exist almost surely: each is a walk whose jumps have a bounded rate, and there are countably many starting points. The same holds for the lines followed backwards, so `σ_β` is a permutation. Let `Λ_N = [−N,N]^d`. Follow the line of the origin in the stirring on `Z^d` until it closes or first reaches a site of the inner boundary of `Λ_N`. Until then it uses only clocks on edges inside `Λ_N`, so the probability that it reaches the boundary is the same as in the cube, at least `1 − p`. In a finite time the line makes finitely many jumps in each round almost surely, and each jump changes the maximum norm by at most 1. So these events decrease in `N`, and their intersection has probability at least `1 − p`. If the cycle of the origin is finite, its line runs through finitely many rounds and stays in a bounded set almost surely, so it misses the boundary of `Λ_N` for large `N`. Hence the cycle is infinite with probability at least `1 − p`.

With `p = p_*` and `β_0 = 5p_*^{−11/10}` this is the first part of the theorem. For `β ≥ β_0` one may also take `p = (5/β)^{10/11}`, since then `p ≤ p_*` and `β = 5p^{−11/10}`. This gives the bound for a finite cycle.

**8. Almost surely.** Fix a time `β ≥ β_0`. Whether `σ_β` has an infinite cycle depends only on the clocks and does not change when the grid is shifted. Put the clocks of the `d` edges from `x` to `x+e_1, …, x+e_d` together as one entry at `x`. These entries are independent and have the same law, and a shift moves all of them together. So the shifts act ergodically, and the event has probability 0 or 1. By step 7 it is not 0. (That this probability is 0 or 1 is known for every graph on which the stirring is well defined: Angel, *Random infinite permutations and the cyclic time random walk*, 2003.) ∎

## Remarks

* `β_0` depends on the dimension only through the constants of [H].
* In step 2 less would do: a bound `(C r)^{cm}` with one constant `C` and `c > 1000/1089`, by the exponents in (7.24).
