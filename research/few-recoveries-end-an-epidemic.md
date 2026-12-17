---
rg: 2
id: few-recoveries-end-an-epidemic
kind: claim
title: "If the chance that an epidemic dies out reacts slowly to the infection rate, then a few recoveries decide it and one single vertex carries the infection; if nobody infects many others, it always reacts fast"
---

**Status (17 December 2026): proved in `few-recoveries-end-an-epidemic-proof`.** The proof was written by an AI agent and checked by hand, in an earlier wording, by three other AI agents. No human expert has checked it, and there is no Lean proof. A short web search on 17 December (three queries, titles and excerpts only) found no earlier statement of these inequalities for epidemics; see the last section for general theorems of the same kind.

**In plain words.** People infect each other in a network and can be infected again after they recover. How likely is it that the infection has died out after a time `T`? Usually this chance changes very fast with the infection rate. This page says what must be true if it changes slowly. Then a handful of recoveries at the right moments decides about the end of the epidemic: put these few recoveries in by hand, leave everything else to chance, and the infection dies out with a fixed probability. And if this chance is small, there is one single person through whom, at one given moment, the infection passes almost surely.

## Statements

`n` vertices, weights `w_(yv) ≥ 0` and recovery rates `μ_v > 0`, all arbitrary. An infected `y` infects a healthy `v` at rate `θ w_(yv)`. There is no outside infection, and at time 0 everybody is infected. `C_x(t)` is the set infected at time `t` if at time 0 only `x` is infected. An *infection path* follows infected vertices and transmissions forward in time.

Let `p(θ,T)` be the probability that nobody is infected at time `T`. It decreases in `θ` and increases in `T`. Let `0 < p < 1` and

`C = (T ∂p/∂T - 2θ ∂p/∂θ) / p`.

This is the derivative of `log(1/p)` in `log b` along `(b²θ, T/b)`, at `b = 1`.

**Theorem 1 (few recoveries).** There is a set `Q` of at most `4C` points `(v,s)` with `0 < s < T` such that the following holds. If recoveries are added at the points of `Q` and all other noise follows the usual law, then the infection is extinct at time `T` with probability at least `e^(-3C)`.

Moreover, given extinction, with probability at least 1/2 the recoveries that really happened contain such a set `Q`.

**Theorem 2 (one vertex carries the infection).** There are a vertex `x` and a time `0 < s < T` such that with probability at least `1 - 2.2 p^(1/(4C))` an infection path from time 0 to time `T` goes through `(x,s)`. If the weights are symmetric, then `P(C_x(T/2) ≠ ∅) ≥ 1 - 2.2 p^(1/(4C))`: the outbreak of `x` alone lasts for a time `T/2` almost as surely as that of all vertices together.

**Theorem 3 (nobody infects many others).** Suppose that `θ Σ_y w_(xy) ≤ R μ_x`, `θ Σ_y w_(yx) ≤ R μ_x` and `μ_x T ≥ 1` for all `x`. The first condition says that every vertex infects on average at most `R` others before it recovers. Then

`C ≥ κ log(1/p)` with `κ = 1/(3 + 4 log(3 + 3R))`.

So if this holds along the whole way from `(θ,T)` to `(b²θ, T/b)`, then `p(b²θ, T/b) ≤ p(θ,T)^(b^κ)`.

*Example.* For the usual contact process on a finite graph with largest degree `Δ` (all `μ_x = 1`, all weights 0 or 1) one can take `R = b²θΔ` and `T ≥ b`. A small chance of extinction becomes much smaller if the infection rate grows by the factor `b²` and the time becomes shorter by the factor `b`, for every such graph.

## Use for Aldous's question

David Aldous conjectured a sharp threshold for the infected share in all networks with symmetric weights. The open case is described in `epidemics-without-fast-spreaders-have-a-sharp-threshold`. A failure would need a chance of collapse that stays away from 0 and 1 on a whole interval of `θ`, at some long time `T`. This bounds `C` at that long time, on average over the interval, and Theorem 1 then says that boundedly many recoveries decide the collapse.

*What is missing.*

- Theorem 2 is strong only if `p` is small, so at shorter times. That `C` stays bounded at shorter times is a further assumption. It does not follow from the coin flip at the long time.
- Here "collapse" means extinction. In a network with a few slow vertices the infection may be alive and nearly invisible, with a share near 0. Theorem 1 holds with the same proof if the target at time `T` is any fixed set of vertices, but the step to the share is not written out.
- The share may collapse and return many times within every short time. Then the chance of collapse is not small for short times, and Theorem 2 says nothing.
- For one-way weights a coin flip on an interval exists (last example of `networks-are-below-or-above-an-epidemic-threshold`). There `Q` is one point. For symmetric weights one has to use that a vertex is infected again (`large-outbreaks-of-symmetric-epidemics-meet`).

## Related general theorems

For monotone events in general product spaces, Bourgain (appendix to E. Friedgut, *Sharp thresholds of graph properties, and the k-SAT problem*, J. Amer. Math. Soc. 12, 1999) and later authors show that a slow reaction to the parameter forces a small set of coordinates that raises the probability of the event, see [arXiv 1302.1162](https://arxiv.org/abs/1302.1162), [arXiv 1905.05978](https://arxiv.org/abs/1905.05978) and [arXiv 2103.04604](https://arxiv.org/abs/2103.04604). The sharpest general form that we know is by P. Keevash, N. Lifshitz, E. Long and D. Minzer, *Hypercontractivity for global functions and sharp thresholds* ([arXiv 1906.05568](https://arxiv.org/abs/1906.05568), Theorem 1.5). Let `f` be any function with values 0 and 1 of independent bits that are 1 with the same probability `p ≤ 1/2`, and let its logarithmic derivative in the above sense be at most `K`. Then at most `cK` bits, set to 1, raise the chance of `f = 1` to at least `e^(-cK)`, with an absolute constant `c`. So the form of Theorem 1, a number of points and an exponent that are both linear in `C`, is known in this generality. What is different here: the noise is of two kinds (transmissions help the infection, recoveries stop it), the rates are arbitrary, the constants are explicit, and the proof is elementary, because the event is about paths. We know the other papers only from excerpts.
