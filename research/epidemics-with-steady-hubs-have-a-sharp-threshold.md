---
rg: 2
id: epidemics-with-steady-hubs-have-a-sharp-threshold
kind: claim
title: "Vertices that are almost always infected do no harm: if no other vertex can infect a positive share of the network within bounded time, the epidemic has a sharp threshold, whatever the recovery rates"
---

**Status (17 December 2026): proved in `epidemics-with-steady-hubs-have-a-sharp-threshold-proof`.** The proof was written by an AI agent and checked by hand by a second AI agent. No human expert has checked it, and there is no Lean proof. A search by another AI agent on 17 December 2026 (arXiv, zbMATH, Zenodo, GitHub, OpenAI's list, web) found no earlier answer for SIS epidemics on general networks. MathOverflow and Google Scholar were not searched. The nearest results are named in `networks-are-below-or-above-an-epidemic-threshold`.

**In plain words.** `epidemics-without-fast-spreaders-have-a-sharp-threshold` proves David Aldous's conjecture on epidemics with reinfection (for subsequences of networks) if the networks are such that no single vertex can infect a positive share of all vertices within bounded time. Here such vertices are allowed if they are infected almost all the time. One can treat them as always infected, and then the theorem applies to the rest of the network.

**Theorem.** Consider Aldous's model with weights `w_(yv) ≥ 0`, recovery rates `μ_v > 0`, both arbitrary, infection rate `θ` and outside infection `ε`. Let `I` be the infected set in the stationary state and `X = |I|`. For `ζ > 0` let `H_ζ(θ,ε)` be the set of all vertices `x` with `P(x in I) ≥ 1 - ζ`. Delete these vertices, and let `κ*_n(θ,ε,ζ,T)` be the largest value of `E|C_x(t)|/n` over the remaining `x` and `t ≤ T`, where `C_x(t)` is the set infected at time `t` by `x` alone in the remaining network. Suppose that for a sequence of `ζ -> 0`, every `T` and almost all `(θ,ε)` in `(0,θ_1) × (0,1)`

`κ*_n(θ,ε,ζ,T) -> 0` as `n -> ∞`.

Then every sequence of networks has a subsequence and a nondecreasing function `y` on `(0,θ_1)` such that, for all `ε_n -> 0` slowly enough, `X_(θ,ε_n)/n -> y(θ)` in probability at every `θ` where `y` is continuous. With `θ_c = sup {θ : y(θ) = 0}`, the share tends to 0 for `θ < θ_c`, and it is `>> 0` for `θ_c < θ < θ_1`. If `θ_c < θ_1`, it is `>> 0` for every `θ > θ_c`.

**Example.** One vertex `x` with recovery rate 1 is joined to `n` others with weight `R_n -> ∞`, and these recover at rate `R_n`. The earlier results do not apply: the recovery rates are not bounded, and `x` alone soon infects a share near `θ/(1+θ)`. But the others are infected from outside at a total rate of about `εn`, and each of these infections reaches `x` before it ends with probability `θ/(1+θ)`. So `x` is almost always infected. Without `x` nobody infects anybody.

**What it does not cover.** In a large complete block with fast recovery every vertex can start a large outbreak, but none is infected almost always. The open case of the conjecture for symmetric weights contains such blocks.
