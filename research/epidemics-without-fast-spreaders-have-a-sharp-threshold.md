---
rg: 2
id: epidemics-without-fast-spreaders-have-a-sharp-threshold
kind: claim
root: true
title: "If no single vertex can infect a positive share of the network within bounded time, the infected share is not random in the limit, whatever the recovery rates; so there is a sharp threshold"
---

**Status (17 December 2026): open claim. A written proof exists, [`research/artifacts/drafts-1217/epidemics-without-fast-spreaders-have-a-sharp-threshold-draft.md`](artifacts/drafts-1217/epidemics-without-fast-spreaders-have-a-sharp-threshold-draft.md), by an AI agent; nobody but its author has read it.** Until somebody else has read it, nothing on this page is proved.

**In plain words.** `networks-are-below-or-above-an-epidemic-threshold` answers a conjecture of David Aldous on epidemics with reinfection under one assumption, (T): most vertices recover at a bounded rate. Here there is no assumption on the recovery rates at all. Instead we assume that a single infected vertex cannot infect, on average, a positive share of all vertices within a bounded time. Then the infected share is even close to a fixed number, and the sharp threshold follows.

**Claim.** Consider Aldous's model with weights `w_(yv) ≥ 0`, recovery rates `μ_v > 0` and outside infection `ε`. Let `C_x(t)` be the set infected at time `t` by `x` alone. Suppose that `max_x max_(t ≤ T) E|C_x(t)|/n -> 0` for all fixed `T` and all `θ < θ_1`. Then every sequence of networks has a subsequence and a nondecreasing function `y` on `(0,θ_1)` such that, for all `ε_n -> 0` slowly enough, `X_(θ,ε_n)/n -> y(θ)` in probability at every `θ` where `y` is continuous. With `θ_c = sup {θ : y(θ) = 0}`, the share tends to 0 for `θ < θ_c`, and it is `>> 0` for `θ_c < θ < θ_1`.

**When the assumption holds.**

- If every vertex has total outgoing weight `o(log n)`. Then it holds for all `θ`.
- For symmetric weights, if the largest eigenvalue of `θW - diag(μ)` is at most `o(log n)` for all `θ < θ_1`.

**Idea.** Follow the expected final share while time runs. It changes only when something happens to one vertex, and by the assumption each change is small. The sum of all changes is, on average, at most twice `θ ∂g/∂θ + ε ∂g/∂ε`, where `g` is the mean share. As `g` lies between 0 and 1, this is bounded for most `θ` and `ε`. Many small steps with a bounded sum give a small variance.

## What is left of Aldous's question

Networks for which most recovery rates are not bounded **and** some vertex infects a positive share within a bounded time. For symmetric weights this is open. For one-way weights the conclusion can fail.

## Attempts at the remaining case (symmetric weights)

- **No coin flip at any fixed `θ`.** The plan was to show that the variance of the share vanishes for every `θ`, through the vertices that many backward clusters enter first. It cannot work in this form: a complete block whose rates are multiplied by a very large factor, together with one slow vertex joined to it, should flip a coin at one special `θ`. (This example is a heuristic.) The plan may still work if the vertices recover at rates `o(n)`.
- **A 0-1 law on the time scale of the infected vertices.** It shows that the state changes rarely on this scale, but the coin may live on a longer scale.
- **Counting pivotal events.** This gives the claim above. In the remaining case it shows only this: if the coin flip occurs for many `θ`, then with positive probability there is a moment at which a positive share of the network depends on one single vertex. What is missing: for symmetric weights, such a vertex is infected again at once, or the chance of such a moment changes by a large factor when `θ` changes a little.
