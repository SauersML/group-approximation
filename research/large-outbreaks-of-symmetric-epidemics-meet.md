---
rg: 2
id: large-outbreaks-of-symmetric-epidemics-meet
kind: claim
title: "In a symmetric network two independent outbreaks that are surely large have a common vertex with probability near one; so a person whose outbreak is surely large is infected again after recovering"
---

**Status (17 December 2026): proved in `large-outbreaks-of-symmetric-epidemics-meet-proof`.** The proof was written by an AI agent and checked by hand by a second AI agent; Proposition 5 was found by that reader and checked by the author. No human expert has checked it, and there is no Lean proof. A short web search on 17 December (one query, titles and excerpts only) found no earlier statement of Theorem 1.

**In plain words.** In an epidemic with reinfection, let one person `x` infect others, and let `x` recover. Will the others infect `x` again? If the strengths of the contacts are symmetric, then the people whom `x` has reached and the people who will reach `x` are two independent random groups with the same law. We show: if such a group is large with probability near one, then two independent copies have a common member with probability near one. So `x` is infected again. It is not enough that the group is large on average. The two copies could then both be small, or live in different halves of the network.

**Setting.** `n` vertices, symmetric weights `w_(xy)`, arbitrary recovery rates `μ_v > 0`, infection rate `θ`, no outside infection. `C_x(t)` is the set infected at time `t` by `x` alone. A random set `S` is *positively associated* if two events that are decreasing in `S` are never negatively correlated.

**Theorem 1.** Let `S, S'` be independent, positively associated random subsets of a set of `n` elements with the same law, and let `c = P(S ∩ S' = ∅) > 0`. Let `0 < κ < 1` and let `k ≥ (1/κ) log(1/κ)` be a whole number. Then `P(|S| ≤ 5κn) ≥ (c/2) (c/(6k))^k`.

So for every `δ > 0` there is a function `ψ_δ` with `ψ_δ(q) -> 0` as `q -> 0`, such that `P(|S| ≤ δn) ≤ q` implies `P(S ∩ S' = ∅) ≤ ψ_δ(q)`. It does not depend on `n`.

**Corollary 2 (return).** If `P(|C_x(t)| ≤ δn) ≤ q`, then `P(x in C_x(2t)) ≥ 1 - ψ_δ(q)`.

**Propositions 4 and 5 (quick return).** The same holds for infections of `x` during a window that is short compared with `1/μ_x`. So it is rare that `x` recovers and then stays healthy for a time that is not short in this sense, although it was infected during a certain short window before. The exact statement is on the proof page.

**Theorem 6 (flows).** For a whole number `m ≥ 1` let `K_m(t)` be the largest number of infection paths from time 0 to time `t` with different first and different last vertices, such that every point of space and time lies on at most `m` of them. Let `f_m(t) = E K_m(t)/n`. Then `f_m(2t) ≥ f_m(t)²`. Suppose moreover that, starting with everybody infected, the infected share at time `t/b` and infection rate `b²θ` is at most `δ` with probability at least `c`, for some `b > 1`. Then at rate `θ`, for all `j ≥ 0`,

`f_m(t/2^j) ≤ max( 2δ, 4m/(c n log b) )^(1/2^j)`.

**Use.** These are tools for the open case of Aldous's conjecture on epidemics with reinfection, see "What is left" in `epidemics-without-fast-spreaders-have-a-sharp-threshold`. They exclude that one *given* recovery ends a surely large outbreak. They do not exclude that a recovery at a random moment of a long time does so, and they say nothing if the outbreak from `x` dies early with a fixed positive probability. In a large complete block, for example, this is the case for every single vertex.
