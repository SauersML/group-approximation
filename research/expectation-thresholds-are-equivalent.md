---
rg: 2
id: expectation-thresholds-are-equivalent
kind: claim
title: "Talagrand's conjecture holds: the integral and the fractional expectation threshold of an increasing family differ at most by a universal factor (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Integral and fractional expectation thresholds are equivalent*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Integral-and-fractional-expectation-thresholds-are-equivalent-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `X` be a finite nonempty set and `F` a nonempty family of subsets of `X`, not all of them, that contains with each set all larger ones. Let `q(F)` be the largest `p` in `[0, 1]` for which there is a family `G` of subsets such that each member of `F` contains a member of `G` and the sum of `p^{|S|}` over `S` in `G` is at most 1/2.
Let `q_f(F)` be the largest `p` for which there are weights `g(S)` in `[0, 1]` for all subsets `S` such that for each `H` in `F` the weights of the subsets of `H` add up to at least 1, and the sum of `g(S) p^{|S|}` is at most 1/2. Then `q(F) <= q_f(F) <= 25 · 512^4 · q(F)`.

In the words of `talagrand-discrete-convexity-conjecture-holds`, `q(F)` is the largest `p` for which `F` is `p`-small.

**The question it answers.** A conjecture of Talagrand. Let `ℓ` be the largest size of a minimal member of `F`, or 2 if that is larger. Let `p_c(F)` be the `p` for which a random subset, which contains each element independently with probability `p`, lies in `F` with probability 1/2. It satisfies `q(F) <= q_f(F) <= p_c(F)`, and it is at most a constant times `q_f(F) log ℓ` (Frankston, Kahn, Narayanan and Park) and also at most a constant times `q(F) log ℓ`
(Park and Pham).

**What it gives us.** For random subsets of a finite group. Let a finite group `G` act on `X` and preserve `F`, for example `X = G` with left translation and `F` the family of all `A` with `A K = G` for a fixed nonempty subset `K`. In the fractional problem one may average the weights over `G`, because its conditions are linear in `g` and are preserved by `G`; so `q_f(F)` is found among weights
that are constant on the orbits of the group on the subsets of `X`. By the theorem these weights give `q(F)` up to a universal factor.

**What it leaves open.** The best constant.
