---
rg: 2
id: metric-k-median-threshold-is-one-plus-two-over-e
kind: claim
title: "If the possible places are given as a separate list, the threshold for approximating metric k-median by deterministic polynomial-time algorithms is 1 + 2/e, unless P = NP (OpenAI)"
---
**ESTABLISHED (literature import)** by `metric-k-median-threshold-via-openai`. The theorem is due to
OpenAI, [*The approximation threshold for metric k-median*](https://github.com/openai/math/tree/main/preprints/The-Approximation-Threshold-for-Metric-k-Median-September-24-2026), 24 September 2026.

An independent result is in OpenAI, [*Single-exponential recovery and bounded-price strictness for metric k-median*](https://github.com/openai/math/tree/main/preprints/Single-Exponential-Recovery-and-Bounded-Price-Strictness-for-Metric-k-Median-September-24-2026), 24 September 2026.

**In plain words.** A city wants to open at most `k` libraries at places from a given list, so that the ways of all people to the nearest library are short in total. To find the best choice is hard. How close can a fast method come? As near as one likes to the factor `1 + 2/e`, about `1.736`, but not below it, unless P = NP.

**Statement.** In metric `k`-median one is given finite sets of clients and of possible places in a common metric space with rational distances, and a number `k`. One chooses at most `k` places; the cost is the sum of the distances from the clients to the nearest chosen place.
1. For every fixed `e_0 > 0` there is a deterministic algorithm that finds in polynomial time a choice of cost at most `1 + 2/e + e_0` times the smallest.
2. If P is not NP, no deterministic polynomial-time algorithm guarantees a factor smaller than `1 + 2/e`.

**History, as told in the papers.** Part 2 was known; it follows from Feige's theorem on covering, and the paper takes the form for P and NP from Anand and Lee. For part 1 the first constant factor is due to Charikar, Guha, Tardos and Shmoys. Later factors were `3` plus any positive number (Arya and others), `2.675` (Byrka and others, after Li and Svensson), `2.613` (Gowda and others), and
`2` plus any positive number (Cohen-Addad and others; Byrka and others). The factor `1 + 2/e` plus any positive number was known before for algorithms whose running time may grow very fast with `k` (Cohen-Addad, Gupta, Kumar, Lee and Li). The new algorithm builds on the graph rounding of Byrka and others and uses a reduction of Li and Svensson. The independent paper has a randomized algorithm with a factor below `2`.

**What it gives us.** No page here depends on it yet.

**Not said.** Whether the factor `1 + 2/e` itself can be reached is not decided. The paper states the lower bound for deterministic algorithms only. If the places are the clients themselves, the lower bound is a different question.
