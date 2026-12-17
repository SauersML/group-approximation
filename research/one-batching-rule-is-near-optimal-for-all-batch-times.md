---
rg: 2
id: one-batching-rule-is-near-optimal-for-all-batch-times
kind: claim
root: true
title: "For randomly arriving tasks that are served in batches, one explicit rule is within a constant factor of the best rule, whatever the batch times and the waiting costs are"
---

**OPEN, as far as we know.** The title is the statement that is asked about; nobody has proved or refuted it, as far as we know. Asked by David Aldous, posted in March 2009 on his list of open problems: [Bacon and eggs: task scheduling into batches](https://www.stat.berkeley.edu/~aldous/Research/OP/bacon.html). On the [list](https://www.stat.berkeley.edu/~aldous/Research/OP/index.html) it has the number 1.8, so making the question precise is part of the work. Nothing is proved on this page, and it has no route.

**In plain words.** Cooking bacon and eggs together takes less time than cooking one after the other. Tasks arrive at random, and waiting costs money. When the cook is free, which of the waiting tasks should go into the next pan? The best rule may be very complicated. Is there a simple one that is never worse than a fixed factor?

## The question

* Tasks arrive as a Poisson process of rate 1. Each task has a random type, uniform on `[0,1]`.
* A set `B` of tasks, served as one batch, takes a fixed time `S(B)`. For disjoint non-empty `A` and `B`: `0 < S(A) < S(A ∪ B) < S(A) + S(B)`.
* When a batch is finished, the scheduler chooses the next batch from the waiting tasks, without knowledge of the future.
* A task of type `a` costs `c(a)` per unit time, from its arrival until its batch is finished.

Let `W` be the long-run average cost per unit time of a rule, and `W_*` the minimum over all online rules. Assume that `W_*` is finite.

**Is there an explicit rule, depending on `S` and `c`, and one constant `C`, such that `W < C W_*` for all `S` and all `c`?**

**What has to be made precise.** Aldous's page does not define "explicit". Without a definition the question is empty: a rule that reaches the minimum gives `C = 1`. An answer must therefore say which rules count as explicit.

## What is known

* **Stability of the simplest rule.** D. Aldous, M. Miyazawa and T. Rolski, [On the stability of a batch clearing system with Poisson arrivals and subadditive service times](https://escholarship.org/uc/item/7gn3r2vp), J. Appl. Probab. 38 (2001), 621–634, study the rule that always serves everything that is waiting. Let `ρ` be the limit of `E S(all arrivals in [0,t]) / t`. The system is stable exactly if `ρ < 1` and a single task has finite mean service time. Aldous's problem page adds that for `c = 1` this rule has finite `W` whenever any rule does. This is about finiteness. It does not compare `W` with `W_*`.
* **The border case without any saving.** If `S(A ∪ B) = S(A) + S(B)`, batches bring nothing, and this is the classical single-server queue with several types of customers. With finitely many types the best rule is known from textbooks (D. R. Cox and W. L. Smith, *Queues*, 1961): serve first the type with the largest `c(a)/S({a})`. The question excludes this case by its strict inequality, but comes as close to it as one likes.
* **Aldous's own guess:** simple rules should do in light and in heavy traffic, and the difficulty should lie in between.

## Near by, but not an answer

In these papers a service costs money; in Aldous's question it blocks the server for a time.

* T. Lu, R. Ren and S. Liu, [Online Network Design with Additive Delays and Poisson Arrivals](https://arxiv.org/abs/2611.13859), November 2026: constant factors for Poisson arrivals with known rates, for three special costs (facility location, trees with several roots, a moving server on a tree).
* [Online Multi-level Aggregation with Delays and Stochastic Arrivals](https://arxiv.org/abs/2404.09711), 2024.
* [Dynamic Batching of Online Arrivals to Leverage Economies of Scale](https://arxiv.org/abs/2309.16911), 2023: waiting time plus processing cost.

Processing times do appear in T. Lu, R. Ren and S. Liu, [Online Network Design with Batch Processing](https://arxiv.org/abs/2611.33678), November 2026. There every job has its own time, the longest one in the batch decides when the next batch can start, and arrivals are arbitrary.

## What is open

* A definition of "explicit" under which the question has content.
* The question itself, already for `c = 1`: whether any explicit rule has `W/W_*` bounded over all `S`.

## Attempts

None. We only searched, on 16 December 2026, with web searches and one look at a public list of attempted problems. We read abstracts and search excerpts, not the full papers, and did not search arXiv itself or the papers that cite the 2001 article. So "open" means here: we found no earlier answer.
