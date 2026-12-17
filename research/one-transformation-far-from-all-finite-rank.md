---
rg: 2
id: one-transformation-far-from-all-finite-rank
kind: claim
title: "For every φ that tends to infinity there is one ergodic transformation of entropy 0 that is not φ-integrably orbit equivalent to any transformation of finite rank, so to no odometer and no ergodic rotation"
distinct_from:
  no-quantitative-dye-theorem: "There T depends on the odometer. Here one T works against all odometers, and against all transformations of finite rank."
---

**Status, 2026-12-16.** Proved in `one-transformation-far-from-all-finite-rank-proof`, with the construction of `no-quantitative-dye-theorem`. Statement and proof were written by an AI agent and read by another one. No human expert has checked them.

## Statement

The words are those of `no-quantitative-dye-theorem`; in particular `φ`-integrable means that both cocycles are `φ`-integrable. An ergodic transformation `S` of `(X, μ)` has *local rank at least `c > 0`* if for every partition `P` of `X` into finitely many sets and every `ε > 0` there are an `h >= 1`, a measurable set `E` for which `E, SE, ..., S^(h-1)E` are disjoint and `h μ(E) >= c`, and a sequence `w(0), ..., w(h-1)` such that

    sum over 0 <= p < h of μ{ y in E : P(S^p y) != w(p) }  <  ε h μ(E).

(S. Ferenczi, *Systems of finite rank*, Colloq. Math. 73, 1997.) If `S` has rank at most `r`, then its local rank is at least `1/(2r)`, since one of the `r` towers is large enough. Odometers have rank one. So have all ergodic transformations with discrete spectrum, for example the irrational rotations (A. del Junco, 1976).

**Theorem.** *Let `φ: [0,∞) -> [0,∞)` be a function with `φ(t) -> ∞`. There is an ergodic transformation `T` of entropy 0 that is not `φ`-integrably orbit equivalent to any ergodic transformation of positive local rank.*

*So `T` is not `φ`-integrably orbit equivalent to any odometer, any ergodic rotation, or any ergodic transformation of finite rank.*

**What this means for a typical transformation.** Take the group of all transformations of `(X, μ)` that preserve the measure, with the weak topology. The transformations of rank one contain a dense `G_δ` set in it; this is known, and stated in this form by S. Gao and A. Hill ([arXiv:1308.2340](https://arxiv.org/abs/1308.2340)). So for this `T` the transformations that are `φ`-integrably orbit equivalent to it form a meager set.

## Why it is true

In the proof for one odometer the sizes of its tiles were built into `T`. This is not necessary. One can cut every orbit of any transformation `S` into intervals of any length one likes. All estimates hold for such intervals. The tiles are needed only at the very end, to have two long orbit pieces that look alike. If the length of these pieces falls between two of the sizes that `T` knows, only two of the many types are disturbed.

## What was known

C. Correia and S. Petrakos ([arXiv:2609.24820](https://arxiv.org/abs/2609.24820)) show that all transformations of rank one are orbit equivalent to each other with every integrability below `L^1`. So for `φ(t) = o(t)` any two transformations of rank one are `φ`-integrably orbit equivalent, and the theorem says that `T` is `φ`-integrably orbit equivalent to none of them, however slow `φ` is. (We do not speak of classes: `φ`-integrable orbit equivalence is not an equivalence relation a priori, as Correia notes in [arXiv:2504.02021](https://arxiv.org/abs/2504.02021).)

**What was searched so far.** The searches named in `no-quantitative-dye-theorem`. For this stronger form the reader made one web search and found nothing earlier. MathSciNet and zbMATH were not searched.

## What is not claimed

- `T` depends on `φ`.
- The proof uses the integrability of both cocycles. With one of them alone the statement is false for every `φ(t) = o(log t)`, see `one-way-dye-theorem`; for faster `φ` this is open for us.
- Nothing is said about odometers of other groups. For a countable family of odometers of one residually finite amenable group the same `T` could be built; this is not written.
