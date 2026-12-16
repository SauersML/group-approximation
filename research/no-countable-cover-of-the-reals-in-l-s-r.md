---
rg: 2
id: no-countable-cover-of-the-reals-in-l-s-r
kind: claim
title: "Reported: in ZF, for every set S of ordinals the inner model L(S,R) contains no sequence of sets X_0, X_1, ... that are countable in V and cover the reals (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Countable covers of the reals in L(S,ℝ)](https://github.com/elliotglazer/astra-6-3-math/tree/countable-covers-v1.0.0/countable-covers)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `countable-covers-v1.0.0`, 15 December 2026, 6 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the main theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

**Background.** Without choice the set of real numbers can be a countable union of countable sets (Feferman and Levy, 1963). A single countable set of reals can be coded by one real. A sequence of such sets cannot always be coded so, and the question is where such a sequence can live.

## Statement

The theory is `ZF`, with `ℝ = P(ω)`; `L(S,ℝ)` is the class of sets constructible from `S` and all reals.

1. Let `S` be a set of ordinals. There is no sequence `(X_n)_{n<ω}` in `L(S,ℝ)` such that `ℝ` is the union of the `X_n` and every `X_n` is countable in `V`. So in `L(S,ℝ)` the reals are not a countable union of countable sets.
2. No formula of second-order arithmetic, with a fixed real as parameter, defines a relation on `ω × ℝ` whose sections are countable and cover `ℝ`.
3. Suppose that in `V` there is no injection of `ω_1` into `ℝ`, and that a family of countable sets indexed by an ordinal covers `ℝ`. Let `S` be a set of ordinals and let `(X_ξ)` be a family of sets of reals in `L(S,ℝ)`, indexed by an ordinal. Then all those `X_ξ` into which `ℝ` has no injection in `L(S,ℝ)` lie in one countable set of reals. (The paper has a version for families of arbitrary sets.)

The diagonal argument that gives point 1 from point 3 is credited to an answer of Elliot Glazer on MathOverflow, [answer 497870](https://mathoverflow.net/a/497870).
