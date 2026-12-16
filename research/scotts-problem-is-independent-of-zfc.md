---
rg: 2
id: scotts-problem-is-independent-of-zfc
kind: claim
title: "Reported: Scott's problem is independent of ZFC: it is consistent that some Scott set of size aleph_2 is not the standard system of any nonstandard model of Peano arithmetic (Elliot Glazer with GPT-6.3 Astra)"
---
**Source.** *[Two counterexamples to Scott's problem](https://github.com/elliotglazer/astra-6-3-math/tree/scott-v3.0.0/scotts-problem)*, version 3, from a collaboration of Elliot Glazer with GPT-6.3 Astra, in Glazer's repository `github.com/elliotglazer/astra-6-3-math`, tag `scott-v3.0.0`, 12 December 2026.

**Status.** Reported, not refereed. The paper names no author. The README says that the work grew out of Elliot Glazer's research on standard systems and a collaboration with Astra, and that both constructions were developed in that collaboration. The proof was checked only by its author; no outside review, peer review or formal proof is claimed. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

**The question.** A *Scott set* is a nonempty family of subsets of `ω` that is closed under Turing reducibility and joins and contains an infinite path through each infinite binary tree that it codes. The *standard system* of a nonstandard model `M` of Peano arithmetic is the family of all sets `A ∩ ω`, where `A` is coded in `M`. Each standard system is a Scott set. Scott's problem asks for the converse: is every Scott set the standard system of some nonstandard model? Scott proved this for countable Scott sets, Knight and Nadel for size `ℵ_1`; so it holds under the continuum hypothesis. For the history the paper cites V. Gitman, *Scott's problem for proper Scott sets*, J. Symbolic Logic 73 (2008), 845–860, [arXiv:0801.4364](https://arxiv.org/abs/0801.4364).

**Another argument.** The GitHub user angeris posted one with random forcing on 12 December 2026, [public note](https://gist.github.com/angeris/ca22e7acda2aa920e168cc8c925b89bd): if `ZFC` is consistent, so is `ZFC` with an arithmetically closed Scott set that is not a standard system. The note says that Elliot Glazer had announced a negative answer on 11 December, that its own argument builds on an earlier approach of Glazer, and that it is not refereed. The paper does not use it and claims no priority.

## Statement

1. Over a model of `ZFC` with the continuum hypothesis there is a ccc forcing extension with `2^{ℵ_0} = ℵ_2` that has a Scott set `X` of size `ℵ_2` such that `X` is the set of all reals of `L(X)`, and no nonstandard model of Peano arithmetic has standard system `X`.
2. There is a ccc forcing of size `ℵ_2` that adds a Scott set `S` of size `ℵ_2` that does not contain the halting problem, while every standard system that contains `S` as a subfamily does contain the halting problem. If the continuum hypothesis holds before the forcing, then `2^{ℵ_0} = ℵ_2` after it.
3. In `ZFC`: there are a nonstandard model `M` of Peano arithmetic, a Scott set `S` and an `X ∈ S`, where `M`, its standard system and `S` have size `ℵ_1`, the standard system of `M` is contained in `S`, and `S` does not contain the halting problem, such that `S` is the standard system of some model, but no elementary extension `N` of `M` has a standard system that contains `X` and is contained in `S`.

Each of points 1 and 2, together with the theorem of Knight and Nadel, shows that `ZFC` does not decide Scott's problem, if `ZFC` is consistent. The size `ℵ_2` is the least possible. Point 3 refutes the unrestricted `ω_2`-Ehrenfeucht principle in Gitman's paper.
