---
rg: 2
id: baire-property-with-dependent-choice-of-length-w1
kind: claim
title: "Reported: if ZF is consistent, so is ZF with dependent choice of length omega_1 and the Baire property for every set of reals; also ZFC with the Baire property for all projective sets and all unions of omega_1 meager sets meager (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[The Baire property and dependent choice of length ω_1](https://github.com/elliotglazer/astra-6-3-math/tree/baire-dc-v1.0.0/baire-dc)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `baire-dc-v1.0.0`, 12 December 2026, 17 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated. AI readers of the same model family saw earlier drafts; the final text was checked only by its author, that is, by the system that wrote it. There has been no outside review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the main theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

**Before.** Shelah proved in 1984 that the Baire property for all sets of reals is consistent with ordinary dependent choice, without large cardinals. H. Judah and S. Shelah, *Baire property and axiom of choice*, Israel J. Math. 84 (1993), 435–450, announced the two stronger statements below. That paper was retracted (Israel J. Math. 240, 2020, 443). The paper cited here proves both by a different construction.

## Statement

`DC_{ω_1}` is dependent choice of length `ω_1`: if every sequence of countable length in `X` has an admissible next element, there is a sequence of length `ω_1` in which each element is admissible after the ones before it, limit stages included.

1. In `ZFC` there is a complete Boolean algebra with the countable chain condition such that in the generic extension every subset of `2^ω` that is definable from ordinals and an `ω_1`-sequence of ordinals has the Baire property, and the union of any `ω_1` meager sets is meager.
2. If `ZF` is consistent, so is `ZF + DC_{ω_1} +` "every set of reals has the Baire property".
3. If `ZF` is consistent, so is `ZFC +` "every projective set of reals (real parameters allowed) has the Baire property" `+` "every union of `ω_1` meager sets is meager".

## Compare

Every finitely additive probability on the integers that vanishes at points gives a set without the Baire property, see `lebesgue-measurable-reals-with-an-integer-charge`. So in a model as in point 2 the group `ℤ` has Følner sets but no invariant mean, although dependent choice of length `ω_1` holds. (This remark is ours.)
