---
rg: 2
id: solovay-analysis-misses-theorems-of-zf
kind: claim
title: "Reported: second-order arithmetic with dependent choice, Lebesgue measurability, the Baire property and the perfect set property for projective sets does not prove every sentence of second-order arithmetic that ZF proves; one Sigma^1_4 sentence separates them, if ZF is consistent (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Solovay analysis and the projective consequences of ZF](https://github.com/elliotglazer/astra-6-3-math/tree/solovay-analysis-v1.0.0/solovay-analysis)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `solovay-analysis-v1.0.0`, 12 December 2026, 39 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the main theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

**The question.** It is Elliot Glazer's, as the paper says; it names no printed source. Solovay's model shows that `ZF` with dependent choice is compatible with full regularity of sets of reals, from an inaccessible cardinal. Does the theory of second-order arithmetic that this suggests already contain everything that `ZF` can prove about real numbers?

## Statement

`SA`, *Solovay analysis*, is full second-order arithmetic `Z_2` with four schemes for projective definitions with real parameters: dependent choice, Lebesgue measurability, the Baire property and the perfect set property. For a sentence `φ` of second-order arithmetic let `φ*` be its translation into set theory, with `ω` and `P(ω)` as the two sorts.

There is a `Σ^1_4` sentence `Φ` without parameters such that

1. `ZF` proves `Φ*`;
2. if `ZFC` is consistent, so is `SA + not Φ`.

So if `ZF` is consistent, `SA` misses a theorem of `ZF`, already at the level `Σ^1_4`. The paper does not claim that this level is the lowest possible.

**What the sentence says.** Under two hypotheses it gives one countable ordinal that serves as a bound for all reals at once, on constructible cofinalities. In `ZF` such a bound comes from `ω_2` of `HOD`, by Jensen's covering theorem; so sets of higher type are used to prove something about reals.
