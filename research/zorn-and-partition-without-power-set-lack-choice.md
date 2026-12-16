---
rg: 2
id: zorn-and-partition-without-power-set-lack-choice
kind: claim
title: "Reported: without the power set axiom, Zorn's lemma and the Partition Principle together do not even give choice functions for families of pairs (GPT-6.3 Astra, repository of Elliot Glazer)"
distinct_from:
  partition-principle-does-not-imply-choice: "that is about full ZF, where Zorn's lemma is equivalent to choice; this is about set theory without the power set axiom, where Zorn's lemma holds and choice for pairs still fails."
---
**Source.** GPT-6.3 Astra, *[Zorn's lemma and the Partition Principle without choice for pairs](https://github.com/elliotglazer/astra-6-3-math/tree/zorn-pp-pairs-v1.0.0/zorn-pp-pairs)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `zorn-pp-pairs-v1.0.0`, 12 December 2026.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

## Statement

`ZF⁻` is `ZF` without the power set axiom, with Separation and Collection for all formulas. *Zorn*: every nonempty partial order in which every chain has an upper bound has a maximal element. *PP*, the Partition Principle: if there is a surjection from `X` onto `Y`, there is an injection from `Y` into `X`. *Choice for pairs*: every set of two-element sets has a choice function.

In `ZFC` one can prove that there is a countable transitive set that satisfies `ZF⁻ + Zorn + PP` and in which choice for pairs fails. So if `ZFC` is consistent, `ZF⁻ + Zorn + PP` does not prove choice for pairs.

## Compare

In full `ZF` Zorn's lemma gives the axiom of choice: one orders all partial choice functions. To form this set of functions one needs power sets, and this is what is missing here. The paper says nothing about full `ZF`. There the matching result is OpenAI's, `partition-principle-does-not-imply-choice`: the Partition Principle alone does not give choice.
