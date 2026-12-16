---
rg: 2
id: lebesgue-measurable-reals-with-an-integer-charge
kind: claim
title: "Reported: if ZF is consistent, so is ZF with every set of reals Lebesgue measurable and a finitely additive probability on all sets of integers that vanishes at points; with dependent choice added, the strength is exactly an inaccessible cardinal (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Lebesgue measurability and a charge on the integers](https://github.com/elliotglazer/astra-6-3-math/tree/lm-charge-v1.1.0/lm-charge)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `lm-charge-v1.1.0`, 16 December 2026, 28 pages. Version 1.0.0 is of the same day; version 1.1.0 adds the section on the line.

**Status.** Reported, not refereed. By its own account the paper is AI-generated. Readers from the same model family saw earlier texts, but not the section on the line; the final text was checked only by its author. There has been no outside review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

## Statement

**Words.** `LM`: every subset of the real line is Lebesgue measurable, where outer measure is defined by countable covers with intervals. A *charge* is a function `m` from all subsets of `ω` to `[0,1]` with `m(ω) = 1`, `m({i}) = 0` for every `i`, and `m(A ∪ B) = m(A) + m(B)` for disjoint `A`, `B`. `DC` is dependent choice.

1. Every model `V` of `ZFC` has a symmetric extension `N` that satisfies `ZF + LM +` "there is a charge". In `N` the first uncountable cardinal is `ℶ_ω` of `V`, and it has countable cofinality. So `ZF + LM + charge` is consistent if and only if `ZF` is.
2. If `κ` is strongly inaccessible in `V`, a model of `ZFC`, there is a symmetric extension that satisfies `ZF + DC + LM +` "there is a charge", with `κ` as first uncountable cardinal. So `ZF + DC + LM + charge` is consistent if and only if `ZFC +` "there is a strongly inaccessible cardinal" is. The lower bound is due to Shelah (*Israel J. Math.* 48, 1984) and needs no charge.
3. In both models the charge can be chosen to extend any given charge of `V`, and to be a medial limit: it is universally measurable and commutes with integration, for every uniformly bounded sequence of measurable real functions on a complete probability space.
4. Relative to `ZF`, a charge implies neither a set of reals that is not Lebesgue measurable nor the Banach–Tarski paradox.
5. In `ZF + LM` there is a charge if and only if there is a translation-invariant finitely additive probability on all subsets of the real line. From right to left `ZF` is enough.

Countable choice for sets of reals fails in the model of point 1.

**Two limits, in `ZF`, from the introduction.** A charge with the two values 0 and 1 only, that is, a free ultrafilter, does give a non-measurable set. And every charge gives a set of reals without the Baire property.

## What it says about amenability

Our work is in `ZFC`, where a group has an invariant mean if and only if it has Følner sets. Without choice the two can part, already for the group `ℤ` of integers. The Følner sets are there in `ZF`. The following remark is ours and elementary.

*In `ZF`, there is a charge if and only if `ℤ` has a translation-invariant finitely additive probability on all its subsets.* Given a charge `m`, integrate the bounded sequence `n ↦ |A ∩ {0,…,n}|/(n+1)` against `m`; for `A` and `A+1` these sequences differ by at most `1/(n+1)`, so the integrals agree. (The paper uses the same averages.) Conversely, an invariant probability gives all points the same mass, which must be 0, and a bijection of `ℤ` with `ω` makes it a charge.

So the paper's results read: an invariant mean on `ℤ` needs some choice, because it gives a set of reals without the Baire property. But it does not need enough choice for a non-measurable set or for a paradoxical ball. Compare `one-free-ultrafilter-gives-a-five-piece-paradox`: a free ultrafilter is a charge with values 0 and 1, and it does give the paradox.
