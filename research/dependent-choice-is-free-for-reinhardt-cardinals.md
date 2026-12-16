---
rg: 2
id: dependent-choice-is-free-for-reinhardt-cardinals
kind: claim
title: "Reported: adding dependent choice to ZF with a Reinhardt embedding proves no new arithmetic sentence, so it does not raise the consistency strength; and ZF with a Reinhardt embedding proves the consistency of ZFC with the axiom I_0 (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Dependent choice and Reinhardt embeddings](https://github.com/elliotglazer/astra-6-3-math/tree/reinhardt-dc-v1.0.0/reinhardt-dc)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `reinhardt-dc-v1.0.0`, 16 December 2026, 29 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the main theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

**The question.** F. Schlutzenberg, *Reinhardt cardinals and iterates of V*, Ann. Pure Appl. Logic 173 (2022), Conjecture 4.10, conjectured the opposite: that dependent choice does increase the consistency strength. The question is also Problem 20 in the problem list of the workshop *Choiceless Elementary Embeddings of Sets* ([version of September 2022](https://karagila.org/cheese/problems.pdf)).

## Statement

`ZFR` is `ZF` with a function symbol `j`, with Separation and Replacement also for formulas that contain `j`, and with the axioms that `j: V → V` is an elementary embedding for the language of sets and is not the identity. `DC` is dependent choice for relations on sets, in length `ω`.

1. There is an effective translation of proofs in `ZFR + DC` into proofs in `ZFR` that keeps arithmetic sentences as they are. So `ZFR + DC` proves no arithmetic sentence that `ZFR` does not prove, and Peano arithmetic proves that `ZFR` is consistent if and only if `ZFR + DC` is.
2. `ZFR` proves that `ZFC + I_0` is consistent. Here `I_0` says that for some limit ordinal `μ` there is an elementary embedding of `L(V_{μ+1})` into itself with critical point below `μ`.

For point 2 with `DC` added the paper follows an argument of G. Goldberg; it presents point 2 as a consequence for Question 6.4 in Goldberg's *Even ordinals and the Kunen inconsistency*, [arXiv:2006.01084](https://arxiv.org/abs/2006.01084). The paper claims nothing about longer forms of dependent choice, and it does not say that `ZFR` is consistent.
