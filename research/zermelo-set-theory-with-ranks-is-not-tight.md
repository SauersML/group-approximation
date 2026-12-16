---
rg: 2
id: zermelo-set-theory-with-ranks-is-not-tight
kind: claim
title: "Reported: Zermelo set theory with ranks and without choice is not tight: it has two different bi-interpretable extensions, even when every set lies in some V_(omega+n) (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Bi-interpretability in Zermelo set theory with ranks](https://github.com/elliotglazer/astra-6-3-math/tree/zermelo-ranks-v1.0.1/zermelo-ranks)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `zermelo-ranks-v1.0.1`, 12 December 2026, 54 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated. AI readers of the same model family saw earlier drafts; the final text was checked only by its author, that is, by the system that wrote it. There has been no outside review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the main theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

**The conjecture.** Elliot Glazer conjectured that the theory `ZR` below is tight ([MathOverflow answer 507515](https://mathoverflow.net/a/507515), 2026). The paper refutes this and confirms a second conjecture made there, on bi-interpretable models that satisfy the same sentences and are not isomorphic. The related question whether `ZR` is solid is recorded by A. Enayat and M. Łełyk, [arXiv:2603.06711](https://arxiv.org/abs/2603.06711), 2026; it gets the answer no as well.

## Statement

A theory is *tight* if two bi-interpretable extensions in its own language are always equal. `ZR` is Zermelo set theory with Infinity, Foundation and full Separation, without choice, with the axiom that every set lies in some `V_α`. `T` is `ZR` with the axiom that every set lies in `V_{ω+n}` for some natural number `n`.

1. `T` has two different bi-interpretable extensions with recursive sets of axioms. Countable models that show this can disagree on whether a certain sequence of pairs has a choice function.
2. Two models of `T` with standard natural numbers that interpret each other are isomorphic. Two different transitive models of `ZR` that interpret each other have height at least `ω·3`, and at exactly this height there are countable transitive bi-interpretable models of `ZR` that disagree on a sentence.
3. There are infinitely many countable models of `T` that are pairwise bi-interpretable with pairwise different theories, and infinitely many that are pairwise bi-interpretable and pairwise not isomorphic with the same theory. The same holds for transitive models of `ZR` of height `ω·3`.
4. There are countable transitive bi-interpretable models of `ZR` with dependent choice that have different theories.

Whether choice repairs this is a separate matter: the paper says that Glazer gave an argument for `ZR` with the axiom of choice being solid, hence tight.
