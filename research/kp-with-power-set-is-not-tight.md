---
rg: 2
id: kp-with-power-set-is-not-tight
kind: claim
title: "Reported: no consistent extension of Kripke–Platek set theory with Power Set and the axiom that every set injects into an ordinal, by axioms of bounded quantifier complexity, is tight; so if KP+U is tight for such a U, then ZFC+U is inconsistent (GPT-6.3 Astra, repository of Elliot Glazer)"
distinct_from:
  zermelo-set-theory-with-ranks-is-not-tight: "that is about one theory, Zermelo set theory with ranks; this is about all extensions of a weak theory by axioms of bounded complexity."
---
**Source.** GPT-6.3 Astra, *[Tightness and the Power Set axiom over Kripke–Platek set theory](https://github.com/elliotglazer/astra-6-3-math/tree/kp-power-set-v1.0.1/kp-power-set)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `kp-power-set-v1.0.1`, 12 December 2026, 12 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated. AI readers of the same model family saw earlier drafts; the final text was checked only by its author, that is, by the system that wrote it. There has been no outside review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the main theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

**Words.** A theory is *tight* if two bi-interpretable extensions in its own language always prove the same sentences; interpretations are without parameters. `KP` is Kripke–Platek set theory with Infinity and full induction on sets. A set `U` of sentences is *quantifier bounded* if all of them are Boolean combinations of `Σ_k` sentences for one `k` (prenex form; bounded quantifiers before the last unbounded one are counted). For a natural number `s` let `T_s` be `KP +` Power Set `+` "every set injects into the `s`-fold power set of an ordinal". So `T_0` says that every set injects into an ordinal.

## Statement

1. Let `U` be quantifier bounded. If `T_s + U` is consistent, it has two bi-interpretable extensions that contradict each other. If `U` is computably enumerable, both can be given by computable sets of axioms.
2. So if `KP + U` is tight for a quantifier bounded `U`, then `T_s + U` is inconsistent for every `s`. In particular `ZFC + U` is inconsistent.
3. Let `W` be a model of `T_s`, let `k` be a natural number, and let `U_k(W)` be the set of all Boolean combinations of `Σ_k` sentences that are true in `W`. Among the complete theories that contain `T_s + U_k(W)` there are continuum many classes under bi-interpretability that are countably infinite.

The paper builds on E. Glazer and T. Meadows, *Loose inductive set theories*, [arXiv:2610.41862](https://arxiv.org/abs/2610.41862), 2026. Point 2 shows that a statement there on tight theories `KP + U` speaks about no consistent `ZFC + U`.
