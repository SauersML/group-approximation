---
rg: 2
id: shelah-local-hanf-conjecture-is-independent
kind: claim
title: "Reported: if ZFC is consistent, Shelah's conjecture that every sentence of L_(omega_1,omega) with a model of size aleph_(omega_1) has one of size continuum is independent of ZFC with aleph_(omega_1) below the continuum (Gu)"
---
**Source.** Contributed by Qiyuan Gu: *Independence of Shelah's conjecture on the local Hanf number below the continuum*, <https://hexagonmath.org/abs/2612.02644v1>, 16 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the paper says that GPT-6.3 Astra found the construction and the proof under the substantial direction of the author, and wrote the text. The author calls it an "experimental LLM-generated result".

**What we checked** (16 December 2026). We read the introduction with Theorems 1.2 and 1.4 and Corollary 1.3 with its proof. We did not check the proofs of the two theorems.

## Statement

`L_(ω_1,ω)` is first-order logic with countable conjunctions and disjunctions added. For a sentence `φ` let `Spec(φ)` be the class of infinite cardinalities of its models, and let `c = 2^ℵ_0`.

**Shelah's conjecture** (1977, by the source Conjecture 2(C) of *A two-cardinal theorem and a combinatorial theorem*). For every sentence `φ` of `L_(ω_1,ω)`: if `ℵ_(ω_1)` is in `Spec(φ)`, then `c` is in `Spec(φ)`.

1. **Theorem 1.2.** There are a universal sentence `ψ` of `L_(ω_1,ω)` in a countable relational language and a forcing extension in which, for some cardinal `ρ` with `ℵ_(ω_1) < ρ < c`, the sentence `ψ` has a model of size `ℵ_(ω_1)` and no model of size `ρ` or larger. Consequently, if ZFC is consistent, the conjecture is independent of ZFC with `ℵ_(ω_1) < c`.
2. **Corollary 1.3.** In this extension there are a countable complete first-order theory `T` and a partial 1-type `p` over the empty set such that some model of `T` of size `ℵ_(ω_1)` omits `p`, and every model of `T` of size at least `ρ` realizes `p`.
3. **Theorem 1.4.** In this extension `ℵ_(ω_1) < h_c ≤ λ_(ω_1)(ℵ_0) < c`. Here `h_c` is the least infinite cardinal below `c` such that every sentence of `L_(ω_1,ω)` with a model of size `h_c` has one of size `c`. The cardinal `λ_(ω_1)(ℵ_0)` is the least `λ` such that in every structure of size `λ` in a countable language the splitting ranks of the nonempty finite subsets have no countable upper bound; the paper defines the splitting rank in its Section 2.

## The question and what was known, by the source

- If `c ≤ ℵ_(ω_1)`, the conjecture holds by the downward Löwenheim–Skolem theorem. S. Shelah (1999) showed that it is also consistent with `ℵ_(ω_1) < c`, by adding Cohen reals to a model of GCH.
- G. Marangelis ([arXiv:2410.19515](https://arxiv.org/abs/2410.19515)) proved from a Mahlo cardinal that the statement with `2^(ℵ_(α+1))` in place of `2^ℵ_0`, for countable `α`, can fail, and asked whether the negation of the conjecture itself is consistent. If the result holds, the answer is yes (if ZFC is consistent).
- Whether `ℵ_(ω_1) < λ_(ω_1)(ℵ_0)` is possible was asked by Shelah (1999) and again by A. Rosłanowski and Shelah (2025). If the result holds, the answer is yes.
