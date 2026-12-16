---
rg: 2
id: open-coloring-axiom-with-large-continuum
kind: claim
title: "If ZF is consistent, so is ZFC together with Todorcevic's Open Coloring Axiom and a continuum larger than aleph_2 (Gu, Lean proof)"
---
**Source.** Contributed by Qiyuan Gu: *Todorčević's Open Coloring Axiom is consistent with a large continuum*, <https://hexagonmath.org/abs/2612.02443v1>, 15 December 2026. Lean: [`lean/Challenge.lean`](https://github.com/FireflySentinel/open-coloring-axiom/blob/87da6cb361ef2c3f368ba069b4065c17d0763c48/lean/Challenge.lean), theorem `OCA.main_consistency`.

**Status.** Reported, with a Lean proof. Not refereed, not registered. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the paper says that GPT-6.3 Astra found the proof under the substantial direction of the author, and that Claude Opus 5.5 wrote the text and the Lean files. The author calls it an "experimental LLM-generated result". The first-order calculus and the forcing interpretation in the Lean files come from OpenAI's library.

**What we checked** (16 December 2026). We read the whole Lean statement: the first-order language, the rules of proof, the axioms of ZF, the axiom of choice, and the two sentences on open colorings and on the continuum. We also read the last step of the Lean proof, the README and the introduction of the paper. We did not run Lean and did not check the proof.

## Statement

There are two axioms with this name. This page is about Todorčević's, called OCA below, and not about the one of Abraham, Rubin and Shelah.

**Todorčević's Open Coloring Axiom (OCA), for sets of reals.** Let `X` be a set of real numbers and `U` a set of unordered pairs of points of `X` that is open: if `{x, y}` is in `U`, so are all pairs `{x', y'}` of different points of `X` with `x'` close to `x` and `y'` close to `y`. Then

- there is an uncountable subset of `X` all of whose pairs are in `U`, or
- `X` is a union of countably many sets none of whose pairs is in `U`.

**Theorem.** If ZF is consistent, then so is ZF together with the axiom of choice, OCA and `2^ℵ_0 > ℵ_2`.

This form of OCA is equivalent to the one for all separable metric spaces: by Observation 2.1 of the paper it is enough to look at subsets of the Cantor space `3^ω`, which is homeomorphic to a set of reals. The paper states more: in ZFC there is a set forcing that forces OCA and `2^ℵ_0 > ℵ_2` (Theorem 1.2), and the continuum can be made arbitrarily large. For the first part there is a second Lean theorem, `OCA.main_forcing` in `lean/OCA.lean`: every condition of one forcing, built in Lean's own logic, forces both sentences. The arbitrarily large continuum we saw only in the written paper.

**A point about the Lean proof.** It does not use the hypothesis that ZF is consistent. The forcing is carried out in Lean's own logic, and this shows outright that the larger theory is consistent. So Lean's logic proves that ZF is consistent, which ZF cannot do itself unless it is inconsistent. The formal proof is therefore not a proof of the implication in a weak theory such as arithmetic.

## The question and what was known, by the source

- S. Todorčević proved in 1989 that OCA implies that the smallest unbounded family of functions has size `ℵ_2`, and asked whether it also implies `2^ℵ_0 = ℵ_2`. By this result the answer is no.
- J. Moore (2002): OCA together with the similar axiom of Abraham, Rubin and Shelah implies `2^ℵ_0 = ℵ_2`. T. Gilton and I. Neeman (2022): that similar axiom alone is consistent with `2^ℵ_0 = ℵ_3`.
- I. Farah (1995) had OCA for graphs on `ℵ_1` points with an arbitrarily large continuum; Neeman (2026), from a Mahlo cardinal, for all spaces smaller than the continuum.

## What it gives us

- I. Farah, *All automorphisms of the Calkin algebra are inner* ([arXiv:0705.3085](https://arxiv.org/abs/0705.3085)), Theorem 1, derives from Todorčević's axiom, in ZFC, that all automorphisms of the Calkin algebra of a separable Hilbert space are inner. So if ZF is consistent, this conclusion is consistent with ZFC and `2^ℵ_0 > ℵ_2`: it holds in every model of the theory above.
- If ZF is consistent, no consequence of OCA in ZFC implies `2^ℵ_0 = ℵ_2`: otherwise the theory above would be inconsistent.
