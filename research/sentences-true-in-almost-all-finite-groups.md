---
rg: 2
id: sentences-true-in-almost-all-finite-groups
kind: claim
title: "The set of first-order sentences that hold in all but finitely many finite groups is not computably enumerable, and neither is its complement: Kourovka 18.18 has the answer yes (Codex gpt-6-astra, Kinyon, Urban)"
---
**Source.** Codex gpt-6-astra, Michael Kinyon and Josef Urban, [*Results on problems from the Kourovka Notebook*](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), version 4, 19 September 2026, Section 3.27.

**Status.** Preprint. Its authors say that the arguments come from an experiment of 48 hours with OpenAI's GPT-6 Astra and that Anthropic's Claude Opus reviewed the work afterwards, and they call them proposed answers. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 18.18 as solved by it and calls it an AI solution confirmed by H. D. Macpherson and B. I. Zilber. The route below writes the proof out in our words. It uses A. I. Mal'cev's theorem of 1961 that the set of sentences that hold in all finite groups is not computably enumerable.

## Statement

*Sentence* means a first-order sentence in the language of groups. A set of sentences is *computably enumerable* if some algorithm lists exactly its elements.

**Theorem.** Let `T` be the set of all sentences that hold in all finite groups except finitely many, up to isomorphism. Neither `T` nor the set of all sentences outside `T` is computably enumerable.

## What it answers

Problem 18.18 (O. V. Belegradek) asks exactly this. For the sentences that hold in *all* finite groups the situation is different: the complement is computably enumerable, because one can list all finite groups and all sentences that fail in one of them.

## Inside the proof

Two facts from the route may be useful elsewhere.

- There is a sentence whose finite models are exactly the groups isomorphic to `Sym(n)` with `n ≥ 5`.
- For every finite group `H` and every `n ≥ 2|H|² + 3` there are two elements of `Sym(n)` whose common centralizer is isomorphic to `H`.
