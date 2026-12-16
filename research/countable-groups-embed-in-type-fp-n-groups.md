---
rg: 2
id: countable-groups-embed-in-type-fp-n-groups
kind: claim
title: "For every n >= 2, every countable group embeds in a group of type FP_n (Bartholdi and Mikhailov, Lean proof registered)"
distinct_from:
  every-countable-group-embeds-in-an-fp2-group: that is Leary's theorem, the case n = 2; this is for every n.
  every-finitely-presented-group-embeds-in-an-f-infinity-group: that is about finitely presented groups and gives finitely presented hosts; this is about all countable groups, also those without a recursive presentation, and the host is only of type FP_n.
  every-countable-group-has-an-fp2-shell-envelope: that asks for a host of type FP_2 of one special form, which would be simple; this says nothing about simple hosts.
---
**Source.** L. Bartholdi and R. Mikhailov, *Every countable group embeds in a group of type FP_n*, [arXiv:2609.37562v2](https://arxiv.org/abs/2609.37562v2), 8 October 2026, Theorem A. Lean: [`Challenge.lean`](https://github.com/laurentbartholdi/theorem-a-fp-groups/blob/8970db6b7cc8ec2567dae486e48f34cf9226fe58/Challenge.lean) by L. Bartholdi, registered on 30 September 2026 as [PALOMAR-2026-09-30-000032](https://palomar-registry.org/entry?id=PALOMAR-2026-09-30-000032&version=1).

**Status.** Reported, with a Lean proof of Theorem A. A preprint; we know of no refereed version. The authors say that ChatGPT 6 Astra helped with the proof of the main results and a first draft, that Claude Opus 5.5 was used in editing, and that they checked and substantially revised the text. By the README the Lean proof was produced with Aristotle, and no independent review of it is documented there. The registry records that its own run accepted the Lean proof, with two proof checkers; the only reviewer it names is an AI model, with the outcome "neutral".

**What we checked** (16 December 2026). We read the Lean statement with its definition of `FP_n`, the abstract and introduction of the paper, its statements on AI and Lean, and the registry entry. We did not run Lean and did not check the proof.

## Statement

A group `E` is of type `FP_n` if the trivial module `Z` over the integral group ring of `E` has a resolution by free modules that are finitely generated in degrees `0` to `n`.

For every integer `n ≥ 2` and every countable group `G` there is a group `E` of type `FP_n` that contains a copy of `G`.

The host may depend on `n`. The case `n = 2` is a theorem of I. Leary, `every-countable-group-embeds-in-an-fp2-group`.

## Also in the paper, without a Lean proof in this entry

These are reported only; the route below does not cover them.

- **Theorem B.** For every `n ≥ 2` one group of type `F_n` contains a copy of every recursively presented group.
- **Theorem D** (appendix). Every countable group embeds in a group of type `FP_∞`. The proof also uses an argument from OpenAI's *A universal group of type F∞*, which appeared after the manuscript was completed.
- The hosts can be chosen with two generators.

By the authors, Theorems A and B answer parts of Question 8.7 in Bestvina's problem list and of Questions 1.3 and 1.4 of Fournier-Facio and Zaremsky (arXiv:2607.21727).

## What it gives us

- For finitely presented groups our graph already has more: `every-finitely-presented-group-embeds-in-an-f-infinity-group`. New here are the countable groups that lie in no finitely presented group.
- So for a fixed `n` every countable group occurs as a subgroup of some group of type `FP_n`. A property that passes to subgroups and fails for some countable group fails for some group of type `FP_n`, for every `n`.
- By `higman-rope-trick-group-is-never-fp3` the group that Higman's rope trick makes from an infinite finitely generated group `F/R`, with `F` free and `R ≠ 1`, is never of type `FP_3`. The paper uses ascending HNN extensions instead.
- It gives no simple hosts. Whether every countable group embeds in a simple group of type `FP_2` is still open here: `every-countable-group-embeds-in-a-simple-fp2-group`.
