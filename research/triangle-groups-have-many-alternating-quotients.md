---
rg: 2
id: triangle-groups-have-many-alternating-quotients
kind: claim
title: "Reported: for every r ≥ 7 the triangle group ⟨x, y | x² = y³ = (xy)^r = 1⟩ has continuum many pairwise nonisomorphic infinite quotients that are residually finite alternating: Kourovka 15.92 has the answer yes (Codex gpt-6-astra, Kinyon, Urban)"
---
**Source.** Codex gpt-6-astra, Michael Kinyon and Josef Urban, [*Results on problems from the Kourovka Notebook*](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), version 4, 19 September 2026, Section 3.18.

**Status.** Reported; a preprint. Its authors say that the arguments come from an experiment of 48 hours with OpenAI's GPT-6 Astra and that Anthropic's Claude Opus reviewed the work afterwards, and they call them proposed answers. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 15.92 as solved by it and calls it an AI solution confirmed by D. Kielak. We have not checked the proof, in particular not the part that reads cycle lengths from the diagrams in M. D. E. Conder's thesis (Oxford 1980).

## Statement

A group is *residually finite alternating* if for every element `g ≠ 1` there is a homomorphism onto a finite alternating group that does not kill `g`.

**Theorem.** For every `r ≥ 7` the group `⟨x, y | x² = y³ = (xy)^r = 1⟩` has continuum many pairwise nonisomorphic infinite quotients that are residually finite alternating.

## How it is proved

The source derives it from a general lemma. Let `Γ` be a finitely generated group with homomorphisms `θ_i` onto `Alt(n_i)`, where `n_i → ∞`, and suppose that there are an element `v` of `Γ` and a number `S` such that every `θ_i(v)` is different from 1 and moves at most `S` points. Then `Γ` has continuum many pairwise nonisomorphic infinite quotients that are residually finite alternating. For the triangle groups `v` is a power of `x y x y^-1`, and `θ_i(v)` is a cycle of length 11 or 13; the `θ_i` come from Conder's thesis.

## What it answers

Problem 15.92 (J. Wiegold): by A. M. Brunner, R. G. Burns and J. Wiegold (1979) the triangle group `(2, 3, 30)` has uncountably many such quotients. Is the same true for `(2, 3, n)` for all `n > 6`? If the theorem holds, yes.
