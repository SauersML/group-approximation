---
rg: 2
id: rota-baxter-operator-onto-the-derived-subgroup
kind: claim
title: "Every free group F of rank at least 2 has an injective Rota-Baxter operator with image [F,F]: Kourovka 20.124 (Muliarchyk)"
---
**Source.** Kyrylo Muliarchyk, *An injective Rota–Baxter operator onto the derived subgroup of a free group*, [note on the web page of the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/20_124.pdf), December 2026, Theorem 1. The author says that ChatGPT (Codex) was used to develop and check the arguments and to prepare the manuscript.

**Status.** Note of four pages. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 20.124 as solved by it. The route below writes the proof out in our words.

## Statement

A *Rota–Baxter operator* on a group `F` is a map `B : F → F` with `B(g)B(h) = B(g B(g) h B(g)^-1)` for all `g, h`.

**Theorem.** Let `F` be a free group of rank at least 2, finite or infinite, and `F' = [F, F]`. There is a homomorphism `φ : F' → F` such that `D(h) = φ(h)h^-1` is a bijection from `F'` onto `F`. The inverse map `B : F → F' ≤ F` is an injective Rota–Baxter operator with image `F'`.

The source proves the existence of such an operator for every rank at least 2, and that it can be computed for finite rank. By the source an operator with image `F'` had been constructed before for every infinite rank (Codex gpt-6-astra, M. Kinyon and J. Urban, *Results on problems from the Kourovka Notebook*, version 4, 19 September 2026, Section 4.4).

**Consequence.** On the set `F` the product `g ∘ h = g B(g) h B(g)^-1` is a group structure, and `B` is an isomorphism from it to `F'`: the defining equation says `B(g ∘ h) = B(g)B(h)`, and `B` is a bijection onto `F'`.

## What it answers

Problem 20.124 (V. G. Bardakov): is there a Rota–Baxter operator on a nonabelian free group whose image is the derived subgroup? Yes.
