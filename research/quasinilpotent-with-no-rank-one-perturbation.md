---
rg: 2
id: quasinilpotent-with-no-rank-one-perturbation
kind: claim
title: "Reported: some quasinilpotent contraction T on l^1 has the property that T + F is quasinilpotent for no operator F of rank one, so Tcaciuc's question has the answer no (offered by Noel)"
---
**Source.** Offered by Jonathan A. Noel: *A negative answer to Tcaciuc's rank-one perturbation question*, <https://hexagonmath.org/abs/2612.02525v1>, 16 December 2026, Theorem 1. The project page is <https://proofsandpeople.org/#P000033>.

**Status.** Reported. The text calls itself a "research draft for independent verification" and is not refereed. Hexagon marks it "Primarily AI-generated text. Human understanding: no parts" and says that ChatGPT 6.2 Astra Ultra generated the proof and the draft. The draft is given away under CC0: whoever checks and writes up the proof may publish it, and is asked to visit the project page first.

**What we checked** (16 December 2026). We read the statements and the introduction. We did not check the proof. There is therefore no route to this claim.

## Statement

All spaces are complex and all operators are bounded and linear. An operator is *quasinilpotent* if its spectrum is `{0}`.

**Theorem 1 (reported).** For every sequence of positive numbers `ε_1, ε_2, ...` there is a quasinilpotent operator `T` on `l^1` with `‖T‖ ≤ 1` and `‖T^n‖ ≤ ε_n` for all `n ≥ 1` such that

1. `T` has no closed invariant subspace besides `0` and `l^1`;
2. for every operator `F` of rank one, the spectrum of `T + F` without the point 0 consists of infinitely many isolated eigenvalues, and 0 is their only accumulation point.

## What it answers

Tcaciuc asked in 2019 (Question 1 in Section 4 of the paper cited as [T], by the source arXiv:1805.03277): given a quasinilpotent operator `T` on an infinite-dimensional separable Banach space, is there an operator `F` of rank one such that `T + F` is quasinilpotent? If the theorem holds, the answer is no on `l^1`.

**Why `T` can have no invariant subspace** (an observation of Tcaciuc, by the source). Let `M` be a closed invariant subspace other than `0` and the whole space, `u ≠ 0` in `M`, and `φ ≠ 0` a bounded functional that vanishes on `M`. Then `φ(T^n u) = 0` for all `n ≥ 0`, and `T + αF` is quasinilpotent for `F(x) = φ(x)u` and every number `α`.

So the theorem says nothing about spaces on which every quasinilpotent operator has a non-trivial closed invariant subspace; there the answer is yes.
