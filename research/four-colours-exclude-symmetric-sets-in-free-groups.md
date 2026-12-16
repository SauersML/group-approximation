---
rg: 2
id: four-colours-exclude-symmetric-sets-in-free-groups
kind: claim
title: "Reported: the free group of rank 2 has a colouring with four colours such that for every g only finitely many x have the same colour as gx^-1g: Kourovka 15.78 (Muliarchyk)"
---
**Source.** Kyrylo Muliarchyk, *Four colours for the free group and Kourovka Problem 15.78*, [note on the web page of the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/15_78.pdf), December 2026, Theorem 1. The author says that ChatGPT (Codex) was used to develop and check the arguments and to prepare the manuscript.

**Status.** Reported; a note. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 15.78 as solved by it. We have not checked the proof.

## Statement

In a group a set `A` is *symmetric* about `g` if `g A^-1 g = A`.

**Theorem.** Let `F` be the free group of rank 2. There is a map `c : F → {0, 1, 2, 3}` such that for every `g` in `F` the set of all `x` with `c(x) = c(g x^-1 g)` is finite. So `F` has a colouring with four colours in which no infinite set of one colour is symmetric about any element.

By the source at least three colours are needed, by a theorem of Yu. Gryshko; and three colours are enough for every finite set of centres `g`. Whether three or four is the smallest number is left open.

## What it answers

Problem 15.78 (R. I. Grigorchuk, communicated by I. V. Protasov): does every colouring of a free group of rank greater than 1 with `n` colours have an infinite set of one colour that is symmetric about some element? It is true for `n = 2`. If the theorem holds, it is false for `n = 4` and rank 2, and by Corollary 6 of the source for every rank from 2 to countably infinite.
