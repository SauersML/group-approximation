---
rg: 2
id: permutation-groups-without-twins-are-small
kind: claim
title: "Reported: for every k ≥ 3 a coloring of the subsets with at most k elements of an n-element set whose automorphism group contains no transposition has at most L_k n^(k-1) ln(n+2) ⌊(n-1)/2⌋! automorphisms (Werby)"
---
**Source.** Timothy Werby, *Twin-free structures of bounded arity have at most poly(n)·⌊n/2⌋! automorphisms*, [hexagonmath.org 2612.02862v1](https://hexagonmath.org/abs/2612.02862v1), 16 December 2026, Theorem 1.1 and Proposition 1.2.

**Status.** Reported; a preprint. We have not checked the proof. It uses the classification of finite simple groups. The author says that results, proofs and text were produced by Anthropic's Claude models under the author's direction.

## Statement

Let `V` be a set with `n` elements and let `a` be a map that assigns a value to every subset of `V` with at most `k` elements. Its automorphisms are the permutations `g` of `V` with `a(gS) = a(S)` for all these `S`. The map `a` is *twin-free* if no transposition is an automorphism of `a`. For `k = 2` these are graphs with colored vertices and edges, for `k = 3` for example 3-uniform hypergraphs.

**Theorem.** For every `k ≥ 3` there is a constant `L_k` such that for all `n ≥ 1` every twin-free `a` has at most `L_k n^(k-1) ln(n + 2) ⌊(n-1)/2⌋!` automorphisms.

**Proposition.** For every `k ≥ 2` and every `n ≥ 6` some twin-free `a` has `2⌊n/2⌋!` automorphisms or more.

In terms of groups: call a permutation group `G` on `V` *k-set-closed* if it contains every permutation that maps each set with at most `k` elements into its `G`-orbit. These are exactly the automorphism groups of such maps `a`. So the theorem bounds the order of every `k`-set-closed group without transpositions.

By the source both conditions are needed for a bound of the form `n^O(1) ⌊n/2⌋!`: `Alt(V)` contains no transposition, and `Sym(V)` is `k`-set-closed.
