---
rg: 2
id: nilradical-kourovka-11-50
kind: claim
title: The isomorphisms between two pullback extensions X_f and X_g of abelian groups correspond to triples (u, v, S) that are read off from A + C (Kourovka 11.50, a classification by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-11-50/),
[Lean theorem `K1150.kourovka_11_50`](https://github.com/alunik/kourovka-lean/blob/cddd1590dcb0baae8061bdd512e913a94aab054f/Kourovka/Problem1150/K1150/Endpoint.lean#L9),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/docs/walkthroughs/11.50.md).
Their record credits A. Mader for the question, E. L. Lady and A. Mader for extensions of prime order, A. Mader and C. Vinsonhaler for an earlier classification by pullbacks, R. J. Ensey for the pair of maps, D. O. Cutler, and P. A. Bergh and D. A. Jorgensen for matrix factorizations.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement with its definitions, and we followed the proof sketch by hand. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `A`, `C` be abelian groups and `n ≥ 1` such that `na = 0` only for `a = 0` in `A`. For `f: C → A/nA` let `X_f = {(a, c) ∈ A ⊕ C : a + nA = f(c)}`, an extension of `A` by `C` in which `a ∈ A` is the element `(na, 0)`. Put `G = A ⊕ C`.

1. If `nC = 0`, every abelian extension of `A` by `C` is equivalent to some `X_f`.
2. For all `f, g` there is a bijection between the isomorphisms `h: X_f → X_g` of groups and the triples `(u, v, S)` of this kind: `u, v` are endomorphisms of `G` with `uv = vu = n²`; with `L = {(na + v(b), u(a) + nb)}` and `R = {(x, y) : u(x) = ny, v(y) = nx}` the third member `S` is a subgroup of `R/L`; the two projections to `G` are one-to-one on `L`, and one-to-one on `S` modulo the projections of `L`; and the projections of `S` modulo `nG` are those of `X_f` and `X_g`. The group `S` is killed by `n`.

## The question

Kourovka Notebook 11.50, A. Mader, 1990: use the scheme `X_f` to *classify* certain extensions of `A` by `C`; the case `nC = 0` and `A` torsion-free is called interesting. The answer describes all isomorphisms between the middle groups. Whether it counts as the classification that was asked for is a matter of taste: `X_f ≅ X_g` holds if and only if such a triple exists, and to decide this one has to know the endomorphisms of `A ⊕ C`.

## The idea

An isomorphism `h: X_f → X_g` need not respect the subgroup `A`. But both groups contain `nG`, so `h` gives the two endomorphisms `u(a) = h(na)` and `v(b) = h^{-1}(nb)` of `G`. The graph of `h` lies between `L` and `R`, and what `u` and `v` do not see is the group `S`, the graph modulo `L`. Conversely the conditions say exactly that the preimage of `S` in `R` is the graph of an isomorphism.

## What it means for us

- **More than asked:** `A` need not be torsion-free.
- **Our pages:** none is touched.
- **Next question:** none that we would follow.
