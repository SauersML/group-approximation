---
rg: 2
id: permutational-wreath-products-in-u-of-r
kind: claim
title: "For G with property (T), H of infinite index and B nontrivial and countable, the wreath product of B by G over G/H embeds in the unitary group of the hyperfinite II_1 factor if and only if G is residually finite, H is profinitely closed and B is abelian (from a text contributed by Banica)"
---
**Source.** Contributed by Teo Banica: *Product actions and Bernoulli shifts for discrete quantum groups*, <https://hexagonmath.org/abs/2612.01568v1>, 13 December 2026, Proposition 10.8. By the source the text was written by GPT and Claude with help from Teo Banica; Hexagon marks it "Primarily AI-generated text. Human understanding: some parts". The source compares the result with a criterion of Y. Cornulier for residual finiteness of such wreath products.

**Status.** Proved on the route below, which writes the proof of the source out in our words. No Lean, not refereed.

## Statement

Let `R` be the hyperfinite II_1 factor. Let `G` be a discrete group with property (T), `H` a subgroup of infinite index and `B` a nontrivial countable group. Let `B^(G/H)` be the direct sum of copies of `B` indexed by `G/H`, on which `G` acts by permuting the copies. Then the following are equivalent:

1. `B^(G/H) ⋊ G` embeds in `U(R)`;
2. `G` is residually finite, `H` is an intersection of subgroups of finite index, and `B` is abelian.

**Consequence.** Let `G` be an infinite group with property (T). The wreath product `(Z/2) ≀ G` embeds in `U(R)` if and only if `G` is residually finite: take `H = 1`, which is an intersection of subgroups of finite index exactly when `G` is residually finite.
