---
rg: 2
id: non-mf-via-a-paradoxical-market
kind: route
title: "Dead. Let a free group trade the parts of a space so that everybody gets richer, with a finite group as the currency"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-locally-finite-by-free-group-is-not-mf
---

**This road is closed** as long as the group of moves is free. The obstacle is a theorem: `locally-finite-by-free-groups-are-lef`.

**The idea.** A free group `F` acts on a Cantor set `Y` so that `Y` is worth two disjoint copies of itself, as in the paradox of Banach and Tarski. Let `H` be the group of locally constant functions from `Y` to a finite group `S`, and `G = H ⋊ F`. In a finite world every part of `Y` should have a finite price that no move changes. Two copies of the whole for the price of one would make this price 0, and `H` would die in every model by matrices. There are finitely many moves and only two copies, not infinitely many copies moved by one move.

**How far it got.** The argument would work if a model gave orthogonal projections to disjoint clopen sets, compatible with the moves. The rank would be the price.

**Where it dies.** The relations of the group don't give such projections. In the regular representation of a finite subgroup of `H`, every part of `Y` has a share in nearly all vectors. The shares of disjoint parts overlap, so they don't add up. At these prices all trades balance, and one finds exact models by finite permutations.

**What is not closed.** Groups of moves with relations. The permutations that carry out the moves are determined only up to large centralizers. One would need relations between the moves that no choice satisfies, so relations that speak about the multiplicity spaces.
