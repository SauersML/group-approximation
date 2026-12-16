---
rg: 2
id: ping-pong-tiles-exclude-torsion-and-amenability
kind: claim
title: If the ping-pong tile lemma applies to a nonempty finite set, the group is nonamenable and has a free subsemigroup of rank two
---
**Setting.** The lemma `ping-pong-tile-lemma` completes a finite subset F of a group G to a tile T = F ∪ {z_1, …, z_k}, from sets K_i and W_i in a space on which G acts.

**Statement.** Suppose that all hypotheses of `ping-pong-tile-lemma` hold for a nonempty finite set F. Then

1. some element of G has infinite order, and G contains a free subsemigroup of rank two;
2. G is not amenable.

**Use.** The lemma can never complete a nonempty finite set to a tile in a torsion group or in an amenable group, whatever the space and the sets are. (For empty F it can: with G = Y = ℤ, z_1 = 0, z_2 = 1, K_1 = W_1 = {n ≤ 0}, K_2 = {n ≥ 0} and W_2 = {n ≥ 1} it gives the tile {0, 1}.) This includes all its applications on this graph: extreme boundaries, hyperbolic spaces and buildings. A method for Tarski monsters or free Burnside groups has to be of another kind.

**What it does not say.** Other tiles built from a forest of translates are not excluded in nonamenable torsion groups. Part 2 uses only this: |T| ≥ 3, every x in G has a translate c(x)T that contains it, and the sets c(x)T \ {x} are pairwise disjoint.
