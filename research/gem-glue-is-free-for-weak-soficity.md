---
rg: 2
id: gem-glue-is-free-for-weak-soficity
kind: claim
title: A group glued from pieces is weakly sofic exactly if some weakly sofic group contains fitting copies of the pieces, so a shrinking subgroup with switches is never an obstacle by itself
distinct_from:
  residually-finite-doubles-are-weakly-sofic: that is the case of doubles and free-lamp amalgams of residually finite groups; this is the criterion for all graphs of groups with weakly sofic pieces.
  gem-one-room-hotel-is-weakly-sofic: that has a residually finite group of moves and writes the models down by hand; this has any weakly sofic group of moves, without explicit models.
  contraction-trap-groups-are-sofic: that proves soficity when the base is residually finite and the shrunken copies are separable; this proves only weak soficity, but for every weakly sofic base and with no condition on the copies.
  residually-solvable-by-weakly-sofic-is-weakly-sofic: that is the closure property under extensions; this is its consequence for amalgams and HNN extensions.
---

**Statement 1.** Let `G` be the fundamental group of a graph of groups with vertex groups `G_v`. Then `G` is weakly sofic if and only if there is a homomorphism from `G` to a weakly sofic group that is injective on every `G_v`.

- *Amalgams.* `A *_C B` is weakly sofic exactly if `A` and `B` embed in one weakly sofic group so that the two embeddings agree on `C`.
- *HNN extensions.* `< A, t | t c t^-1 = phi(c), c in C >` is weakly sofic exactly if some weakly sofic group contains `A` and an element that conjugates every `c in C` to `phi(c)`.

**Statement 2 (switches).** Let `H` be weakly sofic, `L` any subgroup of `H`, and `X` weakly sofic. Then the amalgam of `H` and `L x X` along `L` is weakly sofic. For `X` infinite cyclic this is `< H, x | x commutes with L >`.

**Statement 3 (the seed).** Let `U` be weakly sofic, `phi: U -> U` an injective homomorphism, and `V = phi(U)`. Then

    S = < U, g, x | g phi(u) g^-1 = u for u in U,  x commutes with V >

is weakly sofic. If `V != U`, then `x` does not commute with `U` in `S`, but in every finite quotient of `S` the image of `x` commutes with that of `U`.

**What it excludes.** In finite groups without errors the seed is contradictory, by counting. Statement 3 says that with errors it is never contradictory for bi-invariant distances, whatever the group `U` is: rigid, not amenable, simple. So a proof that some group is
not weakly sofic must use a relation that does not follow from the relations of the seed, or start from a `U` that is already not weakly sofic.

**For other rulers this is different.** Soficity and hyperlinearity do not pass to such groups in general: a double of a residually finite group can be nonsofic (`residually-finite-doubles-are-weakly-sofic`, given a preprint).

**Literature.** The mechanism, a free kernel by Bass--Serre theory and an extension theorem, is the one of `residually-finite-doubles-are-weakly-sofic`. No literature search was made for this formulation, and we claim no novelty.
