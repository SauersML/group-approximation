---
rg: 2
id: amalgams-with-retract-kernels-are-sofic
kind: claim
title: An amalgam of two groups with amenable quotients that agree on the edge group is sofic when the quotient kernels are residually solvable and meet the edge group in a retract
distinct_from:
  elek-szabo-amalgams-over-amenable-subgroups-are-sofic: that needs an amenable edge group; here the edge group is arbitrary, for example free, and only its image in an amenable quotient is amenable.
  sofic-coset-action-makes-amalgam-double-sofic: that treats doubles over a subgroup with a sofic coset action; this treats two different vertex groups and assumes nothing about coset actions.
---
For a group `G` let `G^(0) = G` and `G^(n+1) = [G^(n), G^(n)]`. Call `G` *residually solvable* if the
intersection of all `G^(n)` is trivial.

**Theorem.** Let `Gamma = V *_E V'` be an amalgam (with `E -> V` and `E -> V'` injective). Suppose there are
normal subgroups `U` of `V` and `U'` of `V'` such that

1. `V/U` and `V'/U'` are amenable;
2. `U ∩ E = U' ∩ E`; call this group `R`;
3. `U` and `U'` are residually solvable;
4. `R` is a retract of `U` and a retract of `U'` (there are homomorphisms `U -> R` and `U' -> R` that are the
   identity on `R`).

Then for every `n >= 0` one has `U^(n) ∩ E = R^(n) = U'^(n) ∩ E`, the group

`Gamma_n = (V/U^(n)) *_(E/R^(n)) (V'/U'^(n))`

is an amalgam of two amenable groups and a quotient of `Gamma`, and every nontrivial element of `Gamma` has
nontrivial image in `Gamma_n` for all large `n`. Consequently `Gamma` is sofic.

**What it is for.** The edge group may be free of rank two, where no permanence theorem for soficity applies.
It is used for cyclic amalgams in `long-cyclic-amalgams-are-sofic`.
