---
rg: 2
id: kazhdan-infinite-center-subgroups-of-brin-groups
kind: claim
title: "For all large n the Brin group nV contains a group with property (T), infinite cyclic center and no finite quotients"
distinct_from:
  kazhdan-subgroups-of-fp-simple-groups-can-have-infinite-centre: "that finds a Kazhdan group with infinite center in some finitely presented simple group, but its center is seen by finite quotients; here the group has no nontrivial finite quotient, and the host is a Brin group"
  labelled-brin-groups-inherit-property-t: "that is property (T) of this group; this adds its center, its lack of finite quotients and its embedding in a Brin group"
---

There is `n_0` such that for every `N > n_0` the Brin group `NV` contains a subgroup `K` with property (T), with infinite cyclic center, and with no
nontrivial finite quotient.

More precisely, let `n >= 1`, let `X` be the `n`-fold product of the Cantor set, and suppose that `nV` has property (T). Then `K = LC(X,Z) x| nV` has
property (T), its center consists of the constant maps, it has no nontrivial finite quotient, and it embeds in `(n+1)V`.

**What it decides.**
- `kazhdan-subgroups-of-brin-thompson-groups-have-finite-center` is false as stated.
- `fp-simple-group-with-kazhdan-subgroup-of-non-residual-centre` is true, since `NV` is finitely presented and simple.

**What it does not decide.**
- The case of `2V` (`kazhdan-subgroups-of-2v-have-finite-center`).
- Whether Deligne's lattices or the Torelli quotients embed in some `nV`. This only removes one possible reason why they might not.

The bound `n_0` is the one in the theorem of Sauer and Schesler, who give no value. By `brin-all-finite-tapes-kazhdan`, every `N >= 3` would do. Status of that result: written proof,
reviewed by AI agents only; no human expert and no proof assistant has checked it; large `n` is due to Sauer and Schesler (preprint).
