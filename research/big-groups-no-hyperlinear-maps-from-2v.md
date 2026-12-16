---
rg: 2
id: big-groups-no-hyperlinear-maps-from-2v
kind: claim
title: From Brin's group 2V alone, Sym(N), U(l^2), Homeo of the Cantor set, Aut of Lebesgue space and U(L(2V)) have no nontrivial homomorphism to a locally hyperlinear group
distinct_from:
  big-groups-have-no-maps-to-hyperlinear-groups: that rests on the binary Leavitt unit group, and so on a 2026 preprint about Kazhdan subgroups, and has the factor of that group in item 5; this rests on the tracial collapse of 2V and has L(2V) in item 5.
  simple-nonhyperlinear-group-closes-big-groups: that is the implication for any simple nonhyperlinear group; this is the instance H = 2V.
---

A group is *locally hyperlinear* if all its countable subgroups are hyperlinear.

**Statement** (given `brin-2v-tracial-collapse`). Every homomorphism from `Sym(N)`, `U(l^2)`, `Homeo(C)` for the Cantor set `C`, `Aut([0,1], lambda)` or `U(L(2V))` to a locally hyperlinear group is trivial. The groups are taken without topology.

**Trust.** Everything rests on `brin-2v-tracial-collapse`: a long written proof with one review by an AI agent of this program (`research-reviews/brin-2v-tracial-collapse-proof.md`), no outside expert. That every map from `2V` to a tracial matrix ultraproduct is trivial, which is what is used here, is also proved in Lean by another argument (`brinTwoV_noImitation` in `GroupApproximation/TwoTapes/Main.lean`, commit 931aff432). Its proof is itself an unpublished manuscript of 2026; it uses no other 2026 preprint and no property (T). For the first four groups there are now two supports with different main inputs: this one, and `big-groups-have-no-maps-to-hyperlinear-groups`. They share the reduction and the simplicity theorems cited there, and neither has been seen by an outside expert.

**What does not follow.** Item 5 of the other claim, about the factor of the Leavitt unit group, is not proved here. Nothing is said about approximation in the operator norm: the collapse of 2V is stated for the normalized Hilbert--Schmidt norm.

Literature: see the other claim. This is not a priority claim.
