---
rg: 2
id: locally-finite-by-free-groups-are-lef
kind: claim
title: "A free group acting on a locally finite group in any way gives a semidirect product that embeds locally into finite groups"
---

**ESTABLISHED.** Proof: `locally-finite-by-free-groups-are-lef-proof`.

**Theorem.** Let `H` be a locally finite group (every finite subset lies in a finite subgroup), `F` a free group, and let `F` act on `H` by automorphisms. Then for every finite subset `K` of `G = H ⋊ F` there are a finite group `Q` and an injective map `φ : K → Q` with `φ(k)φ(k') = φ(kk')` whenever `k, k'` and `kk'` lie in `K`. So `G` is LEF, hence sofic and MF.

**What it is for.** Let `F` act on a Cantor set `Y` in a paradoxical way, so that `Y` is worth two disjoint copies of itself, and let `H` be the group of locally constant functions from `Y` to a finite group `S`. One could hope that finite matrices can't imitate `H ⋊ F`, because a finite world gives every part of `Y` a price that no move changes. The theorem says that they can, for every action of a free group and every `S`. The price that would have to be additive isn't additive: in the regular representation of a finite subgroup, the vectors moved by functions that live on disjoint parts of `Y` aren't orthogonal.

**What it does not cover.** Groups with relations in place of `F`. There the permutations in the proof would have to satisfy these relations too.

**Related.** `finite-packet-functoriality-has-positive-regular-profile` says that restriction and conjugation of finite subgroups alone never give a contradiction. Here the group elements are realized too, and exactly.

**Status.** The proof is by an AI agent; a second AI agent has read it and found no error. We expect the theorem to be known and do not claim that it is new.
