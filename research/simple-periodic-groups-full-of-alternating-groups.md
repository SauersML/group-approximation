---
rg: 2
id: simple-periodic-groups-full-of-alternating-groups
kind: claim
title: "Every countable residually finite periodic group embeds in a countable simple periodic group in which every finite subgroup lies in a finite alternating group: Kourovka 20.57 has the answer no (Di Siena)"
---
**Source.** Bernardo Giuseppe Di Siena, [*On periodic groups saturated by finite alternating groups*](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/10/20.57.pdf), 2026, Theorem 1.1.

**Status.** A note. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 20.57 as solved by it and calls it an AI solution confirmed by V. D. Mazurov, who posed the problem. The route below writes the proof out in our words.

## Statement

A group is *periodic* if all its elements have finite order.

**Theorem.** Let `H` be a countable residually finite periodic group. Then `H` is isomorphic to a subgroup of a countable nonabelian simple periodic group `G` in which every finite subgroup is contained in a subgroup isomorphic to `Alt(m)` for some `m ≥ 5`.

## What it answers

Problem 20.57 (V. D. Mazurov): is a periodic group locally finite if each of its finite subgroups lies in a subgroup isomorphic to a finite alternating group? No: let `H` be an infinite finitely generated periodic group that is residually finite, for example the Gupta-Sidki 3-group. Then `G` contains `H`, so it is not locally finite.

## Consequences

- The group `G` of the proof is locally embeddable into finite groups (LEF): it is the union of an increasing sequence of residually finite groups `P_n`, so every finite subset of `G` lies in some `P_n` and is mapped injectively, together with its products, to a finite quotient of `P_n`.
- If `H` is amenable, then the group `G` of the proof is amenable: `P_(n+1)` is an extension of a finite power of a subgroup of `P_n` by a finite group. If `H` is also infinite and finitely generated, for example the first Grigorchuk group (periodic, residually finite, and amenable because of its intermediate growth), then `G` is a countable simple periodic amenable group that is not locally finite.
