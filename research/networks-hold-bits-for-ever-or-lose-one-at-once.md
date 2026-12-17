---
rg: 2
id: networks-hold-bits-for-ever-or-lose-one-at-once
kind: claim
title: "A family of networks of bounded degree, corrupted at a small rate by an adversary, either loses every bit in constant time or can hold linearly many bits for ever; it can hold them exactly if the treewidth is linear in the number of cells"
---

**What is meant.** A *network* is a finite graph `G` with `n` vertices, all of degree at most `D`, `D >= 1`. Every vertex carries a cell with a state. A *rule of radius r* gives all cells new states at once, step after step; the new state of a cell depends on the states in the `r`-ball around it. The state sets are arbitrary, the rule may depend on the vertex and on time, and
it may use randomness that is independent of the start. After every step an *adversary of rate ε*, `0 < ε <= 1`, rewrites the states of at most `εn` cells of its choice. The network *holds* `m` bits for some time if there are `2^m` starts such that, whatever the adversary does, the state at that time still tells which of them it was. Let `B_r` be a bound for the size of the
`r`-balls.

`G` is *(η, δ)-cuttable* if one can remove at most `δn` vertices so that every remaining component has at most `ηn` vertices.

**Theorem.**
1. *Lost at once.* If `G` is `(ε/2, ε/(2B_r))`-cuttable, there is an adversary of rate `ε` who knows only the graph and `r`, and who makes the state of the whole network independent of its start within `5/ε` steps, whatever the rule of radius `r` is.
2. *One bit for ever.* If `G` is not `(η, δ)`-cuttable, then a weighted majority rule on two states holds one bit for ever against an adversary who knows everything, of rate `η/128`. Its radius depends only on `D, η, δ`.
3. *Linearly many bits for ever.* Under the same hypothesis some rule, with radius and number of states depending only on `D, η, δ`, holds at least `ηn` bits for ever against such an adversary of rate `η/12800`.
4. *Treewidth.* If `G` is `(η, δ)`-cuttable, then `tw(G) < (η + δ)n`. If it is not, then `tw(G) + 1 > ηδn`.

**For a single network.** If some rule of radius `r` holds anything for more than `5/ε` steps against every adversary of rate `ε` who knows only the graph and `r`, then some rule holds at least `εn/2` bits for ever against the all-knowing adversary of rate `ε/25600`. Its radius and number of states depend only on `D, ε, r`. This is parts 1 and 3 with `η = ε/2`, `δ = ε/(2B_r)`.

**For a family of networks of bounded degree** these are equivalent:
- for some `ε, r` every member can hold one bit for more than `5/ε` steps;
- for some `ε, r` every member can hold a fixed positive multiple of `n` bits for ever;
- for some `η, δ > 0` no member is `(η, δ)`-cuttable;
- `(tw(G) + 1)/n` is bounded below by a positive constant.

Expanders are examples. If `tw(G_n) = o(n)` along a sequence, then for every `ε` and `r` all large members lose everything within `5/ε` steps: grids, planar graphs, all other hyperfinite sequences, and also some that are not hyperfinite, such as `√n` disjoint expanders with `√n` vertices each.

**Chosen places are worse than random places.** With independent random faults Toom's rule holds a bit on `Z²`. When the adversary chooses the places, every large grid loses everything.

**A fixed memory can also compute.** In part 2 let each cell hold `m` bits, take the majority in every coordinate, then apply any function of the `m` bits. The bound on the wrong cells does not change. Here every cell carries out the whole computation on the same `m` bits; this is not a computation with linearly many bits.

**Quantum rules.** The proof of part 1 holds word for word for quantum systems, if the reduced state of any set of cells after a step depends only on the reduced state of its `r`-neighbourhood before.

**Known part.**
- Well chosen expanders hold linearly many bits for ever against failures of a constant share of the components at every step: Chilappagari and Vasic, *Reliable memories built from unreliable components based on expander graphs*, Theorem 1 (https://arxiv.org/abs/0705.0044), after Taylor and Kuznetsov for independent failures. The rule in part 3 uses Tanner codes as Sipser and Spielman do.
- One bit under majority rules on trees and tilings, where chance chooses the faulty cells and an adversary their states: Pippenger and McCann (https://arxiv.org/abs/0709.0967, https://arxiv.org/abs/1207.5550). They remark that expansion is what matters in their examples.
- For hereditary classes of bounded degree, sublinear treewidth, sublinear separators and the absence of expanding subgraphs of linear size are equivalent: Böttcher, Pruessmann, Taraz and Würfl (https://arxiv.org/abs/0910.3014).

We found no earlier statement of the exact condition for all networks, or of the two jumps, in web searches on 16 December 2026. The form with treewidth and the statement for a single network were proposed by the reader `ref-counting`.
