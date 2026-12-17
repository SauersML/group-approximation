---
rg: 2
id: networks-hold-bits-for-ever-or-lose-one-at-once
kind: claim
title: "A network whose cells are corrupted at a small rate either loses every bit in constant time or can hold linearly many bits for ever; it can hold them exactly if it cannot be cut cheaply into small pieces"
---

**Setting.** `G` is a finite graph with `n` vertices, all of degree at most `D`, `D >= 1`, and at most `B_r` vertices in every ball of radius `r`. Every vertex carries a cell with a state. A *rule of radius r* gives each cell a new state that depends on the states in the `r`-ball around it, at every step, all cells at once. The state sets are arbitrary, the
rule may depend on the vertex and on time, and it may use randomness that is independent of the start. After every step an adversary rewrites the states of at most `εn` cells, `0 < ε <= 1`.

`G` is *(η, δ)-cuttable* if one can remove at most `δn` vertices so that every remaining component has at most `ηn` vertices.

**Theorem.**
1. *Lost at once.* If `G` is `(ε/2, ε/(2B_r))`-cuttable, there is an adversary who knows only the graph and `r`, and who makes the state of the whole network independent of its start within `5/ε` steps, whatever the rule of radius `r` is.
2. *One bit for ever.* If `G` is not `(η, δ)`-cuttable, then a weighted majority rule on two states holds one bit for ever, against an adversary who knows everything and has `ε = η/128`. Its radius depends only on `D, η, δ`.
3. *Linearly many bits for ever.* Under the same hypothesis some rule, with radius and number of states depending only on `D, η, δ`, has at least `2^(ηn)` starts that stay distinguishable for ever, against `ε = η/12800`.

**Meaning.** Fix `D`. For a family of graphs these are equivalent: for some `ε, r` every member can hold one bit for more than `5/ε` steps; for some `ε, r` every member can hold linearly many bits for ever; for some `η, δ > 0` no member is `(η, δ)`-cuttable. So for a family, with `ε` and `r` free, the time a bit survives jumps from `5/ε` to infinity, and the capacity
jumps from less than one bit to a fixed share of the cells. For one graph and one fixed pair `(ε, r)` the two halves leave a wide range open. Expanders are examples. Grids, planar graphs and all other infinite hyperfinite families are not.

**Computation.** Part 2 also gives reliable computation: let each cell hold `m` bits, take the majority in every coordinate, then apply any function of the `m` bits. The bound on the wrong cells does not change.

**Part 1 for quantum rules.** The proof of part 1 holds word for word if the cells are quantum systems and the rule is a channel under which the reduced state of a set of cells depends only on the reduced state of its `r`-neighbourhood. Which networks can hold a qubit is not answered here.

**Known part.** That well chosen expanders hold linearly many bits for ever against failures of a constant share of the components at every step is known: Chilappagari and Vasic, *Reliable memories built from unreliable components based on expander graphs*, Theorem 1 (https://arxiv.org/abs/0705.0044), after Taylor and Kuznetsov for independent failures. The code below is a Tanner code in the sense of Sipser and Spielman. We found no earlier
statement of the exact condition for all networks, or of the two jumps, in web searches on 16 December 2026. That is not a proof that there is none.
