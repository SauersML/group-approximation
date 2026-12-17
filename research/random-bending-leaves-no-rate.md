---
rg: 2
id: random-bending-leaves-no-rate
kind: claim
title: "Bending by random angles: a group that splits over an amenable subgroup with infinite centre, with a vertex group that is not amenable, has for every given rate a pair of actions with the same orbits whose coupling does not obey it"
artifacts: []
distinct_from:
  no-quantitative-orbit-equivalence-for-free-products: "That page treats free products, where the edge group is trivial, and shows more there: for every rate there are actions with the same orbits and no orbit equivalence at all with that rate. Here the edge group is infinite, the group can be one-ended, and the statement is about one coupling and all its fundamental domains."
  kazhdan-cocycles-into-hyperbolic-groups-have-one-rate: "That is the opposite half: hyperbolic groups with property (T), which never split, have one rate for all ergodic couplings with themselves."
---

**Status, 2026-12-16.** AI proof, AI review: a second AI agent, started by the author for this purpose, has read statement and proof and found them correct; its remarks are worked in. No human expert has read it, and nothing is formalized.

**Credit.** For amalgams the construction, conjugating the action of one side by a map into the edge group, is that of the "twisted actions" of Y. Kida, *Rigidity of amalgamated free products in measure equivalence*, [arXiv:0902.2888](https://arxiv.org/abs/0902.2888), Section 8.1. What is added here is the random choice with heavy tails, and the proof that no change of the fundamental domains repairs it.

**In plain words.** A closed surface can be cut along a curve, turned along the cut, and glued again. For the group a full turn is an automorphism, a Dehn twist. If the group acts on a probability space, one can make at every lift of the curve a different number of full turns, chosen at random. The new action has the same orbits as the old one. If very large numbers are not too rare, the given passage from one action to the other is long in a way that no change of coordinates removes.

## Words

`|.|` is a word length on the finitely generated group `G`. A *coupling* of `G` with itself is a measure space with commuting free measure preserving actions of two copies of `G`, each with a fundamental domain of finite measure. A fundamental domain of one copy gives a cocycle `c(g,x)` of the other copy with values in the first, and another domain gives `b(gx)^(-1) c(g,x) b(x)` for a measurable `b` with values in `G`. A *rate* is an unbounded nondecreasing function `φ: [0,∞) -> [0,∞)`. A cocycle is *`φ`-integrable* if for every `g` there is a `C` with `∫ φ(|c(g,x)|/C) < ∞`. Two free actions of `G` with the same orbits give a coupling. We say that a coupling *has the rate `φ`* if its fundamental domains can be chosen such that both cocycles are `φ`-integrable. (In Delabie, Koivisto, Le Maître and Tessera, [arXiv:2002.00719](https://arxiv.org/abs/2002.00719), the two domains are part of the coupling; here we are free to choose them.)

## Theorem

*Let `G` be finitely generated, and an amalgam `A *_C B` with `C != B` or an HNN extension `A *_C`. Let `A` be not amenable, and let `C` be amenable with infinite centre. Then for every rate `φ` there are two free ergodic probability measure preserving actions of `G` with the same orbits whose coupling does not have the rate `φ`.*

*The same is true for every group that contains such a `G` as a subgroup of finite index.*

**Corollary.** *Let `G` be a torsion-free hyperbolic group that is not cyclic and splits nontrivially over an infinite cyclic subgroup, for example the fundamental group of a closed surface of negative Euler characteristic. Then no rate serves all ergodic couplings of `G` with itself.*

Proof: `random-bending-leaves-no-rate-proof`.

## A splitting is enough, also when there are few automorphisms

If a one-ended hyperbolic group has infinitely many outer automorphisms, it splits over a virtually cyclic group (F. Paulin, with the theory of Rips and Sela). The converse is known to fail: G. Levitt, *Automorphisms of hyperbolic groups and graphs of groups*, [arXiv:math/0212088](https://arxiv.org/abs/math/0212088), Theorem 1.4, says exactly which splittings give infinitely many. For couplings any cyclic splitting is enough. The following groups are the exceptional case in Levitt's theorem; B. Barrett, [arXiv:1611.00652](https://arxiv.org/abs/1611.00652), uses the same construction. New here is only what is said about rates.

**Example.** Let `A` be a torsion-free hyperbolic group with property (T), and `c` in `A` an element, not 1, that is not a proper power. Let `G = A *_(c = b²) <b>`, that is, add a square root of `c`. This group is torsion-free, hyperbolic and one-ended, `Out(G)` is finite, and by the corollary no rate serves all its ergodic couplings with itself. The twist along `C = <c>` is the trivial automorphism, because `c` commutes with `b`. But a *random* twist is not trivial, since the two edges at the vertex of `<b>` get independent amounts. (The kernel of the map to `Z/2` that is trivial on `A` and not on `b` is the double of `A` along `c`, and it has infinitely many outer automorphisms.)

## What is open

For a one-ended torsion-free hyperbolic group that does not split over a cyclic group and does not have property (T), for example the fundamental group of a closed hyperbolic 3-manifold, we do not know whether one rate serves all ergodic couplings.

## Not claimed

The theorem is about a given coupling. It does not exclude that the two actions have another orbit equivalence, which gives another coupling, with a better rate.

## Search

On 16 December 2026: five web searches on quantitative orbit equivalence for groups that are not amenable, for surface groups and for twists, read in excerpts, and Section 8 of Kida's paper. The papers of Levitt and Barrett were found by the reader. We found no earlier statement on rates for such groups. Not searched: MathSciNet, Google Scholar.
