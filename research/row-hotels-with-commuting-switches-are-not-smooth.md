---
rg: 2
id: row-hotels-with-commuting-switches-are-not-smooth
kind: claim
title: "If the rooms of a hotel lie in a row under an element of the copied group, and the switches commute, then the central element c is trivial in every action by C^1 diffeomorphisms of the closed interval; this covers the group with eight generators that is not hyperlinear"
distinct_from:
  smooth-hotels-copy-only-neutral-elements: "That gives conditions which every C^1 action of a hotel satisfies, and no contradiction. This gives a contradiction, under two more hypotheses on the hotel."
  towers-force-hyperbolic-fixed-points: "That excludes C^1 actions with a finitely generated tower or a copy of Thompson's group F inside the copied group. Here there is no tower; the switches in the rooms are counted."
  independent-switches-exclude-hoelder-derivatives: "That needs derivatives with a Hölder condition and works for every hotel with three rooms. This needs only continuous derivatives, but a special hotel."
---

**In words.** The group `A` works in a hotel whose rooms lie in a row, and an element `h` of `A` leads from each room to the next one. In an action by C^1 maps of `[0,1]` all elements of `A` have derivative 1 at all their fixed points. So a product of `n` elements of `A` changes lengths only by a factor that is not exponential in `n`, *whatever finite set of elements we use*. Now go along `n` rooms, and in each room put the switch at one of `M` places. This gives `M^n` positions, and all of them are reached from one position by elements that shorten an interval at most by a factor `C^n`, where `C` does not depend on `M`. If `M` is larger than `C`, there is no space for `M^n` disjoint intervals. So in some room the switch has almost no freedom: every element of `A` moves it by a fixed amount, and commutators do not move it at all. But the hotel contains the switch again, hidden deep inside commutators of commutators, and there it has to move something.

## The theorem

`Diff` is the group of orientation-preserving C^1 diffeomorphisms of the closed interval `[0,1]`.

**Theorem F (rooms in a row, commuting switches).** Let `G` satisfy (H0) to (H4) of `nonhyperlinear-by-copies-of-a-perfect-group`, where the set of rooms is the set of all integers, and suppose moreover:

- (R) there is an `h` in `A` such that `p_n = h^n p_0 h^-n` for all integers `n`;
- (S) any two conjugates of `x` in `G` commute.

Then every homomorphism from `G` to `Diff` sends `c` to 1.

**Corollary.** Let `G_0` be the group with eight generators of `locally-indicable-not-hyperlinear-from-a-free-group-proof`, for any choice of the map `alpha` and of the function `phi` made there. Every homomorphism from `G_0` to `Diff` sends `c` to 1. So `G_0` is not isomorphic to a group of orientation-preserving C^1 diffeomorphisms of `[0,1]`.

## Remarks

1. *What is used where.* Derivative 1 at the fixed points of `A` (Theorem A) is used in Step 1, in Step 3 and in (c). That `h` is in `A` is used to count: one walk along the row visits `n` rooms, and it costs almost nothing. (S) is used only for the ordered group in Step 2. That `A` lies in `[P,P]` gives the deeper switch in Step 0, and it is needed for (a).
2. *Where it stops.* We do not know whether a group that satisfies the criterion, but not (R) or not (S), can have a C^1 action on `[0,1]` in which `c` moves a point.

## Attempts

- *A tower inside `A`* would have excluded the example with eight generators in the way of `towers-force-hyperbolic-fixed-points`, Corollary 3. We found none (2026-12-16). Counting the positions of the switches replaced it.

**Novelty.** The searches of 2026-12-16 had the topic words C^1 actions on the interval, locally indicable groups without C^1 actions, wreath products, hyperbolic fixed points. Finitely generated, locally indicable groups without faithful C^1 actions on the interval are known: Navas (arXiv:0902.4709), Bonatti, Monteverde, Navas and Rivas (arXiv:1309.5277), Bonatti, Lodha and Triestino (arXiv:1706.05704); we saw excerpts only. For Theorem F we found no source.

**Status.** Proved by hand in `row-hotels-with-commuting-switches-are-not-smooth-proof`. One AI agent who had not seen it before checked every line and found it correct, with small repairs of wording. No human expert has read it, and it is not formalized.
