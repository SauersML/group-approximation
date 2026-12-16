---
rg: 2
id: one-group-with-retreat-depth-near-half-the-length
kind: claim
title: "There is a finitely generated group with elements of growing length whose retreat depth comes as close as one likes to half of the length, which is the most possible"
distinct_from:
  retreat-depth-can-be-half-the-length: "that has ratio exactly 1/2, but with a new group for each length; here one group does it for infinitely many lengths, with ratios tending to 1/2"
  deep-dead-ends-for-every-generating-set: "that makes the retreat depth unbounded in one group for every generating set, with no control of the ratio; here the ratio is optimal, for one generating set"
---

**In plain words.** In a maze you may stand at a place from which every way out first leads back towards the entrance. In the Cayley graph of an infinite group, the *retreat depth* of a place says how far back one must go before one can get away for good. It is never more than half of the way to the entrance. In the families of examples reported in the two papers named below, such as the lamplighter group, it is at most a quarter for all long ways. Here is one group in which it comes as close to a half as one likes, for places farther and farther away.

**Words.** `S` is a finite generating set of an infinite group `G`, `|g|` is the word length and `B(r)` the ball. The *retreat depth* `rd(g)` is the least `d ≥ 0` such that `g` lies in an infinite component of the Cayley graph without `B(|g| - d - 1)`. In every infinite finitely generated group `rd(g) ≤ |g|/2`.

## Statement

For each `k ≥ 2` there are a group `G` with `k` generators and elements `x_1, x_2, ...` of `G`, central and of order 2, with

`|x_j| -> ∞` and `rd(x_j)/|x_j| -> 1/2`.

The same holds for the *strong depth* (how far each path to a longer element must go back), for suitable elements `y_j`. The group `G` is an extension of a limit of torsion-free hyperbolic groups by the direct sum of the groups `<x_j>`.

DERIVATION
one-group-with-retreat-depth-near-half-the-length-proof

## The question that this answers

B. Gapinski, M. Horak and T. Weber, *Strong depth and quasigeodesics in finitely generated groups*, Involve 9:3 (2016), 367–377, prove that the strong depth is at most half of the length (Theorem 2.2). They report families with ratio up to 1/4, define `Ω(G)` as the upper limit of the ratio for growing length, "and ask if there are groups for which `Ω(G) = 1/2`" (p. 372). The answer is yes.

J. Brieussel and A. Gournay (arXiv:1606.02506, Question 9.3) ask whether the ratio `rd(x)/|x|` can be arbitrarily close to 1/2. If the group may change with the length, [lamps on a ring](retreat-depth-can-be-half-the-length.md) are enough. Here the group stays the same.

**Searched on 16 December 2026:** five web searches (excerpts only), the index of this repository, and the two sources. Semantic Scholar lists six papers that cite arXiv:1606.02506 and one that cites the article in Involve (arXiv:2406.16794, which uses only its Theorem 3.3 on quasi-geodesic rays); their texts were searched, and none of them discusses the ratio. pal-scout searched the listings of arXiv and DataCite for "retreat depth", "dead-end depth" and "dead ends" and found no other paper on it. We found no earlier answer.

**Does it follow quickly from known results?** We tried, and searched three more times for this. Small cancellation over hyperbolic groups (Olshanskii, Osin) makes unbounded retreat depth easy, but as far as we see not a ratio near 1/2: the relators needed here agree with each other on almost half of their length, and small cancellation asks for short common pieces. The papers on dead ends that we found (Cleary, Riley, Taback, Lehnert, Warshall) do not treat the ratio. Shorter ways that pal-scout and we tried fail, by rough counts (see Attempts). So we know no short way, which does not prove that there is none.

## The idea

Take very many relators of length about `ℓ`: one for *each* element `q` of length `a`, a little less than `ℓ/2`, that begins with `q`. Do not kill them, but make them all equal to one central element `x` of order 2. Then over each `q` there are two elements, `q` and `qx`. The second one can be reached by reading the rest of the relator backwards, with about `ℓ/2` letters. Whoever walks from `x` to infinity must come past some `qx`. So if `x` has length about `ℓ`, its retreat depth is about `ℓ/2`.

**The difficulty** is that several relators together can give a shorter word for `x`. There must be about as many relators as elements of length `a`. This is density `a/ℓ` in the sense of Gromov's random groups, just below the critical density 1/2, where random relators overlap a great deal: a rough count for three random relators would allow a ratio of only 1/3.

**The way around it** is to choose the ends of the relators and not to leave them to chance. The beginnings `q` are prescribed, all of them, also very regular ones. For the ends the Lovász local lemma gives a choice in which the relators have no more in common than a count of free letters allows. From this alone it follows that no diagram with at least one relator has a boundary shorter than about `ℓ` (Step 4 of the proof). A linear isoperimetric inequality follows too, by the local-to-global principle, so the quotient is again hyperbolic. Then one repeats the step at a much larger scale.

**What may be useful elsewhere.** Over a free group the step has its own page, with a sharper statement and a proof on two pages: [relators with every beginning shorter than half](relators-with-every-beginning-shorter-than-half.md). Proposition 1 of the proof: over a torsion-free hyperbolic group one can prescribe *every* element of length `(1/2 - δ)ℓ` as the beginning of a relator of length about `ℓ`, and still have a hyperbolic quotient in which nothing shorter than about `(1 - δ)ℓ` dies. This is a version of random quotients just below density 1/2 with a guarantee for all beginnings at once.

## What it is not

- The generating set is fixed. We do not know whether the ratio can be close to 1/2 for all generating sets of one group.
- `G` is given by infinitely many relators. Finitely presented groups can have unbounded retreat depth too, see [Diestel–Leader groups](finitely-presented-with-unbounded-retreat-depth.md), but there our elements have a ratio of at most 1/5. We do not know how close to 1/2 it can come.
- For a group in which the ratio is *exactly* 1/2 for infinitely many elements we have no example.

## Attempts

These came before the proof, or show other limits.

1. **Rings of all sizes in one group.** The groups with ratio exactly 1/2 are lamps on a ring of `n + 1` places with a walker on the line. In the product of all these groups, the subgroup generated by the common lamp and the common step is the usual lamplighter group on the line, since only finitely many lamps are on. There the rings are gone. *What would revive it:* lamps that are seen by one ring only and that still cost little to switch.
2. **Random relators without a choice.** Diagrams with three relators then have boundaries as short as about `3(1 - 2a/ℓ)ℓ`, so `x` keeps length about `ℓ` only for `a ≤ ℓ/3`. This would give the ratio 1/3. It is a rough count, not a proof.
3. **A lamplighter-like group with central commutators.** For lamps `a_i` on the line whose commutators `[a_i, a_{i+k}] = c_k` are central and independent, the element `c_k` has length about `4k`. If the walker then goes out along the line, the length falls to about `3k` at distance `k` and grows afterwards. So `c_k` gives a ratio of at most about 1/4.
4. **The same commutators with a period** (pal-scout). If the values `[a_i, a_{i+j}]` are repeated along the line with a period `m`, so that they behave like a ring, a path that switches on one lamp at each end keeps the ratio at about 1/4. This is a rough count, not a proof.
5. **Rings of lamps with central values inside `A wr Z`, with `A` infinite** (pal-scout). This fails, because one can go to infinity through the lamps themselves without going back.
