# Tiles in torsion groups: which known methods stop, and why

Status 2026-12-16. The question (Chou, Weiss; Kourovka 8.9): does every finite subset of a group G lie in a finite set T such that G is a disjoint union of left translates of T? Root page: `every-group-is-monotileable`. Here all elements of G have finite order, G is infinite and finitely generated.

## Three kinds of infinite torsion groups

1. **Residually finite ones** (Grigorchuk, Gupta and Sidki, Golod and Shafarevich). Settled long ago: a finite quotient in which a given finite set stays injective gives a tile.
2. **Groups with small supports.** Settled: `micro-supported-groups-are-monotileable`. This includes simple ones, see `simple-torsion-groups-with-folner-tiles`; these are amenable, and the tiles can even be almost invariant.
3. **Groups made by small cancellation over hyperbolic groups** (free Burnside groups of large exponent, Tarski monsters, many others). Some of them are settled by the method at the end of this note: `torsion-limits-of-hyperbolic-groups-can-be-tiled`. For the two named kinds the question is open as far as we know. Classical small cancellation groups C'(1/6) are not in this list: they are finite, or cyclic up to finite index, or contain two independent loxodromics on a hyperbolic space (Gruber and Sisto), and then they are settled.

## What stops in the third kind

| method | what it needs | why it stops |
|---|---|---|
| finite quotients | enough of them | a Tarski monster has none; an infinite finitely generated group of bounded exponent has too few (Zelmanov) |
| extensions, unions, free products | smaller pieces that are settled | a Tarski monster is simple, and its proper subgroups are cyclic |
| small supports | nontrivial elements supported in every open set | proved: the group then has elements of arbitrarily large order, `micro-supported-groups-have-unbounded-exponent`. So bounded exponent is excluded. If all abelian subgroups are cyclic it is excluded too, since elements with disjoint supports commute |
| one or two long loxodromic elements (MacManus and Mineh; our pages on hyperbolic spaces) | an element of infinite order | there is none |
| ping-pong on any space, with any number of players | the hypotheses of `ping-pong-tile-lemma` | proved: they force an element of infinite order, `ping-pong-tiles-exclude-torsion-and-amenability` |
| almost invariant tiles (Ornstein and Weiss) | amenability | free Burnside groups of large odd exponent are not amenable (Adian), nor are Ol'shanskii's Tarski monsters |
| a tile that moves freely | exchanges of tiles that move one hole anywhere | impossible in every group, Attempt 1 on the root page |

The two entries marked "proved" have complete proofs on their pages. The remark on abelian subgroups: in an infinite Hausdorff space without isolated points there are two disjoint nonempty open sets, and inside one of them two disjoint ones again, and so on. So a micro-supported group contains infinite direct sums of nontrivial cyclic groups.

## What does not stop

The ping-pong lemma chooses for *every* group element one translate, by a rule that looks only at a direction. This rule is what creates an element of infinite order. A tiling does not need a rule. It is enough to peel finite sets, one element at a time. This leads to a method in three steps; each has a page with a complete proof and a review.

1. **Peel.** If every nonempty finite set B has an element x such that one of finitely many shapes xQ_i meets B in x only, then T is a tile. If a fixed proportion of the elements of B has this property, then T stays a tile in every quotient that lifts back by a random section with few errors: `peelable-tiles-survive-random-sections`.
2. **Hyperbolic groups have such tiles**, around any finite set: `hyperbolic-groups-have-peelable-tiles`.
3. **Killing a long power xⁿ gives such a quotient**, with error of order 1/n: `long-power-quotients-have-random-sections`. The kernel has an exact transversal described by inequalities, one for each long relator loop; choosing the place of the cut on each loop at random gives the random section.

*Result:* `torsion-limits-of-hyperbolic-groups-can-be-tiled`. Every hyperbolic group that is not virtually cyclic and has no nontrivial finite normal subgroup has an infinite torsion quotient without nontrivial finite quotients that is monotileable.

**Where the method stops now.**

- *Tarski monsters.* Besides powers one has to kill long words that put a generator into a given subgroup. Step 3 uses only that the relator has long translation length compared with the overlaps of its translates. So it should work for such words too, but this is not written.
- *Bounded exponent* (free Burnside groups with one large exponent n). The construction above does not reach them. There the exponent of each step is chosen after the tile, and here all steps have the same n. At every length there are relator loops wⁿ of about that length, so no scale is free of loops. We see no reason why the statement must fail, and there is a heuristic that it holds for large n (not proved, not reviewed). Choose the three long elements z_i of length L without subwords u⁵. A set B without free elements gives a finite graph made of paths of length about L, with at least three of them at each point. A loop wⁿ that runs along such paths has |w| ≥ L/5, since otherwise a path would contain a fifth power; so its length is at least nL/5. If each loop has a part of its own of a fixed proportion, as in small cancellation, then there are at most C/(nL) independent loops per unit of length, while three paths at each point force at least c/L. For n > C/c this is a contradiction. *What is missing:* the statement about the parts of their own, for all ranks together, with the diagrams of Ol'shanskii or the geometry of Delzant and Gromov.

**With several shapes the answer is known.** Seward ([arXiv 1104.1231](https://arxiv.org/abs/1104.1231), Theorem 1.12) proved that every countable group can be tiled by finitely many shapes of equal size, one of which contains a given finite set.
