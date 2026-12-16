---
rg: 2
id: whether-full-groups-have-hotels-depends-on-the-action
kind: claim
title: The same amenable group, for example BS(1,m) with m >= 2, has a free minimal action on the Cantor set whose topological full group contains F wr Z for every finite group F, and another one whose topological full group contains no wreath product of a non-abelian group with Z
distinct_from:
  a-hotel-with-an-invariant-measure-needs-fast-orbits: that excludes hotels when the acting group grows slowly; this treats groups of exponential growth, where both cases occur.
  aperiodic-full-groups-lift-along-factor-maps: that is the lifting step for actions of Z and of free actions; this uses it for topologically free actions, together with coinduction, to pass hotels from a subgroup to a bigger group.
---

The *topological full group* `[[G, X]]` of an action of a countable group `G` on a compact space `X` is the group of all homeomorphisms `f` of `X`
for which there is a locally constant map `c : X -> G` with `f(x) = c(x) x`. A *hotel* is a pair `(A, t)` of a non-abelian subgroup
`A` and an element `t` such that `A` commutes with `t^k A t^-k` for every `k >= 1`. For example, `A wr Z` contains one if `A` is not abelian.
`BS(1,m)` is the group with generators `a, s` and the relation `s a s^-1 = a^m`.

**Theorem.**

1. *No hotel.* If the action of `G` on a Cantor set `X` is equicontinuous, then `[[G, X]]` contains no hotel. So every infinite
   residually finite countable group has a free minimal action on a Cantor set without a hotel in its topological full group.
2. *A hotel.* Let the countable group `G` contain a subgroup isomorphic to `BS(1,m)` for some `m >= 2`, or to `L wr Z` for some
   group `L != 1`. Then `G` has a free minimal action on a Cantor set whose topological full group contains `F wr Z` for every finite
   group `F`.
3. *Bigger groups keep hotels.* Let `H` be a subgroup of the infinite countable group `G`, and let `H` act minimally and topologically freely on
   a compact metrizable space `X`. Then `G` has a free minimal action on a Cantor set `M` such that `[[H, X]]` embeds in `[[G, M]]`.

**Corollary.** `BS(1,m)` for `m >= 2`, and `L wr Z` for a finite abelian group `L != 1`, have two free minimal actions on the Cantor set, both
with an invariant probability measure of full support, one with a hotel in the topological full group and one without.

So whether there is a hotel depends on the action and not only on the group, even among free minimal actions of one amenable group.
What remains is a question about the group: does it have *some* minimal action with a hotel?

**A concrete case.** `BS(1,m)` acts on the two-sided sequences of digits `0, ..., m-1`. The generator `a` adds 1 at place 0, with
carry to the right, and `s` shifts all digits by one place. The permutations of the block of digits at the places `0, ..., B-1` are
in the topological full group, and `s^B` moves this block to the next one.

**What was known.** For free minimal equicontinuous actions, Cortez and Medynets (arXiv:1508.01766, Proposition 4.6 and the proof of Corollary 4.9) embed
the topological full group in an increasing union of groups `G_n wr Sym(G/G_n)`, from which part 1 follows for them. Their Lemma 4.8, which
they call folklore, is the lifting step in part 3; it is stated there without a condition on the action, and we use it only for topologically free ones. For minimal actions of `Z` on the Cantor set, Matui (arXiv:1111.3134, Theorem 2.4) proved that the topological
full group contains `Z/2 wr Z` if and only if the action is not an odometer; a hotel never occurs there, by
`a-hotel-with-an-invariant-measure-needs-fast-orbits`. Szőke (arXiv:1808.09882) constructs, for every finitely generated group that is
not virtually cyclic, a free minimal action on a Cantor set whose topological full group contains a non-abelian free group. We found no source for parts 2 and 3
in a short search.

Proof in `digits-make-hotels-and-bigger-groups-keep-them`.
