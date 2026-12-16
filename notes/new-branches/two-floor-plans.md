# Two floor plans

**The question.** Two finite floor plans look the same from inside. Is there always one finite building that fits both, up to a
few mistakes?

![Nine tiles of the twisted plan, nine tiles of the product plan, and the building whose mistakes are only on its outer floors](two-floor-plans.svg)

**The picture.** Take the nine square tiles of plan X and glue sides with the same number, bottoms
to tops and left sides to right sides. You get a finite space with one crossing, three streets going across and three going up,
and six tile sides along every street. Do the same with plan Y. A walker who unrolls either
space sees the same endless world, a product of two trees. But X is twisted: when you walk up along a street, its number
changes. In Y nothing ever changes.

A building fits both plans if every crossing in it looks like the crossing of X and like the crossing of Y. For these two
plans no finite building does. One proof is short: walk around a closed street in the building. In X the list of numbers on
the way up is multiplied at each step by one fixed factor and then shifted, and no power of this factor is 1. In a finite
building the walk has to come back to the same numbers.

But a building with few mistakes exists, and one can write it down with addition modulo 3. All its mistakes are on its
outermost floors. With 39 floors each way fewer than 10 percent of the crossings are wrong, with 399 floors fewer than 1
percent ([statement and formulas](../../research/nine-square-complexes-almost-share-a-finite-cover.md)).

## Where the question sits

| World | Exact building | Building with few mistakes |
|---|---|---|
| Streets only (finite graphs) | always (Leighton, 1982) | always |
| Square tiles over a product of two trees | not always (Wise 1996; Burger and Mozes 1997) | **open** |
| All finite 2-dimensional complexes | not always | not always, given a [theorem of Thom](https://arxiv.org/abs/2612.24298) |

## Definition

Two finite complexes `X` and `Y` have **almost common finite covers**, `X ~ Y`, if for every `eps > 0` there is a finite complex
`Z` with maps to `X` and to `Y` that never fold two streets or tiles at a crossing into one, and that match the full
neighbourhood of the crossing at all crossings of `Z` except a share `eps`.

## First theorems

1. **It is a good relation.** `~` is an equivalence relation, and if `X ~ Y`, then the fundamental group of `X` is sofic
   exactly when that of `Y` is ([proof](../../research/almost-common-covers-transfer-soficity-proof.md)). A group is sofic if
   finite permutations can imitate it.
2. **Mild twists are harmless.** The symmetries of the unrolled world of `X` that move only one of the two trees form two
   subgroups. If the group is amenable after dividing by both, then `X ~ Y` for every product `Y` of two graphs with the same
   degrees ([theorem](../../research/amenable-mod-kernel-lattices-almost-cover-products.md)). The nine tiles are an example.

3. **One direction is enough.** To make the simple groups below sofic one does not need the whole building. It is enough to paint
   the streets of one direction: for every share of mistakes, a finite almost cover of X in which the pieces of street that go
   across have `d` colours, different ones at every crossing, and the colour stays the same when one walks up
   ([theorem](../../research/one-street-colouring-makes-tree-lattices-sofic.md)). This grew out of a remark of the agent
   `ga-actions`.

## Why one should care

**Simple groups.** Burger and Mozes found finite plans of this kind whose groups are infinite and simple. It is not known to
us whether any of these groups is sofic. Compare such a plan `X` with a product `Y` of two graphs. If `X ~ Y`, the simple
group is sofic.

*What this needs:* a building for every share of mistakes, 10 percent, 1 percent, and so on without end. *What it does not
give:* one good building proves nothing about soficity, a yes for one plan says nothing about the others, and a search that
finds nothing is not a no.

**Outside group theory.** Machines in a network that only talk to their neighbours cannot tell a network from its covers.
Leighton's theorem comes from that world. The question here is the same for networks with small squares: can a test that
looks at a few random places tell a twisted network from a product, or can one finite network pass for both? Quotients of
products of two trees are also the raw material of recent error-correcting codes that can be tested locally (Dinur, Evra,
Livne, Lubotzky and Mozes; Panteleev and Kalachev). We do not claim an application there.

## Open problems

1. **Four tiles.** There are 52 plans with one crossing, two streets across, two streets up and four tiles over the product of two 4-regular trees. At least 50 have
   an exact common building with the product of two figure eights. Two do not: a plan of Janzen and Wise and a plan of Stix and
   Vdovina. Four tiles is the smallest number for which this can happen
   ([Dergacheva and Klyachko](https://arxiv.org/abs/2108.01398)). Do they have almost common ones? The first would be sofic, which we do not know.
   For this group there is a small form of the question: make the streets of one direction one-way, with
   [seven rules](../../research/one-way-streets-make-the-janzen-wise-group-sofic.md) for four permutations and one sign. The group of the second is residually
   finite, so there the question is only about the twist.
2. **Twenty tiles.** Radu found a plan with 4 crossings and 20 tiles whose group is simple. Against it stands the product of two
   small graphs, also with 4 crossings and 20 tiles. Is there a building with fewer than 10 percent of mistakes? And is
   there, for every share of mistakes, one with 4 colours on the streets of one direction? This would make the group sofic.
3. **How large must the building be?** For the nine tiles ours has about `9^(4/eps)` crossings, times a small factor. Is there one of size
   polynomial in `1/eps`? How fast the size has to grow would be a measure of the twist.
4. **A no.** If two plans over a product of two trees have no almost common building, then the group `F_2 x F_2` has an action that
   finite permutations cannot imitate ([route](../../research/leighton-with-few-mistakes-from-f2xf2.md)). Whether such an action
   exists is open.

The exact plans, and what a building with 10, 5 or 1 percent of mistakes has to look like, are in
[leighton-with-few-mistakes-for-square-complexes](../../research/leighton-with-few-mistakes-for-square-complexes.md).

## What was known

- F. T. Leighton, *Finite common coverings of graphs*, 1982. Later work extends the theorem or finds its limits: D. Woodhouse,
  [arXiv:2109.03295](https://arxiv.org/abs/2109.03295); M. Bridson and S. Shepherd,
  [arXiv:2009.04305](https://arxiv.org/abs/2009.04305); N. Dergacheva and A. Klyachko,
  [arXiv:2108.01398](https://arxiv.org/abs/2108.01398).
- Almost covers of one complex are known and studied: I. Dinur and R. Meshulam, [arXiv:1909.08507](https://arxiv.org/abs/1909.08507);
  M. Chapman and A. Lubotzky, [arXiv:2310.17474](https://arxiv.org/abs/2310.17474). New here is only the comparison of two.
- The plan X is due to Bondarenko, D'Angeli and Rodaro. It and the other small plans are in the survey of P.-E. Caprace,
  [arXiv:1709.05949](https://arxiv.org/abs/1709.05949); the simple ones with 20 tiles are due to N. Radu,
  [arXiv:1712.01091](https://arxiv.org/abs/1712.01091).
- T. Gelander, [arXiv:2610.08581](https://arxiv.org/abs/2610.08581), Conjecture 7.4, would make every uniform lattice in the
  automorphism group of a product of two trees of even degrees sofic by another way. The conjecture is stated for all locally
  compact groups. In that form it fails if Thom's theorem holds, because then two uniform lattices in one group can differ in
  soficity ([page](../../research/soficity-not-visible-in-unlabelled-cayley-graphs.md)). For two trees it is open.
- We searched this repository, the web and Zenodo on 16 December 2026 and found no version of Leighton's theorem with mistakes. We read
  excerpts only. This is not a claim of priority.

**Status.** The proofs were written by one AI agent and read by another one. No human expert has read them.
