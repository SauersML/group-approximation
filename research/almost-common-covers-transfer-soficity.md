---
rg: 2
id: almost-common-covers-transfer-soficity
kind: claim
title: "If two finite complexes have common finite covers up to an arbitrarily small share of mistakes, then one fundamental group is sofic if and only if the other is; so Leighton's theorem fails in general even with a few mistakes"
distinct_from:
  paunescu-class-is-measure-equivalence-invariant: that is about groups all of whose actions are sofic; this needs one approximation between two given complexes and moves soficity of the group itself.
  soficity-not-visible-in-unlabelled-cayley-graphs: that gives a sofic and a nonsofic group with the same Cayley graph; this turns them into two finite complexes with the same universal cover and no almost common finite covers.
---

**Definition.** Let `X` and `Y` be finite connected 2-dimensional complexes whose 2-cells are polygons glued along closed edge paths. Maps send cells onto cells of the same shape. A map `f : Z -> X` is *right* at a vertex `z` if it is an isomorphism from the link of `z` to the link of `f(z)`. It is *nowhere folded*
if it is injective on every link. So a nowhere folded map that is right everywhere is a covering.

`X` and `Y` have **almost common finite covers**, written `X ~ Y`, if for every `eps > 0` there is a finite nonempty complex `Z` with nowhere folded maps `Z -> X` and `Z -> Y` such that both are right at all vertices of `Z` except a share `eps`.

**Statement.**

1. `~` is an equivalence relation.
2. If `X ~ Y`, then `pi_1(X)` is sofic if and only if `pi_1(Y)` is sofic.
3. Leighton's theorem (1982): two finite connected graphs with the same universal cover have a common finite cover. For 2-dimensional complexes this fails even with a few mistakes: there are two finite complexes `X`, `Y` with the same universal cover and without `X ~ Y`. Item 3 rests on a theorem of Thom,
   https://arxiv.org/abs/2612.24298, through `soficity-not-visible-in-unlabelled-cayley-graphs`.

**What is left open.** Square complexes whose universal cover is a product of two trees lie between graphs and the general case: see `leighton-with-few-mistakes-for-square-complexes`.

**How to use item 2.** To prove that the group of `X` is sofic, find almost common finite covers with one complex whose group is known to be sofic, for example a product of two graphs.

- All shares `eps > 0` are needed. One `Z` with 1 percent of mistakes proves nothing about soficity.
- The converse is not claimed: we do not know that two sofic groups with the same universal cover give `X ~ Y`.
- Without the condition "nowhere folded" one vertex with mistakes could touch a large part of `Z`, and the share would mean little.

**Sources.** Leighton, *Finite common coverings of graphs*, J. Combin. Theory Ser. B 33 (1982). Pairs of 2-dimensional complexes with a common cover and no finite common cover: besides Wise and Burger and Mozes, Dergacheva and Klyachko, *Small non-Leighton two-complexes*, https://arxiv.org/abs/2108.01398. Almost covers of one
complex, and when they can be repaired, are studied by Dinur and Meshulam, *Near coverings and cosystolic expansion*, https://arxiv.org/abs/1909.08507, and by Chapman and Lubotzky, https://arxiv.org/abs/2310.17474 and https://arxiv.org/abs/2311.06706. Here there are two complexes at once, and nothing is repaired. That measure equivalences can be built from maps between sofic approximations is in Delabie, Koivisto and Tessera, https://arxiv.org/abs/2506.21750. Searches on 2026-12-16 (this graph; six web searches and three searches on Zenodo with the words
Leighton, common finite cover, almost, square complexes, products of trees, sofic, measure equivalence; only excerpts were read) found no version of Leighton's theorem with mistakes. No claim of priority.
