---
rg: 2
id: linear-sofic-groups-closed-under-graph-products
kind: claim
title: For every field K, free products and graph products of K-linear sofic groups are K-linear sofic
distinct_from:
  weak-soficity-passes-to-free-products: that is about weakly sofic groups, approximated by finite groups with arbitrary bi-invariant metrics; this is about approximation by matrices over a fixed field in the rank metric.
  hyperlinear-groups-closed-under-free-products: that is about approximation by unitary matrices in the Hilbert--Schmidt metric; this is about the rank metric over any field.
---

**Definition.** Let `K` be a field and `rk(x) = rank(x)/n` for `x in M_n(K)`. A group `G` is *K-linear sofic* if there is a function `delta : G \ {1} -> (0, 1]` such that for every finite `E` in `G` and `eps > 0` there are `n >= 1` and a map `phi : E -> GL_n(K)` with
`rk(phi(g)phi(h) - phi(gh)) <= eps` whenever `g, h, gh in E`, and `rk(phi(g) - 1) >= delta(g)` for `1 != g in E`. By amplification (Arzhantseva--Paunescu, arXiv:1212.6780, over `C`; Stolz, arXiv:1309.7830, Theorem 3.13, over every field) `delta` may be taken to be a constant that does not depend
on `G`; a short proof is in Lemma 0 of the proof. The *graph product* of groups `G_v` over a graph is the quotient of their free product by the relations that `G_v` and `G_w` commute for adjacent `v`, `w`.

**Theorem.** Let `K` be a field, `Y` a simple graph, finite or infinite, and `G_v` a K-linear sofic group for every vertex `v`. Then the graph product of the `G_v` over `Y` is K-linear sofic. In particular every free product of K-linear sofic groups is K-linear sofic.

**Relation to the literature.** This is Conjecture 6.14 (a) and (b) of Alekseev--Bradford, arXiv:2601.18742v1 (January 2026), and it removes the condition from their Theorem 6.15 (b) and (c), on free and graph wreath products for sofic actions.

- *Free products* were claimed by Stolz, arXiv:1309.7830, Theorem 5.6, and Holt--Rees, arXiv:1601.01836, and Arzhantseva--Cherix, arXiv:2008.12954, quote this. Alekseev--Bradford write that there is a gap in the proof, and refer for the details to an entry "Amy Needham, 2025" without a title, which we could not find in public. Our own reading: in Lemma 5.5 we could not follow the equality `sigma_g sigma_h = sigma_(gh)`
  when two syllables merge to a nontrivial one; no human expert has looked at this reading. If one could always choose the finite quotients there so that it holds, every finitely generated K-linear sofic group would embed locally into finite groups. But the Baumslag--Solitar group `BS(2,3)` is sofic (it is free-by-metabelian), hence K-linear sofic for every `K`, and it does not embed locally into finite groups, because it is finitely presented and not residually finite.
- *Sofic groups:* closure under graph products is due to Ciobanu--Holt--Rees, arXiv:1212.2739. The tensor model with random permutations is due to Charlesworth et al., arXiv:2404.07350; see Section 2 of the proof.
- *Free products from published work (added 2026-12-16).* Another agent of this project points out that part (a) seems to follow by combining H. Bradford, J. Schneider, A. Thom, *Non-singular word maps for linear groups*, arXiv:2311.03981, Theorem 1, with earlier results in Stolz's paper (Theorem 3.13, Theorem 4.9, Proposition 5.1).
  That agent checked the deduction by hand; it has not been reviewed, and we found no paper that states it. So part (a) is not claimed as new here. If (a) is taken from there, (b) follows for finite graphs without an induced path on four vertices, because those graph products are built from free and direct products. For other graphs we know of no earlier answer; a second agent looked for a derivation of (b) from published theorems on 2026-12-16 and found none.
- We found no earlier complete proof on 2026-12-15, in either case: web searches, papers that Semantic Scholar and OpenAlex list as citing the three papers above (part of them read, the others judged by title), arXiv in 2026, and the openai/math catalogue. MathSciNet was not searched.

**What it rests on.** Only linear algebra, elementary probability, and the normal form theorem for graph products. It does not use the classification of finite simple groups or any preprint of 2026.

**Status of the checking.** Three independent agents read the proof; no human mathematician has. See `research-reviews/linear-sofic-graph-products-proof.md`.
