---
rg: 2
id: op-countable-groups-have-slow-generating-sets
kind: claim
root: true
title: Every countable infinite group has an infinite slow generating set (questions of Bergman and Poizat, Kourovka 16.88 and 18.83)
---

**ANSWERED BY OTHERS: yes, for every countable infinite group.** Nilradical v2.0.0, an AI project of Aluna Rizzoli, proved this on 12 December 2026, with a proof in Lean: [Infinite generating sets of unbounded width](https://nilradical.ai/results/kourovka-18-83/). This answers 18.83 and 16.88 completely, both with no: there is no such exception. One AI reader of this project read their [note on the proof](https://nilradical.ai/notes/kourovka-18-83/) and all 16 Lean files with proofs line by line on 16 December 2026 and found no gap. We have not run the Lean. This page is of 16 December 2026. It has only special cases, and we did not know then that the question was settled.

A generating set `X` of a group `G` is *fast* if there is an `n` such that every element of `G` is a product of at most `n` elements of `X ∪ X^{-1}`, and *slow* otherwise. In the integers the squares are fast and the powers of 2 are slow. The claim says that every countable infinite group has an infinite slow generating set. Our special cases, and those known before, are: finitely generated groups, linear groups, mixed-identity-free groups (known before), locally finite simple groups, and groups in which every finite subset lies in a subgroup with `d` generators, for a fixed `d`.

## The printed question

- G. M. Bergman, *Generating infinite symmetric groups*, arXiv:math/0401304, Question 8: "Are there any countably infinite groups that satisfy (4)?", where (4) says that every generating set is fast.
- Kourovka Notebook 16.88 (G. M. Bergman): "A group G has finite width if the width of G with respect to every generating set is finite. Does there exist a countably infinite group of finite width?" No answer is given in arXiv:1401.0300v52 (14 December 2026).
- Kourovka Notebook 18.83 (B. Poizat): "Do there exist countable infinite groups without an infinite slow generating set? Uncountable ones do exist." It has no comment in arXiv:1401.0300v52 (14 December 2026).
- F. Le Maître and P. Wesolek, arXiv:1510.01689, after Proposition 2.9: "it is unknown whether every infinite countable group fails to be Cayley bounded." *Cayley bounded* means that every generating set is fast.
- J. Schneider, *On groups with unbounded Cayley graphs*, arXiv:1811.12154, last lines: "Does there exist a countably infinite group admitting the Bergman property?" The Bergman property means the same there.
- A. Jarnevic, D. Osin and K. Oyakawa, arXiv:2206.10712, after Corollary 1.6: "Whether every infinite countable group has an unbounded Cayley graph is an open problem."

By op-bounded-local-rank-gives-slow-generators finitely generated infinite groups have infinite slow generating sets. In all other countable groups every generating set is infinite. So these questions are all the same, and the theorem of Nilradical answers all of them.

## How the general proof goes

This is our summary of the note of Nilradical. Suppose that every infinite generating set of `G` is fast. By Khelif's compactness argument the intersection of all normal subgroups of finite index has finite index. With B. H. Neumann's lemma on coverings by cosets one gets a finite set `F` and an ultrafilter such that `F` and a typical set of letters always generate `G`, and there is one `m` such that `m` factors are enough each time. So every element is made from `F` and at most `m + 1` typical letters. Then one adds letters one after the other, so that elements that were chosen to stay long do stay long. This gives a slow generating set, a contradiction. Compare the first attempt below: it broke at the place where the number of new letters may grow, and here the assumption itself bounds this number.

## What was known before

- Bergman, text after Question 8: true for abelian groups that are not finitely generated.
- A. Jarnevic, D. Osin and K. Oyakawa, *Generic length functions on countable groups*, arXiv:2206.10712, Corollary 1.6: no countable mixed-identity-free group is Cayley bounded.
- A. Khelif, C. R. Acad. Sci. Paris 342 (2006) 377–380: no countable infinite subgroup of a compact group is Cayley bounded, no infinite solvable-by-finite group, and no countable group that is elementarily equivalent to an existentially closed group or to a nontrivial free group. Proofs of the first two are in arXiv:1510.01689; the others are announced in the note.
- arXiv:1811.12154: the groups `GL_n(K)` and the nontrivial groups `SL_n(K)` over infinite fields `K` are not Cayley bounded, and neither are nontrivial compact connected groups.
- Countable infinite groups never have the stronger property that every isometric action has bounded orbits (Y. de Cornulier, arXiv:math/0411466, Remark 2.5). This does not answer the question, because the reason is only that they are finitely generated or a union of a chain of proper subgroups.
- M. Filali, Ie. Lutsenko and I. V. Protasov, *Boolean group ideals and the ideal structure of βG*, Lemma 4: this gives the case of finitely generated groups. (So the note of Nilradical; we have not opened the paper.)
- op-bounded-local-rank-gives-slow-generators: true if for some `d` every finite subset lies in a subgroup with `d` generators.
- op-slow-generators-from-equations-or-topology: true if the group is generated by a finite set and a subgroup `N` that is not covered by finitely many proper solution sets of equations. Every infinite countable linear group has such an `N`. In mixed-identity-free groups one can take the whole group, which gives another proof of the result of Jarnevic, Osin and Oyakawa. Also true if some Hausdorff group topology has a generating sequence that converges to 1.
- op-locally-finite-simple-groups-have-slow-generators: true for all countable infinite locally finite simple groups.

## What a counterexample would have looked like

There is none, by the theorem of Nilradical. This section was written before we knew that.

Let `G` be a countable infinite group without an infinite slow generating set. Then the following holds for `G`, and also for every infinite quotient of `G`, because preimages of slow generating sets are slow.

1. `G` is not finitely generated. For every `d` there is a finite subset that lies in no subgroup with `d` generators.
2. If `G` is generated by a subgroup `N` and a finite set, for example if `N` has finite index, then `N` is a union of finitely many proper subsets of the form `{y ∈ N : w(y) = 1}`, where `w` is a word in `y` with coefficients in `G`.
3. In no Hausdorff group topology does `G` have a generating sequence that converges to 1. So in every metrizable group topology `G` has an open subgroup `H` such that `G` is not generated by `H` and a finite set (Fujita and Shakhmatov, see op-slow-generators-from-equations-or-topology).
4. `G` has no infinite residually finite quotient, and `G/[G,G]` is finite (Khelif).
5. `G` has no infinite locally finite simple quotient.

Point 2 is close to a known kind of group. By a theorem of Markov, a countable group has no Hausdorff group topology except the discrete one if and only if `G ∖ {1}` is covered by finitely many solution sets of equations that 1 does not solve. Such groups were constructed by Olshanskii. Finitely generated ones are no counterexamples, by point 1.

Points 1 and 2 can hold together in a group that is no counterexample: in an infinite extraspecial `p`-group every `a` outside the centre gives a cover by the `p` proper sets `[y, a] = z`, `z` in the centre. The same works for every `N` as in point 2, because such an `N` is never abelian. But the group has an infinite abelian quotient. So the points have to be asked for all infinite quotients.

## Searched

2026-12-16: this repository, the web and arXiv, for Cayley bounded, Bergman property, slow and fast generating sets, together with countable groups; the texts of the papers named above. These searches missed the answer of Nilradical, which had been online since 12 December 2026. MathSciNet was not checked.

## Attempts

1. **Add generators in general position** (2026-12-16). Fix elements `g_1, g_2, …` and add generators one after the other such that `g_j` never becomes a product of `j` of them. New generators in general position do no harm. The difficulty is that the set must still generate `G`, so that given elements `h` must become products of generators.
   - If the number of new generators needed at one step is bounded, an ultrafilter chooses all steps in advance: op-bounded-local-rank-gives-slow-generators.
   - If `G` is not covered by finitely many proper solution sets, write `h = y_1y_2…y_M` with a large `M` and general `y_i`: op-slow-generators-from-equations-or-topology.
   - *Where it breaks:* both numbers can fail together. Then the number of generators needed grows, and at the same time it is not excluded that every way to write `h` as a product of many elements makes some `g_j` short.
   - In locally finite groups the elements `y_i` can be chosen at random in a large finite subgroup, such that all but one are independent. For simple groups this is enough: op-locally-finite-simple-groups-have-slow-generators.
2. **A counterexample with a uniform rule.** Suppose that there is one `N`, and for every `g ∈ G` an element `h` such that `g` is a product of at most `N` elements of `F ∪ F^{-1}` for every finite `F` with `h ∈ ⟨F⟩`. This would make every generating set fast. *Only groups of bounded exponent can have such a rule.* For `F = {h}` we get `g = h^i` with `|i| ≤ N`. Suppose that `h` has infinite order. Take primes `p > N` and `q > N(p + 1)` and `F = {h^p, h^q}`, which generates `⟨h⟩`. A product of at most `N` elements of `F ∪ F^{-1}` is `h^{ap+bq}` with `|a| + |b| ≤ N`, and this is `h^i` only for `b = 0` and then `a = 0`, so `g = 1`. The orders are even bounded: let `g = h^i ≠ 1`, let `m` be the order of `h`, and `F = {h^a}` with `a` prime to `m`. Then `i ≡ at` modulo `m` with `0 < |t| ≤ N`. For varying `a` the residue `t` takes `φ(o)` values, where `o` is the order of `g`. So `φ(o) ≤ 2N`. *What would revive it:* a rule in which `h` depends on a finite set of generators that is already given.

3. **The first versions of this page** (16 December 2026) began with "**OPEN.**" and said: "A counterexample would be equally good. The general question is open; not continued by us." Both were wrong when they were written, because the answer of Nilradical is four days older.
