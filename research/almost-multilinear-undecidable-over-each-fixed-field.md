---
rg: 2
id: almost-multilinear-undecidable-over-each-fixed-field
kind: claim
title: Over every fixed field, no algorithm recognizes the almost multilinear matroids, and none separates those good over all fields from those good over no field
distinct_from:
  linear-sofic-infinite-order-separation-in-char-p: that is about all linear sofic groups in positive characteristic and needs tensor powers; this uses only permutation matrices of sofic groups, over every field at once.
---

**Definition.** Let `K` be a field and `M = (E, r)` a finite matroid. `M` is **almost multilinear over K** if for every `eps > 0` there are an integer `c >= 1`, a finite-dimensional vector space over `K` and subspaces `W_e`, `e` in `E`, with
`| r(S) - dim(sum_(e in S) W_e) / c | < eps` for all subsets `S` of `E`.

**Claim.**

1. Let `G` be a sofic group, `F` a finite subset and `eps > 0`. There are `n >= 1` and a map `sigma : G -> Sym(n)` such that for **every** field `K` the permutation matrices `P(g)` of `sigma(g)` over `K` satisfy `rank(P(g) P(h) - P(gh)) <= eps n` for `g, h` in `F`, and
   `rank(P(g) - 1) >= (1 - eps) n` for every `g` in `F` of infinite order.
2. There are a finitely presented group `G` with undecidable word problem and an algorithm that turns each word `w` in its generators into a finite list `L(w)` of matroids of rank 3 such that
   - if `w != 1` in `G`, then some `M` in `L(w)` is almost multilinear over every field;
   - if `w = 1` in `G`, then no `M` in `L(w)` is almost multilinear over any field.
3. So for every fixed field `K` the set of matroids that are almost multilinear over `K` is undecidable. It is not even recursively enumerable: no proof system with checkable proofs certifies exactly these matroids. Moreover, no algorithm that always halts answers "yes" on all matroids that are almost multilinear over every field and
   "no" on all matroids that are almost multilinear over no field.

In the first two statements of part 3 only the characteristic of `K` matters, by the argument of Proposition 3.11 of arXiv:1912.06123, and for characteristic zero they are not new.

**Credit.** The method and almost all of the proof are due to Kühne and Yashfe, *On entropic and almost multilinear representability of matroids*, Duke Math. J. 175 (2026), no. 8, arXiv:2206.03465. In their Problem 1.3 and Theorem 1.4 the field is part of the input, but their proof gives undecidability over every fixed field of
characteristic zero. It stops there because their Lemma 2.13 quotes a theorem on linear sofic groups that is proved there only in characteristic zero. What is added is positive characteristic, and it follows quickly from known results:

- Part 1 is elementary. For amenable groups whose group algebra over `K` has no zero divisors, in particular for torsion-free solvable groups by Kropholler, Linnell and Moody, it is contained in Bachner, *Linear sofic representations of amenable algebras*, arXiv:2602.05039, Proposition 3.5 and Remark 3.6.
  A similar rank bound, for compressed multiplication operators, is in the proof of Proposition 11.16 of Arzhantseva and Paunescu, *Linear sofic groups and algebras*, arXiv:1212.6780. The rank formula for permutation matrices is in the proofs of their Proposition 4.5 and of Lemma 3.7 of arXiv:1912.06123.
- With the torsion-free solvable group of Theorem 2.11 of Kühne and Yashfe, those statements and their Theorems 9.11 and 9.12 already give parts 2 and 3. We did not find this consequence written down.
- The group used below, which makes the proof independent of the torsion-freeness of the known solvable examples, was proposed by the referee of this page.

For exact multilinear representations the fixed field case is Theorem 1.3 of Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*, Israel J. Math. 252 (2022), arXiv:1912.06123.

We found no earlier statement for a fixed field of positive characteristic in the almost multilinear setting (searches of 2026-12-16: web, our own graph, papers citing arXiv:2112.10111, and the later papers arXiv:2509.06302, arXiv:2607.14907, arXiv:2612.07556).
