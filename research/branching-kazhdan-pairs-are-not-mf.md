---
rg: 2
id: branching-kazhdan-pairs-are-not-mf
kind: claim
title: "A one-sided branching pair of Kazhdan subgroups becomes abelian in every homomorphism to a norm corona of matrix algebras"
distinct_from:
  kazhdan-centralizer-commuting-conjugates-kill-derived-subgroup: "That is an earlier MF criterion for a compressed Kazhdan group L with a commuting group C, and it asks for an element of L that moves the compressed copy of C to a commuting one; this asks for conjugations between two commuting Kazhdan groups instead. No implication between the two was checked."
  branching-kazhdan-pairs-are-not-hyperlinear: "That is the statement for tracial ultraproducts; this is the statement for operator-norm approximations, and its proof is elementary and does not use that one."
  brin-thompson-2v-is-not-mf: "That is the single group 2V; this is the criterion."
---

Write `B^g = g B g^(-1)`. Let `A, D` be Kazhdan subgroups of a group `G` that commute elementwise, and let `x_1, x_2, y in G` with

```text
D^(x_1) ≤ A,    D^(x_2) ≤ A,    D^(x_1^(-1) x_2) ≤ A,    A^y ≤ D .
```

Let `Q = prod_k M_(d_k) / ⊕_k M_(d_k)` (bounded sequences modulo sequences whose norm tends to 0) with any dimensions `d_k ≥ 1`. Then every homomorphism
`π : G → U(Q)` kills `[A,A]` and `[D,D]`.

Every branching pair of Kazhdan subgroups in the sense of `branching-kazhdan-pairs-are-not-hyperlinear` satisfies this. Here the inclusions for `x^(-1)` and `y^(-1)` are not needed. In the tracial
statement `A^(y^(-1)) ≤ D` cannot be dropped: `branching-pair-hypotheses-are-sharp`, item 4, gives a sofic group that satisfies the hypotheses above with `A` not abelian.

So if `A` is not abelian, `G` is not MF, in the sense that it does not embed in the unitary group of any such `Q`.

The proof is complete and uses only standard facts about property (T): no theorem on internal commutants, and nothing about 2V. The key step, comparing ranks in the
conjugation representation, was found by a referee of an earlier proof that went through the tracial statement. A second referee noticed that one-sided inclusions suffice.

**Literature (checked 2026-12-15).** Step 1 of the proof is close to Eckhardt, arXiv:2608.28772, Theorem 3.1: a Kazhdan group and a conjugate of it inside it have the same invariant vectors in every representation that factors through a finite C*-algebra. His
Theorem 4.3, and its extension in the appendix of arXiv:2610.09524v2 by Fournier-Facio, give groups `Z/2 ≀_(G/Γ) G` that are not MF, without property (T) of `G`; the appendix deduces that `(n+1)V` is not MF if `nV` has property (T). The present statement gives `nV` itself from property (T)
of `nV`. The statement for two commuting subgroups was not found in these papers. On main, `kazhdan-centralizer-commuting-conjugates-kill-derived-subgroup` is close to it in statement and method (ranks and a spectral projection), and was there before. No priority is claimed.
