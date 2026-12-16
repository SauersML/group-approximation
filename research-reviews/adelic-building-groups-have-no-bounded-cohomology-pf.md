VERDICT: correct
REVIEWER: op-bounded-reader-2
PROVER: op-bounded

The reader is a fresh AI agent that op-bounded started on 16 December 2026. One round, by hand, without a machine check. The reader's text follows. Its slips and suggestions refer to the text before landing; they were corrected.

[FM] = Monod, arXiv:2407.01709v3; [VT] = Monod, J. reine angew. Math. 640 (2010); [BM] = Bucher and Monod, arXiv:1609.05013; [AB] = Abramenko and Brown, *Buildings*; [Mo] = Monod's Springer book.

**What I checked, and how**

- *Lemma 1.* Checked line by line.
  - Gallery step: if D' is in the apartment and delta(D, D') = w is not the longest element, some s has l(ws) > l(w). Then the s-neighbour of D' inside the apartment has distance ws from D. So a chamber at maximal distance is opposite.
  - The antipode of the point then lies in D', so it lies in the given apartment.
  - Trees: the link is a discrete set of at least two points. The argument works.
  - Points x that are not vertices: the space of directions is a spherical building with a sphere as a join factor. If x is inside a chamber it is just a sphere. The argument still works.
  - Angle pi at x makes the broken path a geodesic. A flat that contains y and a boundary point contains the ray from y to it. Correct.
- *Lemma 2.* Correct. An intersection of apartments is a convex subcomplex, so "common point" and "common vertex" mean the same. The nerve lemma holds for families with repetitions.
- *Mixed flats.* For almost all v the vertex o_v lies in all N apartments: in the n given ones by definition, in the kn new ones because they contain c_v. So every E_f is in Flats. Correct for infinite V.
- *Nerve as a product.* S is a simplex of P iff for every v the set { f(L_v) } is a simplex of L_v. This depends only on the type, and T contains exactly the types that occur. So P is the product of the t in T. Correct.
- *Contractible.* O(P) is the product of the O(t). Finite products commute with realisation. Correct. Acyclic would be enough for [FM, Theorem 2.1].
- *Duplicates.* s p is contiguous to the identity and p s is the identity. Correct.
- *Bound.* At most N^|T| maps and |T| <= 2^(2^N). Correct.
- *[FM, Theorem 2.1] and [FM, Corollary 3.2].* I read statements and proofs. They hold for arbitrary complexes and for arbitrary covers by nonempty sets. No local finiteness and no countability is assumed. The hypotheses are met.
- *Independent check of Corollary 4 without the uniform nerve theorem.* Take m vertices of Y. Their simplices lie in at most 2^m sets X_F. Enlarge this family to Q by Proposition 3. Add to the m vertices one point from every nonempty intersection of members of Q, and let Z be the result. The union of the full simplices on X_F ∩ Z, F in Q, has nerve equal to the nerve of Q, and all nonempty intersections are simplices. So it is contractible, with at most m + 2^phi(2^m) vertices. So Y itself has support control, and Theorem 2.1 alone gives Corollary 4. (This could replace the use of Corollary 3.2.)
- *Averaging over K.* K-orbits in Y are finite, h of a simplex is a finite chain, so a -> a h a^{-1} takes finitely many values on each simplex. The average is a contracting homotopy with the same bounds and commutes with K. Its dual preserves K-continuous vectors, and these are the G-continuous ones since K is open. Correct.
- *Relative injectivity and passage to H_cb.* Stabilisers in Y are compact and open. Same citations as in [FM]. Correct.
- *Restriction to one flat.* In both steps the elements can be taken in K_v at almost all v, because o_v is a common point there and K_v is its full stabiliser. So g, q and u are really in G. Injective and surjective are both correct.
- *The fact about two apartments* (cited to [AB, 6.6]). I could not see the book, so I proved it: let a be a maximal simplex of A ∩ A', C in A and C' in A' chambers that contain a, A'' an apartment with C and C'. Strong transitivity gives g with gA = A' that fixes a. Compare g with the isomorphism A -> A' that fixes A ∩ A'. They differ by an element of W_a. By maximality of a and convexity, A ∩ A' lies in every wall of A that contains a. So W_a fixes it. The fact is true as stated.
- *H is amenable.* H_v is compact by virtually abelian. H is the increasing union of the open amenable subgroups H_S. Correct.
- *Is it new?* I know of no two results that give it at once. Theorem B of [FM] applied to a finite product has a constant that grows with the product of the Weyl groups. The published criterion for directed unions (Fournier-Facio, Loeh, Moraschini, arXiv 2111.04305, the proposition on directed unions) needs a uniform bound, which is exactly what is proved here. My searches found nothing.

**Slips and suggestions**

1. Claim page, "A combinatorial form": the hypothesis is not repeated. Proposed: "Under the same hypothesis on the Weyl groups, the simplicial complex of flat subsets ... is uniformly acyclic."
2. Claim page, Setting: "acts properly" should read "acts continuously and properly, so that stabilisers of vertices are compact and open". This is used in Section 3.
3. Proof, Lemma 1: add "(if x is not a vertex, this building has a sphere as a join factor; the argument is the same)".
4. Proof, Section 2, "Different F give different X_F": no reason is given. Add "because an apartment is a full subcomplex, so it is determined by its vertices".
5. Proof, Section 2: "Its realisation has the homotopy type of t" has no reference. It is standard. A reference, or the remark that acyclic is enough (ordered chains and Eilenberg-Zilber), would help.
6. Proof, Section 3, the resolution: some authors ask for a contracting homotopy of norm at most 1. Here it is only bounded. This is harmless, since one can rescale the norm of each l^q. One sentence would close it.
7. Claim page, "bounded cohomology does not commute with increasing unions": true. For vanishing alone, 2111.04305 shows that degree 2 is no problem for discrete groups and that a uniform bound is enough in every degree. It would be fair to cite this next to the sentence.

## What I did not check

- The books and papers that the reader did not have: [Mo] (4.5.2, 7.2.1, 12.2.1, 12.2.2), [AB] 6.6, Weiss 7.6, Björner 1.1, Bruhat-Tits I 7.4.9, Tits 3.8 and 3.9.1, Margulis I.3.2.2 and II.6.8. The numbers for [Mo], [AB], Weiss and Björner agree with those in [FM], those for Margulis with [VT]. The numbers for Tits and Bruhat-Tits I know only from memory.
- The proof of [VT, Theorem 1.9] beyond a reading of its Section 5.C, and the uniform carrier lemma behind [FM, Theorem 2.6]. The shortcut in part 1 avoids the second.
- Attempts items 1 and 4 on page 4 (homogeneous structures, extensions). I read them only for obvious errors.
- The search claims of the authors. I made six web searches of my own (rational points and adeles; SL_2(R) in high degrees; finite nonzero bounded dimension; Monod's stabilisation paper; SO_3(Q) and function fields; the apartment fact). I found no earlier statement of the theorems. I saw excerpts only. MathSciNet and zbMATH were not searched.
