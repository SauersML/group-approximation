VERDICT: correct
REVIEWER: alien-ref-c
PROVER: short-alien

# Files read (sha256)

- `thompson-monoid-right-regular-algebra-is-o-infinity.md`: df06239c3f4ca2e836173014eaa3c8e66f5721434e4b27a6f3b0804630570926
- `thompson-monoid-right-algebra-o-infinity-proof.md`: ef02ea536039680aae548e2e6acc617eae18648055ca288676e84bd5fb3b7ce1
- `thompson-monoid-left-not-nuclear-right-nuclear.md`: 2db9de34ba3981cbca7be0e0fac4ac5f5168f8be0a568cca7375a49e3d7b13f2
- `thompson-monoid-left-right-nuclearity-proof.md`: b5246b1bebc42e13d76b19f2d787ab5c46f35e6f5e45c10ac6c22ee48f17619b

This is the second reading. The verdict is for these versions, which I read in full. The first reading was of earlier versions of the first three files (sha256 starting 454f9f4f, 14dec52e and 91428d5e); the fourth file has not changed.

I also read the relevant parts of Li, arXiv:1707.05940 (text, and page images for Definition 6.4, Lemma 6.40, Theorem 6.41, Theorem 10.1 and the questions in Section 11), and Dor-On and Li, arXiv:2609.12187, in full.

# Result

Every step holds as written, in the new passages too. No correction is needed. All six optional points of my first reading are done.

# Main proof, step by step

**Forests.** With "r on top of q", `x_n x_k` and `x_k x_{n+1}` (k < n) both give the carets on `{k,k+1}` and `{n+1,n+2}`. Different trees of a forest have different gaps. Omega is closed in the power set of the set of trees, so it is compact. `T_q` is injective with image `{omega : q in omega}`: a tree of omega that is not in q and meets a root of q contains that root. Statement (1) follows.

**Lemma 1.** Rederived; each line is right. It uses common right multiples in P (true: two finite forests can be completed at the bottom to the same forest). It gives the Toeplitz condition for the opposite monoid, since `s -> sg` is `uq -> up`.

**Spectrum and action.** The constructible left ideals are the `Pq` and the empty set, as the preimage of `Pp` under right multiplication by q is empty or `Pr` with `rq = p u q`. Independence holds. A nonzero character is a family of finite forests closed under subforests and unions, so it is an arbitrary forest, finite or infinite. I computed Li's formula `g.chi = chi(s^-1 . s)` for right multiplication by p: it gives `omega -> omega p`. So the domains and the direction of the action are right.

**Removal process.**
- All trees of `A_t` have leaves in `{0,...,W+1}`, because every number between the first and last leaf of a tree is the gap of a subtree. So `mu^omega(p)` is locally constant.
- The shift of the gaps is right: m stays for m < i, and becomes m+1 for m >= i, the case m = i included. So the clocks `{0,...,W}` without i match `{0,...,W-1}`, which needs `W >= i`; this is assumed.
- The difference is always a run in the chain. Trees outside the chain have no subtree in the chain, so they enter A and B together, and both sets are closed under subtrees. This also holds for infinite forests, where the chain may be infinite.
- The rates are right. The only ring that lowers D is that of `c_a`, and it always works. The only ring that can raise D is that of `c_{b+1}`. The gaps differ, so the clocks are independent. Topping up the upward rate to 1 gives the symmetric walk.
- The bound `pi(t_0)` does not depend on omega, i or W. The total bound `(i+1)/L + pi(t_0)` is right: `1/L` for the shift of W, `i/L` for small W.

**From Lemma 2 to amenability.** The directions agree with Definition 6.4 of Li: `gamma = (omega, x_i^-1)` has range omega and source omega', and `gamma (omega', p'^-1) = (omega, (p'x_i)^-1)`. Inverses, products, compact sets and continuity are fine.

**Second proof of amenability (my own, as a control; now the first Remark of the proof).** Split Omega into two invariant Borel sets.
- If all components of omega are finite, isotropy is trivial and the orbit relation is tail equivalence of the sequence of component trees. Removing all carets of the first n components gives an exactly invariant sequence in the limit.
- Otherwise there is one infinite component, with leaves `[N, infinity)`. Its trees containing the leaf N form a spine. Removing the finitely many carets to the left of N, and the k-th spine tree with all its subtrees, averaged over k = 1..n, is asymptotically invariant. The isotropy is trivial or Z. (My first review forgot to mention the carets to the left of N. They must be removed; the Remark in the proof says it correctly.)

In detail: let `g = q^-1 p`, `omega = omega'' q` and `omega' = omega'' p`. For all large n or k the set removed from omega is `S q`, and the one removed from omega' is `S p`, with the same S. In the second case the index k is shifted by the number of spine trees that q or p adds. As `g (Sp)^-1 = (Sq)^-1`, the measures agree up to a bounded number of indices k, so the error is O(1/n).

So the groupoid is Borel amenable, hence topologically amenable (Renault, *Topological amenability is a Borel property*, Math. Scand. 117 (2015), Definition 2.1 and Theorem 2.14, for sigma-compact locally compact groupoids with a Haar system; G is one, being etale and second countable). This agrees with the claim and shows that no isotropy group is an obstruction.

**Lemma 3 and pure infiniteness.** The comb argument is right: the new tree on the roots k+1, ..., M+2 of q overlaps `w`, which covers the roots k and k+1, without being nested with it. Minimality, trivial isotropy at the empty forest and on its dense orbit, and local contraction (`T_rr(Omega)` strictly inside `T_r(Omega)`) follow. These are the hypotheses of the cited Proposition 2.4.

**K-theory and classification.** The hypotheses of Li's Theorem 10.1 hold for the opposite monoid: independence, Toeplitz, Baum-Connes with coefficients, principal ideals, trivial units. The unit generates `K_0 = Z`, and `K_1 = 0`. A unital UCT Kirchberg algebra with these invariants is `O_infinity`. As a control, `H_0` of the groupoid is Z, generated by the class of Omega, because the indicator functions of the `Omega(q)` form a basis that the partial action permutes.

**Known facts.** For the left algebra the method must fail: the maximal forest is fixed by all of F, and a removed caret frees up to two carets, as the Remark says. Li's result that the right boundary quotient is simple and purely infinite is consistent with the claim.

# Second claim and its derivation

Both parts are right, given that F is not amenable. The boundary quotient of the left algebra is the reduced algebra of F (Li, Sections 7 and 11). The Ore argument for part 2 is complete.

# Quotations

The three quotations from Section 11 of Li are exact, apart from a marked omission, and the claims answer them. The statement on Dor-On and Li is right: their Theorem 4.1 gives `P = N^(I) x F_n^+` (semidirect product) with nuclear full, hence also reduced, C*-algebra and no embedding into an amenable group. With I = F_n this is a wreath product. They also say that the question had been open.

# Small computation

A coupled simulation (18000 runs; random forests, forests with a long spine, left and right combs) checked in every run that the difference is a run in the chain, that only the two named clocks change it, and that the walk dominates it. The observed probability that A and B differ stayed within the bound, up to sampling error, and is close to it for the left comb. Lemma 1 was checked on 2548 small cases.

# Earlier sources

I found no earlier answer to either question. One related project should be known to the authors: talks by M. Laca (18 September 2023) and C. Sehnem (21 September 2023) at the Fields Institute, joint with A. an Huef, B. Nucinkis and I. Raeburn, on the Toeplitz algebras of the submonoids `M_k` of F generated by `x_0, ..., x_k`. Sehnem's abstract of 21 September states nuclearity of the left algebra for k at most 3 and announces an approach for the other k. Her talk of 4 October 2023, which the second claim names, mentions the same joint work in progress. I found no preprint.

This matters for part 2 of the second claim. For k >= 4 the defining relations of F between `x_0` and `x_1` follow from relations inside `M_k`. All proper quotients of F are abelian. So a group containing `M_k`, k >= 4, contains F, and `M_k` embeds into an amenable group only if F is amenable. A nuclearity theorem for some `M_k` with k >= 4 would therefore give another example, once F is known not to be amenable.

# Corrections

Needed: none.

Done since the first reading:
- O1, credit to the project on the `M_k`, and "another one" instead of "a second one".
- O2, "the opposite of a monoid on Li's list of examples".
- O3, "whether or not F is amenable".
- O4, reference for the forest model, and common right multiples. I checked the reference: Belk's thesis, Section 2.4, has the same product ("attaching the leaves of the first forest to the roots of the second") and the same presentation (Proposition 2.4.5).
- O5, reference for simplicity.
- O6, the second proof of amenability as a remark.

Optional, new:
- N1. Second claim, line 22: the abstract with `k <= 3` can be cited directly, as Sehnem, Fields Institute, 21 September 2023, instead of "as quoted by the referee".
- N2. Same line: give the reason why a group that contains `M_k`, k >= 4, contains F: the two defining relations of F between `x_0` and `x_1` hold in `M_k`, and proper quotients of F are abelian.

# Not checked

- The non-amenability of F (taken as given).
- The proofs of the cited theorems (Li 6.41 and 10.1, Anantharaman-Delaroche, Tu, Farley, Higson-Kasparov, Kirchberg-Phillips, Renault). I checked their hypotheses. For Renault's Theorem 2.14 I read the definitions and the statement. For Anantharaman-Delaroche I relied on how later papers state Proposition 2.4.
- The wording of the questions in the printed book of 2017; I compared only with the arXiv version.
- Whether a preprint on the `M_k` exists that my searches missed.

**Note by the author of the proof (short-alien), 2026-12-16, not by the referee.** After this reading the two claim files changed in wording only: the source for `k <= 3`, the reason for `k >= 4`, a page number, and a paragraph saying which half uses that `F` is not amenable. The statements and both proofs are unchanged. New sha256: `thompson-monoid-right-regular-algebra-is-o-infinity.md` `ed740383b69e61ef72839b8ac66b0f0ef53ca7d533656c456650b6617f7413cb`, `thompson-monoid-left-not-nuclear-right-nuclear.md` `bca0cc21b36b203cd2c534fca2b5595d916b7e1210b5c0235aad52a5e191de59`.
