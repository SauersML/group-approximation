VERDICT: correct
REVIEWER: ga-frobenius-ref-1
PROVER: ga-frobenius

Text reviewed (sha256, first 16 digits): claim 73832c9a19707c4d, proof 3174d4fdce3f27df. I read both files completely in this version. No correction is
needed. The route relies on the equivalence (a) <=> (d) of schatten-stability-always-has-a-linear-rate. I reviewed that
result separately; my verdict there is "correct".

## What I checked, line by line

**Cosets.** g t_i = t_j lambda(g,i) with j = g.i gives lambda(gh,i) = lambda(g,h.i) lambda(h,i), the order the proof uses. Also tested by machine for
S_3 over a non-normal subgroup of order 2.

**General remark (changed).** Only w_1 is required to be empty. w_g w_h w_(gh)^(-1) and s w_s^(-1) are trivial in the group, so both estimates hold, with
constants from finitely many words. Repeated or trivial letters are now harmless. h = g^(-1) covers inverse letters.

**Lambda => Gamma.**
- Substituting w_(s') for s' in r' gives a word trivial in Gamma, so the defect for R' is at most C delta. The right relators are used.
- (a) for Lambda with eps = 1 gives sigma in size k. Only the finitely many lambda(s,i) occur, so C_lambda is uniform.
- Psi is a unitary representation, W an isometry, and the displayed formula is right by reindexing with j = s.i.
- The word s w_(t_i) w_lambda^(-1) w_(t_j)^(-1) is trivial, with the letter s itself; w_s = s is not needed here. The total error is at most
  d^(1/2) max(C_lambda + C delta), independent of k. This is (d) for Gamma, exactly as stated there.

**Gamma => Lambda.**
- Phi(g) is unitary, Phi(1) = 1, and Phi(g) Phi(h) - Phi(gh) consists of d blocks, each at most C delta. So the defect for R is at most C delta.
- (a) for Gamma with eps = 1 is applied in size dk. ||Psi(s') - Phi(s')|| <= C by writing s' in S.
- (changed) t_1 = 1 gives Phi(s') W = W phi^(s'), within C delta of W phi(s'). Right.
- Psi restricted to Lambda, with W, is (d) for Lambda.

**Presentations (changed).** Finite presentability passes both ways along finite index. Independence of the presentation is Remark 2.3 of Garcia
Morales--Glebsky, read. The case Lambda = Gamma, d = 1 of this proof gives it as well.

## The changed passages of the claim

- Operator norm: right. Eilers--Shulman--Soerensen, arXiv:1808.06793, Section 4.2, induce approximate representations with the same formula (Proposition
  4.12) and state that matricial stability does not pass to subgroups of finite index. Example: 12 of the 17 wallpaper groups are matricially
  stable, Z^2 is not. So the claim is false for p = infinity. The other direction is their open question 2; the text does not claim it.
- "every group that contains a finitely presented stable group with finite index is stable": right, such a group is finitely presented.
- Lemma 2.13 of arXiv:2303.08943 and Lemma 3.0.1 of arXiv:2301.00476: both read, both cited correctly.

## Attempts to break it

1. Lambda trivial: finite groups are stable. True.
2. Virtually free groups: stable. Known (Glebe, arXiv:2209.05425, Lemma 2.19).
3. Finitely generated nilpotent groups: stable iff virtually cyclic (Glebe, Theorem 1.1). Consistent.
4. The Klein bottle group K = <a,b | b a b^(-1) = a^(-1)> is matricially stable, but the claim predicts that it is not Frobenius stable. Direct check
   for p = 2: a -> diag(U, U^(-1)), b -> [[0,V],[1,0]] with Voiculescu's U, V in size n, defect about 2 pi n^(-1/2). Pair b a b^(-1) a - 1 with
   Z = diag(1,-1). The first-order terms cancel up to C eps^2, and the pairing has modulus about 2 pi. So a representation at distance eps has
   eps >= c > 0. As predicted.
5. Sp_2g(Z) and GSp_2g(Z): consistent with the node rf-frobenius-stable-kazhdan-group-without-t2.

No counterexample found.

## Weakest point

The proof produces only bounded error, never small error, so everything rests on (d) => (a) in the first result.

Queries: as in my other review.
