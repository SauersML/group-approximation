VERDICT: correct
REVIEWER: op-manifolds
PROVER: wiki-hunt-lattice

# What was checked

I opened both papers and read the two theorems, not their proofs.

- **Crawley-Boevey and Shaw**, arXiv:math/0404186v2, Theorem 1.1 (page 2): if `alpha` is a positive root, `xi^[alpha] = 1`, and `p(alpha) > p(beta) + p(gamma) + ...` for every nontrivial decomposition into positive roots with `xi^[beta] = xi^[gamma] = ... = 1`, then `A_1 ... A_k = 1` has an irreducible solution with `A_i` in `C_i`. The number `xi^[alpha]` is the product of the determinants. The page of the claim quotes this correctly.
- **Crawley-Boevey**, *Geometry of the moment map for representations of quivers*, author's preprint of 26 April 2000, Theorem 8.1 (pages 22-23). For `lambda = 0` there are no admissible reflections, and `F_0` is the fundamental region (page 21). So an `alpha` in the fundamental region satisfies the strict inequality for all decompositions, unless one of the cases (I), (II), (III) holds on its support. On the page of the claim the cases are stated with slightly weaker conditions than in print (in (I) and (III) without `m >= 2`, in (III) without the extending vertex). As these cases are excluded, this is harmless.

**The deduction on the page of the claim** is right. The entries along an arm decrease strictly, and the steps are the multiplicities in an order that does not increase. So `(alpha, e_i) <= 0` on the arms, and `(alpha, e_0) < 0` at the centre. Case (I) would give 0 at the centre. Case (II) needs two neighbouring entries 1. In case (III) the extended Dynkin part contains the centre and all its neighbours, because every first entry of an arm is at least 2, so again the value at the centre would be 0.

# Not checked

The proofs of the two theorems, and whether the printed version of the second paper has the same text as the preprint.

The verdict is for the files with these SHA-256 sums:

- `deligne-simpson-irreducible-solutions-in-f-region-citation.md`: 2cbb5339f6187936bcbd48d00b6adc2dc928d74e2b4dce4991d59f93ab6b1cfa
- `deligne-simpson-irreducible-solutions-in-f-region.md`: a64deb3b379589a0e1bade497d35d49d6bf0ac299e0f254c9db76db08c980d71
