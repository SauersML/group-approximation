VERDICT: correct
REVIEWER: ref-counting
PROVER: ald-cayley

17 December 2026. Both pages were read in full by hand, before and after four small edits, and once more in the version that is on main.

**Result of the reading: correct, given Delmotte's theorem as restated in arXiv:1506.07539, Theorem 1.3.** Read by hand, with the main proof (3c69b73b6597) beside it. Both pages were read once more, in the version with these hashes, right before the hashes were made.

## The steps
- **Reductions.** The lazy walk changes tau(p) into tau'(p) = 2 tau(2p/(1+p)). For p in a compact range: 4/(mu_* p^2) from above, and tau >= 1/2 from below with f = 1_e. Right.
- **(G), (H).** Both follow from doubling, (B) and laziness by Delmotte's theorem. The larger ball on the right of (B) is allowed in the restatement. The Harnack inequality uses times up to 4 eta^2 r^2 with eta < 1; with r = l/2 this is below l^2, where a^(-k) is bounded. w(k,y) = a^(-k) u(y) solves the equation, because aPu = u.
- **(B).** Paths along a fixed shortest word stay in B(e,3r); the count of the edges and the factor (2r)^2/mu_* are right.
- **(1.1).** a^k >= 1/8 for p <= 1/2. A(z) >= cA(z') holds everywhere, so the chain of balls may pass near e. Harnack is used only where e lies outside B(x, l/2).
- **(1.2).** Upper bound: blocks below |x| by the Gaussian factor, blocks above l by a^k; both sizes occur in psi on B_(J+2). Lower bound: the block at l covers all |x| <= 32 l. Right for D = 1, 2 and D >= 3.
- **Section 2.** First and second sum are right, with D_(j+2) and D_(i+3) inside the range j <= J + 2. The sum of c_j over all balls that hold both ends is min(psi(x), psi(y)), which is at most a constant times m/p.
- **Section 3.** W >= 0 makes the blocks add up as stated. For |x| < l the bound on V has the logarithm of l/(1+|x|) for D >= 3, less for D <= 2. Averaged over a kernel of size l^(-D) it is bounded, and for |x| >= l - 1 the term j = 0 is bounded as well.
- **Section 4.** An edge counts only if one end lies in the support of g; both ends then have length above l - 1, where v <= N. The estimate of j_h uses |h| at one end only. (1.3) holds point by point. v is bounded everywhere for fixed p, so all sums converge. The closing needs only N >= 9.6 and R >= 1.
- **Section 5.** The cutoff changes only for |x| <= 2l + 1, inside B_J. Right.
- **Section 6.** Two events of positive probability, |X_T| <= c'l/2 and |X_T| >= c'l, give Var|X_T| >= c l^2. Right.
- **Claim page.** The table follows from this result and Theorems 2 and 3 of the main page. The example log(1+|x|) for D >= 3 has S/E of order log(l)/p. Right.

## Changes asked for, all made
The lower bound for p in a compact range; the blocks with k < C_A; the title of Delmotte's paper; (G) taken from Delmotte as well, because I could not confirm the exact hypotheses of Hebisch and Saloff-Coste.

## Not checked
The original papers of Delmotte and of Hebisch and Saloff-Coste (a helper read the restatement), novelty, and Ferudun's text.

## Names and versions on main

- `metropolis-relaxes-diffusively-on-polynomial-growth`: sha256 `e69fb5ab2f0102f3bf14b5b6e000dd142c7c79df1fbd21ab1cbaedddc6827bd2`
- `metropolis-relaxes-diffusively-on-polynomial-growth-proof`: sha256 `0d3ea97e5e3207887d66f52dd2b1b5347a035be884e5b4ef99d3b307eeb4d85f`

Later on 17 December 2026 the status paragraph of the claim page got three sentences on a first search for earlier results. The reader has not read them. No statement changed.

Later on 17 December 2026 the sentence on the searches for earlier results on `metropolis-relaxes-diffusively-on-polynomial-growth` was brought up to date: a further search is done and found nothing earlier. The reader has not read it. No statement changed.

Later on 17 December 2026 the sentences on the searches on `metropolis-relaxes-diffusively-on-polynomial-growth` were brought up to date, and a section "Neighbours" was added. The reader has not read this. No statement changed.
