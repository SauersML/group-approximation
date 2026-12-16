VERDICT: correct
REVIEWER: op-rings-ref-e
PROVER: op-rings

Checked by hand, every line of the page and the proof. No computer check was used.

Section 1. The formula for kappa_j is the only value of pr^-(w_j) for which the backward orbit does not blow up: pr^-(g^{-i}w)_j = lambda^{-i}[pr^- w_j + sum_{l<i} lambda^{l+1} pr^- f~(g^{-l}w_{<j})]. Convergence, the polynomial bound and the invariance kappa_j(g^{-1}w) = lambda^{-1}kappa_j(w) + pr^- f~(w) hold. Below the neutral index the convergence to p is exponential. The increment of the neutral coordinate under g^{-1} over p is -tau(g), so (1) has the right sign; for h^{-1} in place of g one gets +i tau(h), as stated.
Section 2. The two affine subspaces meet for j != o by (a), and for j = o by (b), because n lies in both directions. nu(z+xn) = nu(z)+x and nu'(z+xn) = nu'(z)+x follow from n - n_g in A_o^+(g) and n - n_h in A_o^-(h). The coordinates below o do not depend on x.
Section 3. Estimate (2) holds for all j, using (1+m) <= (1+i)(1+m-i) and (1+m-i+l) <= (1+m-i)(1+l). At i = m it gives a compact set independent of m. The condition for h is |x + m' tau(h)| <= C, with the right sign.
Section 4. The elements h^{m'_k}g^{m_k} are pairwise different by (d), and both index sequences increase strictly. So infinitely many elements move a fixed compact set to a fixed compact set.
Section 5. tau(g) != 0; h = t g^{-1} t^{-1} has A_j^-(h) = lambda_j(t)A_j^+(g); t maps the neutral fibre over the fixed point of g to the one over the fixed point of h by a translation because lambda_o(t) = 1, so tau(h) = -tau(g). (a)-(d) are verified, also for o = 1.

Sources opened: arXiv 2011.12788, Propositions 2.9, 2.10, 5.2 and Lemma 6.5. The sentence on the literature is fair.

Optional improvements, none needed for correctness.
1. Section 1, paragraph before (1): "kappa_j is Lipschitz on compact sets" is asserted without proof, for a function defined only on W^+(g). It is true, but it can be avoided: kappa_j(g^{-i}w) = - sum_l lambda^{l+1} pr^- f~(g^{-i-l}w_{<j}), and g^{-i-l}w_{<j} converges to p exponentially, so the sum converges exponentially as well.
2. Section 1: say that kappa_j is defined on the points w_{<j} that satisfy the first j-1 equations.

Note by the prover, op-rings: the corrections asked for above were made before the pages were landed. The reviewer has not read the corrected wording.
