---
rg: 2
id: sp-n-1-critical-l-p-exponent-is-4n-plus-2
kind: claim
title: "Sp(n,1), n = 2,...,7, and its lattices have fixed points on every L^p space exactly for p < 4n+2, and the critical exponent of Sp(n,1) tends to infinity with n"
distinct_from:
  sp-n-1-and-f4-have-fixed-points-on-explicit-l-p: "That gives a range that stays below 19 for every n. This gives the exact exponent for n = 2,...,7 and shows that it tends to infinity with n, by one more identity, for real valued functions only."
---

**Status, 2026-12-17. OPEN CLAIM with a written proof,** in `research/artifacts/drafts-1217/sp-n-1-critical-l-p-exponent-is-4n-plus-2-draft.md`; it takes the theorems of Marrakchi and de la Salle and of Pansu as given. AI proof. Two AI agents have each read it in full, without exchanging notes, and found it correct.
One of them also tested the main inequality for n = 2 and 3 by an independent exact computation. Step 2 was rewritten after that, so that it uses no regularity theorem for r-harmonic functions, and a proof for the endpoint p = 4n+2 was added, which is a known fact once the exponent is known; both readers have read these two parts as well and found them correct.
The part on F_4(-20) was read by one of them, who had derived it independently by hand. No human has read any of it. The search whether this is known isn't finished: we found no earlier answer to the exact value or the limit. Not searched yet: OpenAlex, MathOverflow, the papers citing three of the sources, MathSciNet, zbMATH, Google Scholar.
Until then nothing here is called new.

## Statement
Let rho(n) = 4n+2 for 2 <= n <= 7, and rho(n) = [ 22n - 4 + 4 sqrt(10(n-1)(n+8)) ]/9 for n >= 8. Let G = Sp(n,1), n >= 2, or a lattice in it.
**Theorem.** For 1 <= p < rho(n) every continuous action of G by affine isometries on a space L^p(Z,m) has a fixed point. For 2 <= n <= 7 this is sharp: for every p >= 4n+2 there is an action on an L^p space without a fixed point.
[(Z,m) is a standard measure space, and the linear part is complex linear. Real L^p spaces are included, by complexification. For p > 4n+2 the sharpness is Pansu's theorem. At p = 4n+2 it follows from the exponent, because for groups with property (T) the set of p with fixed points is known to be open.]

In the notation of Marrakchi and de la Salle: p_G = 4n+2 for n = 2,...,7. And p_G >= rho(n) for n >= 8, where rho(n)/n tends to (22 + 4 sqrt 10)/9 = 3.8499..., so p_G tends to infinity with n.

| n | 2 | 3 | 7 | 8 | 10 | 20 |
|---|---|---|---|---|---|---|
| rho(n) | 10 | 14 | 30 | 33.985 | 41.89 | 80.86 |
| 4n+2 | 10 | 14 | 30 | 34 | 42 | 82 |

For F_4(-20) and its lattices the same method gives fixed points for p < 21.91, so 21.91 <= p_G <= 22 (upper bound: Pansu). The exact value is just missed.

What was asked. Marrakchi and de la Salle (arXiv:2001.02490, p. 18) ask for the exact value of p_G for Sp(n,1) and F_4(-20), and whether it tends to infinity with n. Drutu and Mackay (arXiv:1607.04130, Question 1.4) ask whether the critical exponent of a hyperbolic group
with property (T) is the conformal dimension of its boundary; for these lattices that is 4n+2.
Not decided here: F_4(-20) between 21.91 and 22; n >= 8 between rho(n) and 4n+2; other hyperbolic groups; closed subspaces of L^p (Bader-Furman-Gelander-Monod, Question 3.2); proper actions for all p from the critical exponent on (Drutu-Mackay, Question 1.3 (b)).

## Why it is true
A cocycle on L^r has a primitive u with the least energy, an r-harmonic function on N for each point of the measure space. We look for an identity of Bochner type that forces du = 0. It must fail at r = 4n+2, since there Pansu's functions
begin to have finite energy. Near the boundary at infinity they look like one function, the horizontal coordinate u = x. So any sharp identity has to be an equality exactly on this function at r = 4n+2. There are three identities to combine: two
from parallel tensors, and one more, because for real valued u the tensor may depend on the direction of du. Equality on u = x at r = 4n+2 fixes the combination, up to a factor. For n <= 6 this one combination is positive
everywhere else. (n = 7 is the limit case, and beyond it a condition far from u = x interferes slightly.)

## Attempts: n >= 8, between rho(n) and 4n+2 (33.985 against 34 for n = 8)
*Where it hurts.* Equality on u = x at r = 4n+2 fixes beta and eta, and then L2 = (14-2n)/(3(n+4)) < 0 for n >= 8, while L2 - eta stays positive. The part of h that gets the negative sign is K: the trace-free part of h on H^{n-1} that doesn't commute with the J_a. It is far from u = x.
Ruled out, by hand; the readers have not checked this list:
1. *More identities of the same kind.* xi = |B|^r A(v)h with A equivariant under the stabiliser M of v. There are six equivariant maps Sym^2 p -> p: three into R (t0, S_J, the trace on H^{n-1}), one into Im(H) (tau), two into H^{n-1} (T_perp, Y). The third derivatives of u drop out iff the symmetrisation of A in Sym^3 p is 0. The invariants
   of Sym^3 p are t^3, t|Im|^2, t|H^{n-1}|^2, and the symmetrisation is onto, so 6 - 3 = 3 identities remain. The derivative of the equation tr h = -s t0 allows one more A, but this one vanishes on all h that satisfy the equation. So (I), (S), (D1) are all.
2. *Other weights,* f(|B|) in place of |B|^r, also different ones for the three identities. Integrability needs f <= C|B|^r. Put f = |B|^r g(log|B|), g bounded with values in R^3. Positivity is a condition (g,g') in a convex cone. The average over a long interval of log|B| is (mean of g, almost 0), so a constant g does as well.
3. *The spectral gap for the function |B|^{r/2}.* On u = x at r = 4n+2 the form D is 0, but (r^2/4)|T|^2 - 8n = (2n+1)^2 - 8n > 0. So this inequality can only enter with a weight that tends to 0 as r -> 4n+2. It may raise rho(n) a little, but it can't reach 4n+2.
What is left: *inequalities* instead of identities. For sections |B|^{r/2}F(v) with values in the bundles of h1, h2 and higher ones, use all quadratic forms in the covariant derivative that are >= 0 in every unitary representation without invariant vectors. For the bundle p alone this gives nothing (the norms of the components of the derivative were computed for all three types of principal series).

## Credit
- *The question:* Bader-Furman-Gelander-Monod (Acta Math. 198 (2007), Question 3.2, with closed subspaces), Chatterji-Drutu-Haglund, Drutu-Mackay (Question 1.4), Marrakchi-de la Salle (exact value and limit). *Upper bounds 4n+2 and 22:* Pansu; Cornulier-Tessera-Valette.
- *Passage to measure preserving actions, lattices:* Marrakchi-de la Salle, Theorems 4.3 and 8.6.
- *Endpoint (for groups with (T) the set of p with fixed points is open):* known; the argument goes back to Fisher and Margulis. See Drutu-Kapovich, Geometric Group Theory (2018), Drutu-Mackay, p. 3, and Marrakchi-de la Salle, p. 2.
- *Method at p = 2:* integrated formula with a parallel tensor Q, <Q,R> = 0, for unitary coefficients on these spaces: Pansu, Bull. Soc. Math. France 126 (1998), 107-139, section 5, Proposition 3 and Lemma 4; before that Corlette, and Mok-Siu-Yeung (after Calabi, Vesentini, Borel).
- *p-harmonic maps with vanishing energy as a way to fixed points on L^p:* Bourdon, Publ. Mat. 56 (2012), 375-392, sections 2-4, for actions on 2-complexes; the strategy goes back to Gromov, Random walk in random groups (2003), section 3.11.
- *Identity (I):* the p-Bochner formula, Uhlenbeck, Acta Math. 138 (1977), Theorem 1.10; Stern, arXiv:2403.19481, Proposition 3.1. *Identity (S):* with the weight |du|^{p-2} and one parallel J, Blacker-Seto, Proc. AMS 147 (2019), arXiv:1804.10876, p. 6.
- *Identity (D1):* no earlier version found. The constant 12 is the quaternionic sectional curvature of Kong-Li-Zhou, J. Differential Geom. 78 (2008), Theorem 1.3. Related in kind: Walczak (1990) and Rovenski, arXiv:2008.01974, for orthogonal distributions.
- *Nearest results:* Oppenheim, arXiv:2112.02929, Theorem 1.5, Corollary 1.6, Theorem 1.8 (random groups: fixed point range and conformal dimension grow at the same rate); Dat-Dung-Luo, arXiv:2507.07513, Theorem 1.5 (scalar L^p harmonic 1-forms on quaternionic Kaehler manifolds);
  Lavy-Olivier and Czuron-Kalantar (finite invariant measure, all p).
