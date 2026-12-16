---
rg: 2
id: deep-powers-keep-the-second-l2-betti-number-zero
kind: claim
title: Adding a deep power f^M = 1 to a two-dimensional hyperbolic special group with a spectral gap in degree two keeps the second L2-Betti number exactly zero, if an l2-cocycle detects f
distinct_from:
  free-by-cyclic-groups-have-many-almost-actions: that page needs the second L2-Betti number to be 0 and leaves open when an added power keeps it 0; here is a sufficient condition for one added power.
  l2-betti-number-forces-many-almost-representations: that page is about matrices and needs no condition on the second L2-Betti number.
---

**Notation.** K is a non-elementary hyperbolic group, virtually compact special, of rational cohomological dimension at most 2. The element f of K has infinite order, and E is the maximal virtually cyclic subgroup that contains f. The group E acts by conjugation on its infinite cyclic subgroups of finite index that are normal; this gives a sign eps: E -> {1, -1} with eps(f) = 1. Let H_f be the space l2(K/E) twisted by eps, that is, the unitary representation of K induced from eps, and let b be its base vector, so e b = eps(e) b for e in E. Write K_M = K/<<f^M>>. beta_i is the i-th L2-Betti number.

**Two conditions.**

- (Gap) H^2(K; l2(K)) = 0, without closures.
- (Detection) There is a cocycle delta: K -> H_f such that the coefficient of delta(f) at b is not 0.

**Theorem.** Assume (Gap) and (Detection). There is M_0 such that for all sufficiently large multiples M of M_0 the group K_M is hyperbolic, virtually compact special, of rational cohomological dimension at most 2, and

    beta_2(K_M) = 0,   beta_1(K_M) = beta_1(K) - 1/(M [E : <f>]).

So K_M is virtually free-by-cyclic, by the theorem of Kielak and Linton.

**Corollary 1.** Both conditions hold for every f of infinite order if K is (a) finitely generated, virtually free and not virtually cyclic, or (b) the fundamental group of a closed orientable surface of genus at least 2.

**Corollary 2.** For K and M as in the Theorem, the density of almost actions of K_M on finite sets is at least beta_1(K) - 1/(M [E : <f>]) (`free-by-cyclic-groups-have-many-almost-actions`).

**What it says.** Lueck approximation shows only that beta_2(K_M) is small. It must be exactly 0 to give a free-by-cyclic group. The Atiyah conjecture, known for these groups, says that beta_2(K_M) is a multiple of a number of size about 1/M. So an error smaller than this is no error. The gap makes the part that comes from the old relations exponentially small in M. The cocycle shows that the new relation is not wasted.

**Proposition (what Detection says about subgroups).** If (Detection) holds for f in K, then beta_1(H) > 0 for every finitely generated subgroup H of K that contains f and is not virtually cyclic.

**Detection cannot simply be dropped.** Let K = H * Z, where H is a hyperbolic extension of F_3 by Z, and let f be in H. Then beta_2(K_M) > 0 for all deep M (see the Attempts in `free-by-cyclic-groups-have-many-almost-actions`). Here beta_1(H) = 0, so (Detection) fails by the Proposition.

**What was known.** For free groups K, and for surface groups with one added relation, the vanishing of beta_2 is known for every M >= 1 (Dicks and Linnell, https://arxiv.org/abs/math/0508370). For Dehn fillings in general, Petrosyan and Sun, https://arxiv.org/abs/2412.16090, show that the L2-Betti numbers are close to the expected ones. We found no earlier criterion for exact vanishing after one added power (short searches, 2026-12-16).

**Soficity.** Nothing new: all groups here are residually finite.

## Attempts

**Repeating the step (2026-12-16, open, not continued).** Work on this step is closed; what follows is the state in which it was left. To reach a torsion group one adds powers infinitely often. The Theorem gives beta_2(K_M) = 0, but not (Gap) for K_M, and the next step needs it. For the old relations alone, the proof shows that the spectral projection below half the old gap has dimension at most C e^{-cM}; it does not show that it is 0. This would follow if norms in the reduced C*-algebra of K_M converge to those of K on every fixed element of the group ring as M grows. A rapid decay inequality for K_M with constants polynomial in M would give that. For the new relation the proof bounds only a Hilbert-Schmidt norm, so a gap needs a further argument: one would want the operator norm of p g p to tend to 0 for g outside E, where p is the projection that belongs to f. (Detection) must also pass to K_M, for all elements at once. A natural guess for its meaning is that functions on K with square-summable differences separate the two ends of f in the boundary of K; compare the l_p-equivalence relation of Bourdon and Kleiner, https://arxiv.org/abs/1203.1233.

**The converse (open).** If (Gap) holds and (Detection) fails, the new relation should be wasted for every deep M. The proof below does not give this: a small Hilbert-Schmidt norm does not bound a rank from above.

Route: `deep-powers-keep-the-second-l2-betti-number-zero-proof`.
