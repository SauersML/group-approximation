# Large groups of defects are rare on a torus

*A text behind `a-radial-force-gives-lattice-periodic-gibbs-states-proof`, where its name is [Q]. The other short names in square brackets are explained in EL, `defects-in-a-spring-crystal-summed-at-every-length-proof`. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

**It rests on** EL: 3.2, the rule and Lemma 5.1, Theorem 6.1, Lemmas N1 to N3, 6.8, sections 7 and 8.
**Least sure of:** that N1 (iii) holds with a marked set in place of the connected surface S.
**Why it is so.** Hold the defects of one large group and never take them out, just as [EL] holds the surface S. Then the bound of [EL] can be used as it stands: whatever happens around them costs at most a constant for each of them, and they themselves pay lambda each. This works for groups from the size of a small power of L on. For smaller ones the bound for the whole torus says nothing about one given place.

## 1. The sum on the torus
mu fixed. A hole H has the weight W(H) of [EL], section 8. It depends on the places of its edge only. P >= 0 is the pressure with f(mu, P) = 0 for these weights. T = torus of side L = m sqrt2 (1 + sigma), sigma the last sigma_j of [EL].
*Which placements.* ALL patterns that are connected by bonds and in which **no hole winds around T,** as in [EL], 3.2. A pattern without defects is a crystal that winds around T by a linear map F near a rotation, with F(fcc) containing L Z^3; there are at most L^C of these. **A pattern with defects need not have an F.** Example: two far dislocation lines with opposite Burgers vectors, both winding around T. Paths around T on the two sides of a line differ by a lattice vector. Nothing here needs an F: Theorem 6.1, the lemmas and section 7 of [EL] hold for every pattern of this kind.
Z(T) = the sum over all these placements of e^(mu N - E) prod_H W(H), places integrated and divided by N!. All terms are >= 0.
**(T1)** log Z(T) >= P|T| - C log^6 L - C log kappa.
*Proof.* Expand as in [EL]. The terms without defects are positive for every F. Keep the one of the standard crystal, F = 1 + sigma: it is the integral of e^(-H) for the last energy, and by [EL], 6.8, it is at least the right side, as f = 0 up to L^3 e^(-c a_J) <= 1. All terms with a defect that is never taken out, for all patterns together, are at most exp( C log^6 L + C log kappa - a_J/2 ) times as large in absolute value, by Corollary 6.2; that is small, since a_J >= c L^alpha'. []

## 2. Marked defects
*Parts* K = the connected parts of D_1 (particles at distance <= 3 are joined), delta_K = diam K + 1 <= C|K|. B(K, r) = the closed ball of radius r around one particle of K, chosen by a fixed rule; K lies in B(K, delta_K). *Groups* = connected components of the union of the balls V_K = B(K, 4 delta_K). delta_G = diameter of this union + 1.
*Marks.* Let Gamma be a set of particles of D_1. N_s(Gamma) = number of cubes of side s, of a fixed grid, that Gamma meets, and
  b(Gamma) = sum over s = 1, 2, 4, ..., <= L of s^(tau_1) N_s(Gamma).
tau_1 is the small exponent of [EL], 6; let tau_1 < 1/30. **b says how much defects at Gamma can cost the crystal around them at most.**
**Lemma M.** Let lambda >= C (1 + log kappa). Let 𝒢 be a condition on Gamma and its places in space, such that b(Gamma) <= c_2 lambda |Gamma| and |Gamma| >= q for all these Gamma. Then the placements for which D_1 contains a Gamma in 𝒢 have together at most the weight
  e^(P|T|) exp( - c lambda q + C log L + C log kappa ).
*Proof.* All weights of placements are >= 0. So the weight is at most the sum over all pairs (placement, Gamma in 𝒢 with Gamma in D_1). All patterns are summed at once, whether or not they have an F. **Treat Gamma as [EL] treats S: it is never taken out,** and a cluster is lonely only if it is far from Gamma, too. Nothing in [EL], 3.2, 5 and 7, asks more of S than that. The condition 𝒢 depends on places of D_1 only, and Gamma stays, so it stands in front of every integral over the free sites.
*What else S does in [EL], and what stands in its place here:*
- *S is connected.* This is used in N1 (iii) only, see below. (Also for C log(kappa r) <= C(kappa)|S| in Corollary 6.2; here C log(kappa L) stays as it is.)
- *S is a surface.* N2 (ii) uses it: with an S, a hole that winds has its edge in S. Here no hole winds, and every pattern is connected by bonds. So N2 holds as for S empty.
- *The missing neighbours of S are left out of E'.* Here nothing is left out: all particles of D_1 count in the cost n, those of Gamma, too, so E' >= 2 c lambda|D_1|.
- *N3:* Gamma is never exchanged, so it lies in the first piece, and its places in space are those of ONE true placement.
*N1 (iii) for marks:*  𝓛(D\*) + #D\* <= C b(Gamma) + C|Gamma| + C n/(kappa w^2) + C(w) sum G^_c(N)/kappa.
The proof is that of [EL]. For s = rho_j Lemma 5.1 gives at most n/a_j parts and a set within s of Gamma. The centre N has the true places on Gamma. So N(Gamma) meets N_s(Gamma) cubes of side s, by definition. For points of D\* within s of Gamma take shortest paths to Gamma, and count all paths that end in one of these cubes as one tree. If K of its image points have mutual distances >= C' s, then together with the cube the images of the paths have length >= c C' K s; good cells and true bonds give at most C K s of it, and the bad cells on the paths give the rest. Each cell is used once. So
  N_s <= C ( n/a_j + N_s(Gamma) ) + (the same terms with bad cells as in [EL]).
Multiply by s^(tau_1) and add up. Scales between two rho_j cost a factor C(M). (In [EL] S is connected, so N_s(S) <= C|S|/s + 1, and this gives C|S|.)
*Add up.* At the end the patterns are left that consist of Gamma and of what hangs on it or was never taken out. By Theorem 6.1 with S = Gamma each weighs at most, relative to e^(P|T|),
  exp( 1 - (c_1/2) sum G^_c(N) - 2 a_0|A| - (1/2) sum t + C 𝓛(D\*) + C #D\* + C log(kappa L) ) e^(-E'(D_1)),   E' >= 2 c lambda|D_1|.
Lemma N3 counts all these patterns together, with a factor L^C for the place in the torus and the way of winding, and integrates over the places of D_1, for e^( C(𝓛 + #D\*) + C log kappa |D_1| ); choosing Gamma in D_1 costs 2^|D_1|. Insert N1 (iii). The terms n/(kappa w^2) and sum G^_c/kappa are paid as in Corollary 6.2, C b(Gamma) by lambda|Gamma| if c_2 is small, and all that is left is e^( - c lambda|Gamma| + C log(kappa L) ). []

**(T2) No large group.** Let l >= L^(2 tau_1) and L >= L_0. Then the placements with a group with delta_G >= l have together at most the weight e^(P|T| - c lambda l), **so at most the share e^(-c lambda l) of Z(T),** with another c.
*Proof.* The union of the balls of G is connected. So between two of its points at distance delta_G - 1 there is a chain of different parts K_1, ..., K_r whose balls meet one after the other, with sum delta_(K_i) >= c delta_G. Let Gamma be their union: |Gamma| >= c l. Join neighbours in the chain by segments, and the particles of each K_i by steps of length <= 3. This is one connected set of length at most C|Gamma|, so N_s(Gamma) <= C (|Gamma|/s + 1) and b(Gamma) <= C|Gamma| + C L^(tau_1), at most c_2 lambda|Gamma|, since |Gamma| >= c L^(2 tau_1). Now Lemma M; its other terms are far smaller than lambda l. For the share divide by (T1). []

## 3. What it is for
The page on order, section 4: a change in a bounded region doesn't change the lattice F of the torus, but for a tiny probability. There l = L^(1/2). The patterns without an F are in Z(T), so the bound holds for them, too.
