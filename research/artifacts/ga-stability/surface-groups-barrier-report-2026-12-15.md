VERDICT: no obstruction found
REVIEWER: ga-stability-referee-3
PROVER: ga-stability

Scope. I tested the argument against known results and extreme cases, and to do that I also re-derived the main inequalities of every lemma by hand. I found no step that fails and no known result that the argument contradicts. This is a sceptical reading, not a formal verification. I found only minor points; they are listed at the end.

A small numerical test (one thread, d <= 90) agreed with three identities: the derivative formula (1.1) of the Newton step, the gluing identity W(T+) = W(T) + 1, and the surgery. On a Voiculescu pair with W = exp(2 pi i/90), the surgery changed the winding number from -1 to 0 and gave ||W(T+)-1|| of about 2 pi h, as claimed. The scripts were throwaway checks and are not kept.

## (a) Does the argument prove too much?

The surface relator is used in three places.

1. **Newton step (decisive).** Each generator occurs exactly twice, with opposite signs, and there is one relator. So D D* acts on M_d itself and equals sum_X (2 - Ad h_X - Ad h_X^-1). The h_X generate the same group as T, by an exact word identity that does not use W = 1. Hence (i) a gap of T gives a gap of D D*, and (ii) exp(-t D D*) contracts the operator norm. (i) is the quantitative form of the duality H^2(G,Ad) = H_0(G,Ad). (ii) is what controls the quadratic error in the normalised norm.
2. **Surgery.** It uses that the relator is a product of commutators (determinant 1) and that there is a second, free handle in which to close the new block.
3. **Gluing.** It uses that a_1 occurs only in [a_1,b_1], so A_1 may be multiplied by any unitary commuting with B_1.

**F_2 x F_2** (not flexibly HS-stable: Ioana, arXiv 2108.09589, Theorem B). Step 1 fails for every representation. There are 4 generators and 4 relators, and the presentation complex is aspherical with Euler characteristic 1. So dim H^2(Ad) = d^2 + dim H^1 - dim H^0 >= d^2 - 1 for an irreducible representation of dimension d. The linearised relator map has a cokernel of dimension at least d^2 - 1, and no spectral gap repairs this. Ioana's later paper (arXiv 2611.36797) says that his defects tend to 0 even in operator norm. So the surgery is not what separates the two cases; the Newton step has to fail, and it does. The gluing also breaks: the rotation of a_1 must commute with both b_1 and b_2, and the selection lemma needs one common eigenbasis.

**Z^2 x| SL_2(Z)** (not flexibly HS-stable: Ioana, Spaas, Wiersma, arXiv 2006.01874). The projective representations of dimension p with [a,b] = exp(2 pi i/p) have a uniform gap by relative property (T), and their defect tends to 0 in operator norm. So the statement `surface-relator-gap-gives-nearby-representation` is false for this group. Its proof fails there twice: D D* is not a Laplacian on M_d, and the surgery that removes the winding number of [a,b] destroys the relations of the SL_2(Z) action. For surface groups the analogous tuples exist, but the surgery removes the winding number at the cost of O(h^-2) extra dimensions.

**Infinite property (T) groups, strict version.** The argument always adds l + 9m dimensions, except when l = 0. It never claims d' = d, so it does not contradict Becker and Lubotzky.

**Two further tests that I added.**
- *Groups with vanishing H^2 for all unitary coefficients (some p-adic lattices).* If L^2-surjectivity of D were enough, the argument would point towards flexible HS-stability of such lattices, which in the property (T) setting is tied to the existence of non-hyperlinear groups (Dogon, arXiv 2211.10492; Dogon and Vigdorovich, arXiv 2506.20843). It does not prove this. With several relators D D* acts on M_d tensor C^R with operator coefficients, and its semigroup has no reason to contract the operator norm. So (4.1) and (4.3) are not available.
- *BS(2,3)*: one relator, hyperlinear, not residually finite, hence not flexibly HS-stable. The generator a occurs five times with exponent sum -1, so D D*(1) = 1, not 0. D D* is not a Laplacian and Section 3 of the Newton proof fails.

**Consistency with positive results.** Flexible stability implies the very flexible version, which is known for surface groups (Fournier-Facio and Willett, arXiv 2603.18456). The obstruction used for the two counterexamples above (no u.c.p. lifts) is absent for surface groups, because they have the lifting property. Some traces on surface groups are not limits of finite-dimensional traces (Gao, Ioana, Vigdorovich, arXiv 2605.02242, from the failure of Connes embedding). There is no conflict, because the argument starts from matrices.

## (b) Small and extreme cases

- **d = 1.** W = 1 always and the gap condition is empty. Attachment with m = d = 1: P = 1, o = -1, and (2.1) holds because a map C^9 -> C has a kernel of dimension at least 8. Correct.
- **All unitaries 1.** Q = C is of type I_1, so step 1 of the main proof gives the trivial representation. In the attachment lemma (H) forces e = 1, which is consistent.
- **T a sum of one-dimensional representations.** Q is abelian and step 1 handles it. In the projection lemma h_t = (1-f) + e^{-2t} f, so its hypothesis fails unless tr f is close to 1. This is right, because the conclusion would be false.
- **T = n copies of one irreducible representation of dimension r.** If r <= E, step 1 applies. If r > E, take f = f_0 tensor 1 with f_0 of rank one: tr f = 1/r, h_t = (e^{-tL_0} 1) tensor 1 decays, and the 9m-dimensional expander block with m >= n breaks the commutant M_n.
- **Voiculescu-type pair, W = exp(2 pi i/d).** The limit is abelian (type I_1), so step 1 applies. In the surgery: Z = 1, |t| = 2 pi, r_1 = ceil(2 pi/h), l <= C h^-2. The stated bound C h^-2 D d has the same size. Correct.
- **W with eigenvalue -1.** arg takes values in (-pi,pi], Tr arg W is in 2 pi Z, and det Z_1 = 1 still holds. For W = diag(-1,-1,1,...,1): t = 0, r_1 = 0, rank(Z_2-1) = 2.
- **W different from 1 only on a line.** Impossible, because det W = 1. The nearest case, -1 on a line and exp(i pi/(d-1)) elsewhere, gives |t| = pi, det S = -1 and det Z_1 = 1. The case distinction Z = 1 or Z not 1 in the bound for r_1 is needed, and it is correct.
- **No spectral gap at all.** This is the case for which steps 2 to 5 of the main proof are made. Only the injectivity of L on L^2(M) is used, not a gap of T.
- **Gap tiny on one line** (T = T_0 + a character). The ultraproduct does not see the line. The finite-dimensional lemma does: the projection r onto the line satisfies tr(r h_t) >= (1 - ta) tr r, so the line lies almost inside q. If the line is close to a basis vector, that index is "big" and is put into e. If it is spread out, the MSS selection keeps a fraction 1/(2K) of it.
- **Gap repair after surgery.** x may live on the l new dimensions, where nothing is known. Inequality (1) has the error l/d and is used only for ||x|| <= 1, that is for h_t. The projection lemma then upgrades it to all x. This is the most delicate point of the proof, and it is correct.

## (c) Hidden dependence on the dimension

I found none.
- Newton step: the semigroup contracts both norms with constant 1. The only logarithm is log(1/h).
- Projection lemma: a random diagonal projection would lose log d. MSS with r = 2, iterated log_2 K times, loses only a factor bounded by an absolute constant, because the sum of (s 2^j)^(1/2) is geometric and s K = c_1.
- Attachment: (2.1) also holds for X of rank one, because |X| almost commutes with an expander tuple and is therefore almost scalar. The constants are those of Hastings and compactness for finitely many m.
- Ultraproduct: only ||h_n||_2 is transferred, which is a statement about the 2-norm. Everything about subspaces of small dimension is then proved in finite dimension.
- d enters only through l <= C h^-2 D d, that is through l/d.

## (d) Winding number

It is handled correctly. Tr arg W / 2 pi is the Kazhdan-Voiculescu invariant.
- The input of a stage may have any winding number. The surgery makes it 0 by moving the phase t onto a block of rank r_1 and cancelling that block with l new dimensions.
- Gluing keeps it at 0, since W(T+) = W(T) + 1.
- The Newton step keeps it at 0, since det W = 1 and W stays within 1/2 of 1 along the path.
- It is re-established at every stage, also when l = 0.
- There is no conflict with the operator-norm no-go theorems, because the surgery is a change of small rank and not of small operator norm. It is also in line with the recent proof that Z^2 is flexibly stable in operator norm (Lubotzky and Salomon, arXiv 2607.17578).
- When l = 0 for all late stages, |Tr arg W| <= C D d < 2 pi, so the winding number is 0 automatically.

## (e) Order of quantifiers

It is correct.
- Main proof: e, then E and K, then the sequence T_n, then f and t (which depend on the sequence), then q, k and k_0, then D_0(g,k_0,e/8), and last n. Dependence on the sequence is allowed because the proof is by contradiction. This is why there is no rate, as the statement says.
- Gap lemma: K_*, then B with log(1/k_j) <= 2^j B, then h_0, then D_0 = h_0^12. The gap decays like exp(-2^j B) and the error like h_0^(3^j), so condition (0) holds at all stages for one choice of h_0.
- j_0, the stage after which the dimension is constant, depends on d. This is harmless, because it is used only for convergence.

## (f) Literature up to 15 December 2026

I found no proof and no disproof of strict or flexible HS-stability for surface groups of genus >= 2. A search cannot exclude a very recent or unindexed paper.
- Becker and Lubotzky, arXiv 1809.00632, Section 4.1: the question is posed.
- MacMahon, arXiv 2610.21080 (15 October 2026), Example 6.1: unknown whether they are HS-stable.
- Fournier-Facio and Willett, arXiv 2603.18456: very flexible stability.
- Lazarovich, Levit and Minsky, arXiv 1901.07182: flexible stability in permutations.
- Gao, Ioana and Vigdorovich, *Characters of surface groups*, arXiv 2605.02242 (May 2026): every tracial representation is a limit of factorial ones with spectral gap. They use the identity [a,bu] = [a,b] for u commuting with a, which is the idea of the gluing step, in infinite dimensions. It does not give the claim.

The manuscript's own status paragraph agrees with what I found.

## Minor points (none affects the result)

1. `surface-relator-gap-gives-nearby-representation-proof`: K_* >= C/e_0^2 gives C/K_* <= e_0 only if e_0 <= 1, and K_* = 1 would give log K = 0 and t = 0. Say "we may assume e_0 <= 1" and require K_* >= 2. The main proof needs e <= 1 in the same way.
2. `diagonal-projection-...-proof`, Section 4: the number 0.98 needs K >= 2. For K = 1 it is 0.969, and the final bound 1/2 still holds (0.519).
3. Main proof, step 1: "eventually" should be "for u-almost all n".
4. Literature: cite arXiv 2605.02242 for the commutator identity and for the infinite-dimensional version of creating a gap.
5. Surgery proof, step 1: say that h <= 1/C is what keeps the path from 1 to V away from the eigenvalue -1. The continuity of Tr arg depends on it.
