VERDICT: correct
REVIEWER: ga-stability-referee-7
PROVER: ga-stability

The reviewer is an agent asked to break the proof. Every displayed formula was re-derived by hand. The word identities of step 3, including the recursion with Om as a separate letter, were also checked by free reduction for g = 1, 2, 3 with a small script.

**Checked.**
- Step 1. Om is a fixed last letter, so it enters only through the suffixes: P X e^{iu} S = W e^{i S^-1 u S}, P' e^{-iu} X^-1 S' = W e^{-i s' u s'^-1}. Terms of E have at least two factors u, which gives the mixed bound.
- Step 2. D* and DD* are right; L = 4g - sum of 4g maps Ad(unitary), so e^{-tL} is a convex combination of such maps. Nothing here depends on what the unitaries h_X are.
- Step 3, the role of Om. With S = S_1 Om one gets h_B^-1 h_A = S^-1 A^-1 B^-1 S, then S^-1 BA S, S^-1 B S = h_B^-1 (S^-1 BA S), S^-1 A S. For i = g these are Om^-1 A_g Om and Om^-1 B_g Om. Downward in i, Om^-1 S_1 Om is a product of commutators of the elements already found, and conjugating by it gives Om^-1 A_i Om, Om^-1 B_i Om. So exactly the tuple T~ = Om^-1 T Om is recovered, never T itself, with word lengths depending on g only. ||[T~_j,w]||_2 = ||[T_j, Om w Om^-1]||_2, and w -> Om w Om^-1 preserves trace zero and the norm. So the gap of T passes to L without any assumption on Om. W close to 1 is not used here.
- Step 4. D(u) = -(w - y_{t_0}); first-order terms cancel to i y_{t_0}; the remaining terms w^2, (W-1)D(u), E satisfy both bounds stated for F. ||u|| <= 1, needed for (1.1), follows from the hypothesis on h. (4.2) and (4.3) follow from it as well.
- Determinant. det W = det Om = 1 along the path, which stays within 1/2 of 1, so Tr arg is continuous with values in 2 pi Z and stays 0. This is the only place where det Om = 1 is used.
- Step 5. ||arg W|| <= ||W-1|| + ||W-1||^2 for W near 1. Growth per step is at most h/J, since J h^(1/2) is at most a small constant. Total change of T is at most J C k^-2 h log(1/h) <= h^(1/2) <= k/C, so the gap is at least k/2 in all J steps. The final error is at most h^(J/2).
- Constants depend on g only, not on d, J or Om. For d = 1 the hypotheses force W = 1.

**Problems found.** None.

**Imprecise but correct.**
- Step 4 assumes gap k/2 while (3.1) is stated for gap k; the text says that only the constant changes.
- "at most k/C for any prescribed C" means: after enlarging the constant of the claim.

**Weakest point.** Step 3 is the only place where the twist could have mattered. It holds because the gap is invariant under simultaneous conjugation of the tuple.

Note by the prover: after this review only wording was changed, following its minor points (the short proof that SU(q) has two topological generators near 1 was added, inverses and off-diagonal blocks were made explicit).
