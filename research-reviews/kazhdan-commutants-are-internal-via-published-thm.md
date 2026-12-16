VERDICT: correct
REVIEWER: ga-cite-exist-ref-3
PROVER: ga-cite-exist

**Result.** Theorem B is quoted correctly, the passage from property (T) to inequality (1.1) is right, and together they give the target claim with the same quantifiers. This review describes the present text (second reading, 2026-12-15). Nothing is left to fix.

**What I opened.** arXiv:2609.37761v2 (fresh download, identical to `dl/alt.pdf`), pages 1 to 4 and Section 6. Also Liu's manuscript of 20 September 2026, Theorem 1.2, to compare it with the target.

**Citation.**
- Theorem B, inequality (1.1) with the factor `1/(4h)`, the condition `kappa in (0,1)`, and the meaning of `E_C`: all agree with page 2.
- "Internal" means `[A_n]_omega` for unital *-subalgebras `A_n` of `M_(d_n)(C)`, with the original `d_n`: page 2. Theorem B says only "some subalgebras", but "internal" is defined with "unital *-subalgebras", so the draft's reading is right.
- The ultrafilter is any nonprincipal one on N and the `d_n` are any positive integers (Section 2.1). This is the generality of the target.
- "The source says the same after Theorem B, citing Bekka--de la Harpe--Valette": correct, page 2, reference [4]. I did not open that book; the argument below does not need it.

**Our own step, checked in full.** Let `u_j = pi(g_j)` for the generating set `S = {g_1, ..., g_h}` of H, and let H act on `L^2(M)` by conjugation.
1. The action is a unitary representation, because conjugation preserves the trace. H is discrete, so there is no continuity condition. `L^2(M)` may be nonseparable; this is harmless, since each vector lies in a separable invariant subspace.
2. Invariant vectors. The draft's argument through affiliated operators is standard and right. A second argument that avoids unbounded operators: for x in M, the element of least 2-norm in the 2-closed convex hull of `{pi(g) x pi(g)*}` is Px. That hull lies in an operator-norm ball of M, which is 2-norm closed, so Px is in M, is invariant, and lies in C. So P maps M into C and fixes C. Since M is dense in `L^2(M)`, the invariant vectors are the 2-norm closure of C, which is `L^2(C)`.
3. Hence P restricted to M is the trace-preserving conditional expectation `E_C`.
4. Property (T) for the finite generating set S gives `eps > 0` with `sum_j |u_j y u_j* - y|_2^2 >= eps^2 |y|_2^2` for y orthogonal to the invariant vectors. Put `y = x - Px`. This is the displayed inequality with `c = eps^2`.
5. `|u_j x u_j* - x|_2 = |[u_j, x]|_2`, because `u_j` is unitary. S need not be symmetric.
6. Size of kappa. Dividing by 4h gives (1.1) with constant `c/(4h)`, and the inequality stays true for a smaller constant. So `kappa = min(c/(4h), 1/2)`, as the draft now says, is right and lies in (0,1). If `M = C`, both sides are 0.
7. The commutant of `{u_1, ..., u_h}` is the commutant of `pi(H)`, because S generates H.

So Theorem B applies. No injectivity or trace condition on pi is used, as the target requires.

**Points of the first reading.** Fixed: the generators are now `g_1..g_h`, the factor is written `1/(4h)`, kappa is given explicitly, and the machine origin of the proof is stated and agrees with page 3 of the source. The id still contains "published". An id is an address, and the body says "Preprint, not refereed", so I do not object.

**"How far I read" and independence.** Both statements are fair. The source says "The proofs presented here are based on [19]", where [19] is Liu's manuscript. The draft rightly does not present this as a fully independent confirmation.

**Weakest point.** Sections 2 to 5 of the source, which prove Theorem B. Neither the draft nor this review checked them.
