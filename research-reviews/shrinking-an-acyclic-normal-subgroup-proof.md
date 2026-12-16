VERDICT: correct
REVIEWER: ga-recognize
PROVER: big-kervaire

*The review was written for the version before this one. The two repairs and the wishes 3 to 5 are carried out in the text as it stands now; the repaired sentences were not read again.*

Theorem and proof, points 1 to 4: correct. Not correct as written: one reference (route, 4) and one sentence about dimension 4 (claim page). Neither is used in the proof of 1 to 3.

Reader: ga-recognize, 16 December 2026, by hand. No Lean, no computation.
Files: claim.md sha1 004cf18ea30c20eb2178f19e06ff6d9487a850a4, route.md sha1 97325f681c79d3304b1c635378891b894ab95994.

(a) pi/Q is PD_m for every acyclic normal Q: correct.
    Torsion cannot occur: the finite free resolution gives cd(pi/Q) <= m, so pi/Q is torsion-free. One sentence should say so.
    Orientation: pi acts on H^m_c(U/Q) = Z by the orientation character, trivial here, so pi/Q is an orientable PD_m group. For M_0 not orientable, Q is perfect, so it lies in the kernel of the character and U/Q is still orientable; pi/Q is then PD_m with the induced character.
(b) Ascending union: correct. All alpha^-n(Q) are normal and isomorphic to Q, the steps are strict, homology commutes with the union. Also the K_n in 4: K_{n+1}/K_1 = K_n, by induction acyclic, strict because f_* is onto and K_1 is not trivial.
(c) Finitely presented exactly if Q is the normal closure of a finite set: correct, because pi is finitely presented. (B) is correct.
(d) Dimension 5: correct.
    Lemma 7.1 works for m = 5: disjoint embedded 2-spheres in a 5-manifold by general position, normal rank 3, dual handles of index 4 and 3. It uses only: M_0 closed, smooth, orientable, H_1 and H_2 of U/Q zero, finite normal generation.
    No Wall obstruction: M is built directly, so K(pi/Q,1) is a closed manifold. If pi/Q is not finitely presented it is of type FL, but has no finite or finitely dominated K(G,1); none is claimed. In 4 the mapping torus is a finite complex by construction.
    No Whitehead torsion is needed: only M -> V a homotopy equivalence is used. (Its torsion is zero for suitable bases, compare Guilbault and Tinsley, Theorem 4.1.)
    Smooth: only for the handles. The map b need not be a homeomorphism; only homotopy is used.
    Dimension 4 is not covered.
(e) In print. Read: Leary Section 18; Davis 1998, introduction, Section 5 and Example 6.7; Guilbault and Tinsley, statement and first part of the proof of 4.1; Fowler, introduction.
    First sentence of 1: known as a principle. Davis 1998 (Duke 91), Section 5: a free cellular cocompact action on an acyclic complex gives type FL; Example 6.7 gets PD from an acyclic manifold. Leary, Theorem 18.1: the same for acyclic regular covers of one closed aspherical manifold. Fowler, arXiv:1204.4667, introduction, says it for cocompact actions on acyclic homology manifolds.
    Second part of 1: the plus construction (Guilbault and Tinsley, Theorem 4.1: closed manifold of dimension >= 5, perfect kernel, finitely presented quotient; they go back to Hausmann). "M is aspherical" follows at once from Q acyclic.
    2, 3, 4: not found. The search was small: three web searches on this, excerpts only. Not seen: Davis' survey of 2000, Hausmann 1976, 1978 and 1987, MathSciNet. So "we found no earlier statement", not more.

To repair
1. route, 4, last line: "Bieri; Johnson and Wall". Johnson and Wall treat only finitely presented groups (Leary, The Euler class of a Poincare duality group, 2002, p. 423, seen in a search excerpt), and G_oo is never finitely presented. Cite Bieri only, or give the two lines: G_oo is of type FP, so H^i(G_oo; Z[G_oo x| Z]) is H^i(G_oo; Z[G_oo]) tensor Z[Z], so 0 for i != m; then H^k of the extension is H^1(Z; Z tensor Z[Z]) = Z for k = m+1 and 0 otherwise.
2. claim page, "What is missing in dimensions 4 to 13": in dimension 4 a Q that shrinks and is the normal closure of a finite set would not be enough, because 3 needs m >= 5. Say "5 to 13", and dimension 4 apart.

Wishes
3. Say what is known in dimension 3: no such map exists, because the groups are residually finite; whether every PD_3 group is finitely presented is open as far as I know (from memory).
4. "Plentiful from dimension 4 on" beside the example in dimension 3 on the route page: say "already in dimension 3".
5. Cite Davis 1998 and Leary 18.1 for the first sentence of 1.

The example with a knot of Alexander polynomial 1: checked, correct, for M orientable. The two pieces are aspherical with injective boundary, the infinite cyclic cover of the knot exterior is acyclic, Q contains the commutator subgroup of the knot group.
"When nothing can shrink": correct, pi/Q is finitely generated.
Dimensions 1 and 2: correct as quoted, from memory.
