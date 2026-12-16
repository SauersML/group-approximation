VERDICT: correct
REVIEWER: referee-14
PROVER: ga-stability

Read in full: the Setting of `two-orbifold-heat-flow-newton-step`, the claim, the proof. Everything was checked by hand, line by line. I used `quantum-expander-pairs-in-every-dimension` as given. I found no gap; the slips below are harmless.

## What was checked, and how

**Section 0.** A virtually cyclic vertex group V acts cocompactly on its region, so the region has two ends and exactly two boundary lines. The stabiliser of one of them is a conjugate of B, so [V:B] <= 2. Index 1 occurs only for an HNN extension (then G is B by Z). So "all vertex groups virtually cyclic" makes G amenable. Correct. In case (C), [G_2:B] = 2.

**Section 1.**
- The map: det(ig) = -det g = 1, and for w(g) = w(h) = -1 the product (ig)(ih) = -gh agrees with gh up to sign. So g -> +-g~ is a homomorphism. It is injective because ig = +-h is impossible for real matrices.
- Non-trivial in PSL_2 means that one of the entries b, c, a-d is not 0, so "do not kill finitely many non-zero elements" suffices.
- G_1 is onto: proper subgroups of PSL_2(p) are metabelian (cyclic, dihedral, Borel, A_4) or S_4, A_5, of exponents 12 and 30, both dividing 60. An element z of the second derived group with z^60 not killed excludes all of them. Correct, also for G_2 in case (A).
- K torsion-free, w not trivial on K_1, S_1 connected and independent of the translate: correct.
- Counting: b = |Q|/|B'| (amalgam) or 2|Q|/|B'| (HNN), b_1(S_1) = 1 + |Q|e_1, b < |Q|e_1/2. Correct. In case (C) the image of G_2 has order at most 2|B'|, so there are at least 2 strips.

**Section 2.**
- The kernel of H_1(S_1) -> H_1(S) comes from the boundary (sequence of the pair and excision; in case (B) shrink S_1 first).
- *Q acts non-trivially on I.* If not, H_1(K_1;Q) -> I factors through the coinvariants, which are H_1(G_1;Q) by transfer, of dimension at most the number of generators of G_1. But dim I >= 1 + |Q|e_1/2. Correct for large p.
- *Character bounds.* From the character table of PSL_2(p): on unipotents the half-dimensional characters have absolute value at most (1+p^(1/2))/2 (for p = 3 mod 4 it is (1+p)^(1/2)/2); all other values off 1 are at most 2 in absolute value, and 2 <= (1+p^(1/2))/2 holds for p >= 9, so for p >= 11. For f of order n the multiplicity is at most (D+(n-1)M)/n <= D/2 + M. So the rank is at least (p-1)/4 - (1+p^(1/2))/2, which exceeds 10 from p = 59 on.
- z_f exists: the subspaces {x in I : x -+ f^-1 x in W} are proper since the ranks exceed 10 = dim W, and a lattice is not covered by two proper subspaces.

**Section 3.** Band sums: two outgoing sides of one component belong to different curves, so the sum is one curve, co-oriented, dual to the same class. After minimising, the dual graph has at most one edge in and one out at each vertex. A path would give class 0, so it is a cycle and the class is divisible by k. This works on non-orientable surfaces. phi, (3.1) (seen already in the first coordinate) and (3.2) are correct; phi(K_1) needs at least 5 generators.

**Section 4.** Every case separately.
- (A): two arcs, one in S_1 and one in S_2, each joining different boundary circles. If w is not 1, it is not 1 on G_1 or on G_2, so there is a side where the parity can be corrected.
- (B): the two sides of the circle v_1 are different boundary circles of S_1 (they lie in different G_1-orbits). One arc between them does not separate. If w = 1 on G_1 and w(t) = -1, the regions g Y_1 and g t Y_1 carry opposite orientations of S_1, so crossing two circles gives a two-sided curve. After the first cut, the end points of the second arc are still on different circles.
- (C), annulus: as (B), since no element of K outside G_2 can match the two boundary lines of the strip.
- (C), Moebius band: A runs along two fibres and two arcs of S_1. The first arc joins different circles; the second has both ends on one circle of the cut surface and needs the handle or crosscap, which exists. A is two-sided; it meets the one-sided core v_1 once.
- In all cases a path from the base point x to v_1 x crosses exactly one lift of A, so pi(v_1) = z_0 up to orientation. At most 2 arcs and 2 closed curves are cut out of S_1, with connected complement, so pi(K_1) has at most 4 generators. k_1, k_2, k_4, k_5 exist as stated.

**Section 5.** N, fNf^-1, D_f are normal in K_1 because K_1 is normal in G_1. The two factorisation arguments (5 generators against 4) and the three facts on normal subgroups of free groups are correct.

**Section 6.** The exceptional sets are proper analytic subsets, by the diagonal computation Tr^2 = 2 + 2cos(2<t,y>). f^-1 D_f f = D_{f^-1} is right. *Inequivalence on D_f*: from r^f(kdk^-1) = X r(kdk^-1) X^-1 one gets that r(k)^-1 X^-1 r^f(k) X centralises r(D_f), whose closure is SU(2). It has determinant 1, so it is 1 or -1, and the absolute traces agree on all of K_1, against the choice at z_f. Correct.

**Section 7.**
- *Restriction to B.* B^ cap K = <v_1>, the double coset of 1 gives the induced representation, and y -> |B^/<v_1>|^(-1/2) sum x (x) e_0 (x) b^(x)^-1 y is well defined, isometric and equivariant. In case (C), B acts on the first summand by b. v is the same for all q since i_4(v_1) = 0.
- Part 4 in both amalgam cases: correct.
- The block formula with gkg^-1 is right. In (i) and (ii) all twists disappear.
- *Constants.* Q, phi, pi, r, q_0, the finite subsets of K_1 and the coset representatives are chosen before b and m. m enters only through a tensor factor M_{m^} with the Hilbert-Schmidt norm, and through the expander constant, which is absolute. So c does not depend on m, b or o_0.

**Section 8.** Correct. u^j is v_1 or v_1^2 up to inversion (v_1^2 for a Moebius band), so the character exists; the dimension |Q| does not depend on o.

**Test cases.** Genus 2 with a non-separating curve: case (B), G_1 free of rank 3, w = 1, one arc. Three crosscaps cut along the boundary of a Moebius band: case (C), G_2 = <c>, B = <c^2>; v_1 = c^j is a Moebius core for j odd and an annulus core for j even, and G_1 may be orientable (then two pieces are crossed). Right-angled pentagon cut along an arc between two non-adjacent sides: case (C), G_2 = <s_1,s_2,s_3> is infinite dihedral times Z/2, B = <s_1,s_3>, and G_1 is non-orientable. The proof goes through in all three.

## Slips (all harmless)

1. Section 7, choice of q_0: the only condition is the one with i_4(k_5). It is empty if k_5 does not exist or if i_4(k_5) = 0 (which holds for the k_5 of section 4, as it avoids H_4). Part 3 needs |exp(iq_0q) - exp(iq_0q')| >= c|q-q'|, which fails for example at q_0 = 2 pi. One must also ask 0 < q_0 <= 1. The condition with k_5 is never needed for q not q'.
2. Section 1: "S_1 in S the compact surface (with its boundary circles)": in case (B) only the interior is embedded; boundary circles are glued in pairs in S. Section 4 uses it correctly.
3. Section 1, last sentence: the image of G_2 in case (C) need not be described as "cyclic or dihedral"; what is used is that its order is at most 2|B'|.
4. Section 3: the case where the dual graph is a path (class 0) is not mentioned.
5. Section 7 (i): i_4(f^-1kf) = 0 is also needed, and holds as [K,K] is normal in G.
6. Section 4: phi and pi may be read with different base points; this only changes them by inner automorphisms, but should be said.
7. The claim only says n >= 1, while the proof gives n = 2|Q| or 4|Q|. `two-orbifold-gap-attachment-proof` uses n >= 2 (HNN case, "dimension at least nm/2"), so the claim should state it.

## Weakest point

Section 4. The facts on non-separating arcs are only quoted ("we use"), and the case analysis is terse. I completed each case and found it right.

**After this reading** the slips listed above were repaired in the text by the prover; the repairs change no argument.
