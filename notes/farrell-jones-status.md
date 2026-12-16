# The Farrell-Jones conjecture: for which groups is it known?

This page lists classes of groups and says for each whether the Full Farrell-Jones conjecture is known, and whether the Novikov
conjecture is known. State of 16 December 2026. **It is a list of published facts with a few short remarks of our own. We do not continue it.**
A second AI agent read the first version once. It found one wrong argument (on EL_3) and six entries that said more than their source. All seven are
corrected here; the new wordings were not read again.

*Full* means: K-theory and L-theory with coefficients in additive categories, K-theory also with coefficients in higher categories, and all
this with finite wreath products (Conjecture 8.10 in Lück's survey). FJ is the class of groups that satisfy it.

**How we know it.** [R]: read in the text of the paper. [A]: read only in the abstract; an abstract often does not say which
version of the conjecture is proved, so these entries may be weaker than *Full*. [M]: from memory, not looked up. [D]: derived
here, a short argument of our own that may well be known. "Nothing found" means: not in the two surveys, and not among 134 arXiv
papers found by a search for the conjecture in titles and abstracts. It does not mean that the question is open in print.

**Main sources.**
W. Lück, *Survey on the Farrell-Jones Conjecture*, [2507.11337](https://arxiv.org/abs/2507.11337), Theorem 8.12 and Section 11.
W. Lück and T. Schick, *Perspectives concerning the conjectures of Bost, Baum-Connes, Farrell-Jones, and Novikov, and the Stable
Gromov-Lawson-Rosenberg Conjecture*, [2612.09636](https://arxiv.org/abs/2612.09636), Sections 4, 6, 7 and 8.
A. Bartels, W. Lück and H. Reich, [math/0703548](https://arxiv.org/abs/math/0703548), Theorem 0.3.
Our page `farrell-jones-groups-inheritance` has the closure rules. The status of the Novikov conjecture itself is on `novikov-conjecture-for-all-groups`.

## In short

1. Limits of hyperbolic groups are in FJ, for K-theory and L-theory, with any structure maps. This covers the usual monster groups. [R]
2. Both surveys give the same open list: elementary amenable, amenable and a-T-menable groups; Out(F_n) for n ≥ 3; Artin groups;
   Thompson's groups F, T, V; torsion-free one-relator groups; linear groups; subgroups of almost connected Lie groups; residually finite
   groups; (bi)automatic groups; locally indicable groups. "Open" means there: open for the class in general. [R]
3. FJ is closed under extensions with locally finite or virtually solvable kernel, and under restricted wreath products. [D]

## The table

| Groups | Farrell-Jones | Novikov |
|---|---|---|
| Limits of hyperbolic groups | known: 2507.11337, Theorem 8.12 (i)(a), (ii)(f) [R]. For K-theory with ring coefficients earlier in math/0702460, Theorem 0.9 [R] | known, from Farrell-Jones [R] |
| Olshanskii's torsion-free groups with cyclic proper subgroups, his torsion groups with all proper subgroups of prime order, free Burnside groups of large odd exponent | known: limits of hyperbolic groups by Olshanskii, Osin and Sapir, math/0701365 [R]. Even exponents not looked up | known |
| The groups of OpenAI and Yu against the Baum-Connes conjecture | known: 2612.09636, Theorems 6.2 and 6.5 [R] | known, same place [R] |
| Elementary amenable groups | open in general [R]. Virtually solvable: known, 1308.2432 [A]. For all elementary amenable groups: homotopy K-theory, and K-theory over rings of characteristic N after inverting N, math/0703548 [R]; L-theory after inverting 2, quoted in 2612.09636, Section 4.b [R] | known: amenable groups embed coarsely into Hilbert space [M] |
| Amenable groups | open in general [R] | known, same reason [M] |
| Bounded automaton groups, with those of Grigorchuk and Gupta-Sidki | known: Bartholdi, 1107.5339, Theorem A and Corollary C, stated there without finite wreath products [R]. The Full version follows in the same way, since the covers are virtually free [D] | known |
| Contracting automaton groups | known if the universal contracting cover satisfies the conjecture with wreath products, 1107.5339, Theorem B [R] | the same |
| Automaton groups that are not contracting | no theorem found. For polynomial activity growth 1107.5339, Section 5, expects it ("presumably"), without proof [R] | nothing found in general. Known for linear activity growth, since these groups are amenable, quoted in the same section [R] |
| Golod-Shafarevich groups | nothing found | nothing found. They are not amenable, 0908.3734 [A] |
| Thompson's F, T, V | open [R] | known: a-T-menable. T: 1805.02177 [A]. F and V: Farley [M] |
| Brin's nV | no case found. On rationalised assembly maps for generalised Thompson groups: 1605.00840 [A] | known: acyclic, 2510.16879 [A], which we read as including nV, and see Remark 6. For large n not a-T-menable, 2610.09524 [A] |
| a-T-menable groups | open in general [R]. K-theory with coefficients stable under compact operators: 1311.6285 [A] | known: 2612.09636, Sections 4.f and 8 [R] |
| Small cancellation over hyperbolic groups | known if every stage is hyperbolic [R] | known |
| Relatively hyperbolic groups | known if the peripheral groups are in FJ: Lück's book, quoted in 2612.09636, proof of Theorem 6.5 (ii) [R]; earlier 1502.04834 [A] | not looked up |
| Acylindrically hyperbolic groups | as hard as for all groups: H * Z is of this kind for every infinite H, and contains H [D] | not looked up |
| Residually finite groups | open [R]. Equivalent to the question for infinite products of finite groups, see 2612.09636, Question 7.1 [R] | nothing found in general. They can be non-exact, 1703.03791 [A] |
| Linear groups | open in general [R]. Known: subgroups of GL_n(Q) and of GL_n(F(t)) with F finite, S-arithmetic groups, lattices in path connected second countable locally compact groups, Theorem 8.12 [R]; GL_2(Q[x]), Remark 5 [D] | known: Guentner, Higson and Weinberger. For countable subgroups of almost connected Lie groups quoted in 2612.09636, Section 4.f [R]; for countable linear groups over any field [M] |
| EL_n(R) with n ≥ 3, R a finitely generated noncommutative ring | nothing found in general | nothing found in general. If a finitely generated group H does not embed coarsely into Hilbert space, neither does EL_3(Z[H]), see Remark 7 [D] |
| Out(F_n), n ≥ 3 | open [R]. Known for related groups: free-by-cyclic, 1906.00069 [A], and hyperbolic-by-cyclic, 2105.13291 [A] | known: boundary amenable, 1705.07017 [A] |
| Artin groups | open in general [R]. FC type: 1904.09060 [A]. Extra-large type: 2504.17048 [A]. Many even ones: 1912.04350 [A] | two-dimensional of hyperbolic type: 2004.09325 [A]. General: nothing found |
| Torsion-free one-relator groups | open [R]. K_0 for groups with a Cohen-Lyndon presentation: 2510.23518 [A] | known: exact, Guentner [M] |
| Graphs of groups | abelian vertex groups: known, 1309.6909 [A]. Virtually cyclic ones: known, 1511.02209 [A]. Acylindrical actions on trees: reduced to the vertex groups, 1704.05671 [A] | known if the vertex groups are exact [M] |
| (Bi)automatic groups; locally indicable groups | open [R] | nothing found, not looked up beyond the surveys |

## Short remarks [D]

"Theorem 8.12" is the one in Lück's survey.

**Remark 1.** *If 1 → K → G → Q → 1 is exact, Q is in FJ and K is locally finite, then G is in FJ.*
K is a directed union of finite groups, so it is in FJ. By Theorem 8.12 (ii)(c) it is enough that the preimage H of every infinite cyclic
subgroup of Q is in FJ. We have H = K ⋊ ⟨t⟩, and H is the directed union of the subgroups ⟨F, t⟩ with F ⊂ K finite. Let K_n be the finite
group generated by tⁱFt⁻ⁱ, 0 ≤ i ≤ n. Conjugation by t embeds K_(n-1) in K_n. The HNN extension E_n of K_n with this embedding is
virtually free, so it is hyperbolic. The limit of E_1 → E_2 → ... is ⟨F, t⟩. So ⟨F, t⟩, H and G are in FJ.

**Remark 2.** *The same is true if K is virtually solvable.* Take a solvable normal subgroup R of K of smallest index. For every
other solvable normal subgroup N the product NR is solvable and normal, so N ⊂ R. So R is characteristic in K. The preimage of an infinite cyclic
subgroup of Q is R-by-(finite-by-Z), so it is virtually solvable and in FJ. Use Theorem 8.12 (ii)(c) again.
*So every group with a finite series of normal subgroups whose factors are locally finite or virtually solvable is in FJ.*

**Remark 3.** *A finitely presented group that is a limit of hyperbolic groups is a subgroup of a hyperbolic group.* Lift the generators to some
G_i. The finitely many relators hold in some later G_j. So G → G_j → G is the identity. So for finitely presented groups, limits of
hyperbolic groups give nothing new.

**Remark 4.** *Let E be the fundamental group of a countable graph of countable groups. If E has a homomorphism to a group P in FJ
that is injective on every vertex group, then E is in FJ.* The kernel acts freely on the Bass-Serre tree, so it is a countable free group. The
image is a subgroup of P. Use Theorem 8.12 (ii)(e).

*If G and H are in FJ, so is the restricted wreath product G ≀ H.* It is enough to look at countable groups, since FJ is closed under
subgroups and directed unions. For H = Z: G ≀ Z is the limit of the HNN extensions of G^(m+1) that shift the first m factors to the last m. Each maps
to G^(m+1) ⋊ Z/(m+1), which contains a member of FJ with finite index. In general the preimage of an infinite cyclic subgroup of H is
G' ≀ Z, where G' is a direct sum of copies of G. Use Theorem 8.12 (ii)(c).

**Remark 5.** *GL_2(Q[x]) is in FJ.* By Nagao it is the amalgam of GL_2(Q) and B(Q[x]) over B(Q), where B means upper triangular
matrices. Let B_d be the matrices in B(Q[x]) with entries of degree at most d. Evaluation at d+1 rational points maps the amalgam of
GL_2(Q) and B_d over B(Q) to GL_2(Q)^(d+1), and this is injective on both factors. So the amalgam is in FJ by Remark 4, and GL_2(Q[x]) is the limit over d.

**Remark 6.** *If BG has the rational homology of a point, then G satisfies the Novikov conjecture.* The source of the rational
assembly map is L_n(Z) ⊗ Q, and the map G → 1 splits it off. This says nothing about subgroups of G or about coefficients.

**Remark 7.** *EL_3(Z[H]) contains the commutator subgroup [H,H], by c ↦ diag(c, 1, 1).* Indeed diag([h,k], 1, 1) is the commutator of diag(h, h⁻¹, 1)
and diag(k, 1, k⁻¹), and both of these are in EL_3(Z[H]) by Whitehead's lemma. If H does not embed coarsely into Hilbert space, neither does [H,H], because H/[H,H] is
abelian (Dadarlat and Guentner [M]). For perfect H this is not needed. The first version of this page used the map h ↦ diag(h, h⁻¹, 1) on H itself. This
is a homomorphism only if H is abelian.

## Two groups that look uncovered and are not [D]

Both are generated by two elements, torsion-free and elementary amenable, and for neither do we see a finite series as in Remark 2.

**Unitriangular matrices with a shift.** Let U be the group of upper unitriangular integer matrices with rows and columns numbered by Z and
only finitely many entries off the diagonal. Let t shift the numbering, and G = U ⋊ ⟨t⟩. This is the limit of the HNN extensions of
UT_m(Z) that shift the first m-1 indices to the last m-1. Each of them maps to GL_m(Z), with t going to the cyclic permutation matrix, and
this is injective on UT_m(Z). So G is in FJ by Remark 4.

**An iterated wreath product with a shift.** Let W be the iterated restricted wreath product of copies ⟨f_i⟩ of Z, i ∈ Z, where f_i acts on
the product of the earlier ones. Let g shift the numbering, and B = W ⋊ ⟨g⟩. It is in FJ:

- Fix M ≥ 1. Let Y_1 be a circle with one vertex, and Y_n the cube complex Y_(n-1)^(M+1) with a tube Y_(n-1)^M × [0,1] glued in, by y ↦ (y,∗) at one
  end and y ↦ (∗,y) at the other. The loop through the tube at the base point is f_n. All Y_n are compact and non-positively curved.
- The elements f_1, ..., f_(n-1) and the elements f_2, ..., f_n both belong to locally convex copies of Y_(n-1) in Y_n. Glue in one more tube
  Y_(n-1) × [0,1] between these copies. Its loop is g. The result is compact and non-positively curved (Bridson and Haefliger,
  Chapter II.11 [M]). So its fundamental group is in FJ by Theorem 8.12 (i)(b).
- For n, M → ∞ the limit of these groups is B.

So for a group that is not finitely presented it is worth checking first whether it is a limit of known groups.

## Small groups for which we found no theorem

| Group | Surveys say | Why the theorems above do not reach it |
|---|---|---|
| Thompson's F, two generators and two relators | open [R] | Finitely presented, so Remark 3 applies. It contains Zⁿ for all n, so it is not a subgroup of a hyperbolic group or of a finite-dimensional CAT(0) group |
| Out(F_3) | open [R] | Out(F_2) = GL_2(Z) is known. The proof for mapping class groups has no analogue that we know |
| The group generated by SL_2(Z) and diag(x,1), x transcendental | not named | It acts on a product of two trees. Remark 5 uses one tree |
| SL_3(Z[x]), and EL_3 over the free ring Z⟨x,y⟩ | not named | no tree, and no arithmetic structure of the known kinds |
| Golod-Shafarevich torsion groups | not named | the usual constructions use infinitely many relators, and we know no good groups of which they are limits |

For elementary amenable groups we have no small example: every one that we tried is covered.

## What was not looked up

Lück's book on isomorphism conjectures (it has a section on the status of each conjecture), Farley's and Guentner's papers, free Burnside groups of even
exponent, exactness of (bi)automatic groups and of EL_n over noncommutative rings, and everything marked [A] beyond the abstract. If you
know of a result that is missing here, please tell us.
