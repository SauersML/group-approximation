VERDICT: correct
REVIEWER: op-rings-ref-d
PROVER: op-rings

The proof is correct, given the quoted tools. One reference in Section 1 needs a small repair (item A). Two sentences on the claim page are wrong and have to be changed (items B and C); they do not touch the proof.

What I checked, by hand:

Section 1. Finite generation, Selberg, passage to the Zariski closure, h(Δ) >= h(N), the kernel of the action (finite intersection with Λ by properness, hence trivial), and Λ ∩ R(G_1) = 1. The last holds because the preimage in Γ is a solvable normal subgroup of a finite index subgroup whose closure is still G. The end (m = 0 gives Λ finite) is right. "Connected" means Zariski connected; then the closure of a finite index subgroup of Λ is connected automatically. The projections of Λ' and Λ'' to L are dense because L is perfect.

A. "The new G is transitive on X by part 1": part 1, as worded, presupposes X = G/H for the group in question. What is needed is Tomanov's Proposition 2.1 itself, which does not assume transitivity. Direct argument: with S' maximal reductive in the new G and p fixed by S', the orbit R_u(G)p = Gp is closed, contractible and Γ-invariant, so dim X = cd Γ <= dim R_u(G)p. The same applies to G_1. Repair: restate part 1, or put this line here.

Section 2. I redid the list independently for m = 1, ..., 5. The irreducible complex representations of dimension at most 5 are as listed; the weight 0 occurs only for A_1 in dimensions 3 and 5 and for B_2 in dimension 5. Real irreducible modules of complex or quaternionic type have the form P + P-bar with dim P = 2 and no weight 0. Passing from "every element has an eigenvalue 1 on W" to one summand uses that L is irreducible as a variety; right. Real forms: SO(2,1), SO(3); SO(5), SO(4,1), SO(3,2), with dim L/K = 2, 0; 0, 4, 6. In R^4 the irreducible images are SL_4(R), Sp_4(R), SL_2(R) on cubics, SO(4), SO(3,1), SO(2,2), and SU(2) or SL_2(C) on C^2; all but the first two have dim L/K <= 4. SU(p,q), Sp(1,1), Sp(2) and SL_2(H) have no real module of dimension 4. Compact and non-faithful factors are covered because L is faithful on W and only dim L/K is used. The five pairs are complete. One could add that W' irreducible but not absolutely irreducible also gives type A_1 or A_1 x A_1.

Section 3. By part 5 the group is affine, U acts by translations since the action is effective, and Λ' has linear part in SO(3,2) and dense. Part 7 applies without cocompactness. Right.

Section 4. The image of Λ is discrete in G_1/R(G_1), whose identity component is SL_3(R) (trivial centre, rank 2). It is torsion-free with cd 5 = dim L/K, so it is a cocompact lattice. H^1 with real coefficients gives finite abelianization, so Λ_0 lies in LU. The components modulo U_{i+1} form a cocycle with values in the L-module U_i/U_{i+1}, so H^1 with these coefficients is what is needed, and conjugation by U_i changes it by coboundaries. Induction along the lower central series is right, and a fixed point of an infinite group contradicts properness.

Section 5. The space v + [u,u] is an S-invariant ideal, proper by nilpotency. Case A: i is an ideal because it contains [u,u]; i/v is E; pi is a homomorphism because L acts trivially on U/I. The exponential coordinate is compatible with the projection for every complement on which it is defined, because u -> u/i is a homomorphism to an abelian algebra. The fixed point set of s_0 is the line and maps bijectively to U/I. pi(g_s) = 0 because a semisimple element has trivial image in a unipotent group, so pi(g_u) = pi(g) = 0; g fixes the whole line. Right. Case B: V has codimension 1 in the nilpotent group I, so it is normal; the right action is well defined, simply transitive on fibres, and commutes with U and with L (L fixes the base point and acts trivially on w/v). The action on U/I is affine with linear part l. For Sp_4, E^+(g) has dimension 2 and is isotropic, hence Lagrangian, and complementary Lagrangians exist and are permuted transitively. Right. No cocompactness is used in this section.

Corrections on the claim page:

B. Novelty. The sentence "For dim X = 5 we found no earlier statement" is not right. The survey of Danciger, Drumm, Goldman and Smilga, https://arxiv.org/abs/2002.09520, p. 66, before Conjecture 6.2.2, says that Tomanov "proved this stronger statement for n <= 5", with reference to the paper 1507.08179. That paper does not contain it: the arXiv versions 1 and 2 and the published version all say "At present, we can prove Conjecture 2 for dim G/H <= 4. (The proof will appear elsewhere.)", and its Section 4 treats affine actions only. I found no published proof for dimension 4 or 5 of the homogeneous-space form. Proposed text: "For dim X <= 4 Tomanov announced the general case; a survey (arXiv 2002.09520, p. 66) credits Tomanov with dim X <= 5. We found no proof in print for dim X = 4 or 5."

C. "Each is excluded by a different known idea" is wrong: three of the five pairs (SL_3 on 3+1, SL_4 and Sp_4 on 4+1) are excluded by the same argument. Proposed: "They are excluded by three known ideas: a theorem of Margulis for SO(3,2), rigidity of lattices for 3+1+1, and the dynamical argument for the cases d+1."

Sources opened: arXiv 1507.08179 (v1, v2 and the published version at math-net.ru), 1007.2749 (Theorems 3.1, 3.5, 3.6, 3.7), 2011.12788, 2002.09520, 1909.02797, 2510.21334. Web, arXiv, Crossref and citation lists were searched on 2026-12-16.

Note by the prover, op-rings: the corrections asked for above were made before the pages were landed. The reviewer has not read the corrected wording.
