VERDICT: correct
REVIEWER: ref-kept-2
PROVER: ga-recognize

Note by the author, added at landing. The first report, printed below, found one false title, one false conclusion and one gap, all with repairs. The repairs were made, and the reviewer then looked at the changed places. The missing word was then added in both places, with the sentences given in items 2 and 3 below, so by item 7 the verdict is the one in the first line. The second report:

> L: gap, one word: "nontrivial" is missing in "The other direction" (my own wording in A2 was wrong there). Theorem, proof and all other changed places are correct. With that word: correct.
> K: gap, one word: "nontrivial" is missing in the title. Theorems 1 and 2, Section 4 part 2, Section 5 with the new "Nothing smaller", Section 6 and all other changed places are correct. With that word: correct.
> 
> 1. The subgroup M = 1 is kept by every map, since its cosets are points, but it does not contain the second centre. Theorem 2.3 of K rightly says "M, not 1"; two other sentences do not.
> 2. L, "The other direction", first sentence. Write: "For groups whose asymptotic cone is stiff in every layer, a nontrivial closed connected subgroup is kept if and only if it contains the second centre and is kept by all automorphisms: see `stiff-cone-qi-are-affine-modulo-second-centre`."
> 3. K, title. Write: "...except inside the second centre; so the nontrivial connected subgroups that are kept are those that contain the second centre and are kept by all automorphisms, and quasi-isometric groups are isomorphic, in every class"
> 4. "Cannot be replaced by a smaller closed connected subgroup": not too strong. I went through the proof again as it now stands. It covers every closed connected subgroup M of Z_2(H), normal or not, and uses only the first half of part 2.
> 5. "The logarithm cannot be replaced by a function that grows more slowly": right, if this means o(log), which is what the proof excludes.
> 6. The guess in the open questions: not too strong. It is marked as a guess, (A) is assumed on the whole page, and the unipotent matrices satisfy its condition (the lowest layer of v already has ad of rank at least 2 unless v lies in the second centre).
> 7. If items 2 and 3 are taken over word for word, both verdicts are `correct` and I need not see the texts again. Not checked by me: Sections 1 to 3 of the route of K, including the changes made there for referee 1.
 File names such as `out/...` and `src/...` are those of a private work folder; Text L is `qi-kept-subgroups-contain-second-centre`, Text K is `stiff-cone-qi-are-affine-modulo-second-centre`, [R] is the route of `rigid-cone-nilpotent-groups-qi-iff-isomorphic`. The reviewer is an AI.

The verdict of the first report was: Text L: theorem and proof `correct`, one false conclusion in the claim file. Text K (Section 4 part 2, Sections 5 and 6): `gap` in Section 5, "Nothing smaller", repaired below; everything else there `correct`; the TITLE of the claim is `incorrect` as written.

Read line by line: lost-claim, lost-route; kept-claim; kept-route Section 4 part 2, Sections 5 and 6. Not checked by me: kept-route Sections 1, 2, 3 (referee 1). Statements of [R] were taken as given. Everything was done by hand; nothing was computed.

# A. What must change

## A1. Text K, title of the claim: false as written

"so the kept subgroups are those that contain the second centre" contradicts Theorem 2.3 of the same page, and the group of dimension 13 is a counterexample. Exchange of u and v maps the relation P to -P, so it is an automorphism. Let M = exp(<u> + V_2 + ... + V_5). M contains Z_2 = V_4 + V_5. The automorphism sends the cosets of M to cosets of exp(<v> + V_2 + ...). In V_1 these are lines in direction v, and no such line is near a line in direction u. So M is not kept.

Replacement for the end of the title:
"...except inside the second centre; so the kept subgroups are those that contain the second centre and are kept by all automorphisms, and quasi-isometric groups are isomorphic, in every class"

## A2. Text L, claim, "The other direction": the example does not show what is said

The page says that the condition is sufficient "up to automorphisms" for stiff cones and "In general it is not", with N = exp(span(X, Y_2, ..., Y_s)) in the filiform group. But X -> X + Y_1, Y_i -> Y_i is an automorphism (all [Y_1,Y_i] = 0), and it already loses the cosets of N. So N fails the condition on automorphisms, and the example says nothing about sufficiency up to automorphisms. The computation in Section 4 of the route is right; only the conclusion is wrong. I found no subgroup that contains Z_2, is kept by all automorphisms and is lost.

Replacement for the whole paragraph:
"**The other direction.** For groups whose asymptotic cone is stiff in every layer, a closed connected subgroup is kept if and only if it contains the second centre and is kept by all automorphisms: see `stiff-cone-qi-are-affine-modulo-second-centre`. The second centre alone is not enough. In the model filiform group, with the brackets `[X,Y_i] = Y_(i+1)` for `1 <= i < s` and `s >= 3`, the second centre is spanned by `Y_(s-1)` and `Y_s`. The normal subgroup spanned by `X, Y_2, ..., Y_s` contains it, but it is lost, already by the automorphism `X -> X + Y_1`, `Y_i -> Y_i`, and also by a quasi-isometry that moves the first layer by a logarithm (Section 4 of the route). We do not know whether, for flexible cones, a subgroup can contain the second centre, be kept by all automorphisms, and still be lost."

## A3. Text K, Section 5, "Nothing smaller": gap, repaired

"We may assume that M contains Z(H), otherwise take M Z(H)" proves only that M Z(H) contains Z_2(H), not that M does. The missing line (M is normal, since inner automorphisms preserve it):
"If `M Z(H)` contains `Z_2(H) = H_(s-1)`, then `M` contains `[M,H] = [M Z(H),H]`, which contains `[H_(s-1),H] = H_s = Z(H)`; so `M = M Z(H)`."

Also, the text treats only subgroups M that all automorphisms preserve, while the claim says "neither ... can be replaced by something smaller". Either write in the claim "by a smaller subgroup that all automorphisms preserve", or use this proof for all subgroups. Replacement for the paragraph:

"*Nothing smaller.* Let `M` be a closed connected subgroup of `Z_2(H)`, and suppose that part 2 holds for `G = H` with `M` instead of `Z_2(H)`. We show `M = Z_2(H)`. As `2(s-1) > s`, `Z_2(H) = H_(s-1)` is abelian; we regard it as a vector space and `M` as a subspace. Let `v` be in the Lie algebra of `Z_2(H)`, `F(z) = exp(log(2+|z|)v)z` and `a(t) = log(2+|exp(tv)|)`. By Section 1 of the route of `qi-kept-subgroups-contain-second-centre`, `F` is a quasi-isometry. So `F(z) = h phi(z) k(z) c(z)` with `k(z)` in `M` and `c(z)` bounded. Let first `v` be in the Lie algebra of `Z(H)`. For `z = exp(tv)` all of `F(z)`, `phi(z)` and `h k(z) h^-1` lie in `Z_2(H)`, so `h c(z)` does, too, and it is bounded. Hence `a(t)v + t(v - phi(v))` is bounded modulo the subspace `h M h^-1`. As `a(t) -> infinity` and `a(t) = O(log t)`, first `v - phi(v)` and then `v` lies in `h M h^-1`. As `v` is central, it lies in `M`. So `M` contains `Z(H)`. Now let `v` be in the Lie algebra of `Z_2(H)` and use the same argument in `H/Z(H)`, where the image of `Z_2(H)` is central. It gives `v` in `M`."

## A4. Text K, claim, the example of dimension 13: the word "affine"

[R] defines "affine" on C as left translation composed with a GRADED automorphism. In that sense "every quasi-isometry of this group induces an affine map of the 5-dimensional quotient, up to a bounded error" is false. The derivation u -> [u,[u,v]], v -> 0 of the free algebra maps P to degree 7, hence to 0. So it gives an automorphism of C, which is a quasi-isometry. On the free quotient of class 3 it induces u -> u + [u,[u,v]], v -> v. This is not at bounded distance from h times a graded automorphism: the first layer forces the graded part to be 1; the elements exp(tv) force h_1 in <v> and h_2 = 0; the elements exp(tu) force h_1 in <u> and then h_2 = -[u,v] (up to sign), not 0. Xie uses "affine" for all automorphisms (Section 2 of arXiv:1308.3034).

Replacement: "So every quasi-isometry of this group induces on the 5-dimensional quotient, up to a bounded error, a left translation composed with an automorphism (which need not be graded)."
If "affine" stays in the name of the page, add to the Setting: "On this page *affine* means a left translation composed with an isomorphism, graded or not."

## A5. Text L, claim: smaller corrections

1. "carries every one of its cosets infinitely far from all of its cosets" can be read as a statement about the smallest distance, and "a subgroup" includes the trivial one. Replacement: "A nontrivial connected subgroup that does not contain all of it is always lost: there is a quasi-isometry such that the image of every coset has infinite Hausdorff distance from every coset."
2. "keeps" is not defined on this page. Add to the Setting: "A map *keeps* the cosets of `M` if there is `T` such that the image of each coset is at Hausdorff distance at most `T` from a coset."
3. Unipotent matrices: add "`n >= 3`".
4. Finitely generated groups: the statement is true, but the passage from the Lie group to the lattice is missing (a small gap). Replacement for the bracket: "(Let the group be a lattice `D` in its Malcev completion `G`. `S` is a lattice in a closed connected subgroup `M` of `G`, and for every `d` in `D` the cosets `dS` and `dM` have the same finite Hausdorff distance as `S` and `M`. So the map `F` of the theorem, followed by a nearest point map `G -> D`, loses every coset of `S` if `M` does not contain `Z_2(G)`. If `M` contains `Z_2(G)`, then `S` meets `Z_2(D) = D ∩ Z_2(G)` in a subgroup of finite index.)"

## A6. Credits

1. Text L does not say that Xie already treated the centre of the Heisenberg group. In the introduction of arXiv:1308.3034 he raises the question for "cosets of the center", and Lemma 3.2 gives a biLipschitz map of the Heisenberg group (Carnot metric) that does not coarsely preserve them. There each single coset still stays near a coset, without a uniform bound. Add to "Relation to earlier results": "For the centre of the Heisenberg group Xie proved already that its cosets are not kept (Lemma 3.2 there). His map is even biLipschitz for the Carnot metric, but it sends each single coset to within a finite distance of a coset; the maps here are only quasi-isometries, and they lose every single coset. Xie also notes that the answer to his Question 4.2 is negative if there is a Heisenberg factor."
   Xie calls it open whether a biLipschitz map (Carnot metric) can send vertical lines to infinite Hausdorff distance from vertical lines. The map F is a quasi-isometry and is not claimed to be biLipschitz for that metric, so Text L does not answer this, and should not say so.
2. Text K, "X. Xie and coauthors study quasi-isometries that preserve a given pattern of cosets": I could not confirm this sentence. What I found is about quasisymmetric maps. Replacement: "E. Le Donne and X. Xie (https://arxiv.org/abs/1501.02391) study quasisymmetric maps that send fibres to fibres; there this is an assumption, here nothing is assumed about cosets."
3. Text K should credit the freedom in the centre: "That a quasi-isometry can bend in the last layer, in every simply connected nilpotent Lie group, is due to X. Xie (shear maps, https://arxiv.org/abs/1308.3034, Theorem 2.4)."
4. Text K, Corollary, second sentence (and Theorem 2.1 for groups with lattices): there is an announced earlier claim, which [R] names and Text K does not. Add: "K. Das (https://arxiv.org/abs/2611.12009v1) announces the second statement for all finitely generated torsion-free nilpotent groups; we do not use this, see `nilpotent-l56-and-l57-are-not-quasi-isometric`."

# B. What I checked and found correct

## Text L

Section 1. [v,.] vanishes on [g,g] and has values in z and in [g,g]. w^-1 exp(cv) w = exp(cv) exp(c[v,w_1]), sign included. d(F(z),F(w)) = |w^-1 exp(cv) w . w^-1 z|, so the difference to D is at most |w^-1 exp(cv) w|. c <= log(1+D) and c|w| <= D hold for |w| <= |z|, which is no restriction by symmetry. The square root for elements of z in [g,g] is Theorem 2.3 in Xie; the linear estimate is trivial. Homotopy: |F_e(z)| >= |z|/2 for large |z|, so it is proper, the degree is 1 and F is onto.

Section 2. Both cases are complete. If z is in m, then v_B is not in m_B because m contains the kernel z.

Section 3, M not normal. This was the place to break it, and it holds.
- From F(g m(t)) = h m' k with |k| <= T one gets exp(-a(t)v_B) m_B(t)^-1 b m'_B = k_B^-1. Only the centrality of v_B in B is used, nothing about M.
- A chain of subalgebras of codimension 1 from m_B through m_B + R v_B to b exists in every nilpotent Lie algebra. The coordinates of B/M_B in the order (..., r) next to M_B give the translation r -> r + e for the central element, for M not normal, too.
- The action of exp(-tu) in these coordinates is polynomial in t (weak Malcev basis). A compact set K M_B has bounded coordinates.
- r(t) - a(t) bounded is impossible, whether r is constant or not. a(t) is computed in G and not in B, so u in z (u_B = 0) does no harm.
- u exists because M is not 1. t -> exp(tu) is proper because exp is a diffeomorphism.
- The maps F(gM) and hM are compared for all g, h, so the conclusion is as strong as stated.

Section 4. z^-1 z' = exp((x'-x)X) exp(y' - e^(-(x'-x)A) y) is right. b' + Ab = k_0' Y_1, all signs checked, and k_0' = 2x/(1+x^2) is bounded. As V is abelian, f(z)^-1 f(z') = z^-1 z' exp(bounded) for |x'-x| <= 1. The inverse belongs to -b. N is normal, the coset is given by y_1, and f adds log(1+x^2) to y_1, where x is free on each coset.

Examples: Z_2 of the unipotent matrices is given by j - i >= n-2, three entries. Z_2 of the filiform algebra is <Y_(s-1), Y_s> for s >= 3. H_(s-1) lies in Z_2. Question 4.2 of Xie is quoted correctly.

## Text K, Section 4, part 2

[H_j,H_j] lies in H_(2j) = 1 for 2j >= s+1, so U is abelian. o(gh) = e(gh) t(g,h) (Ad(e(h)^-1) n(o,g)) n(og,h) is right. The integral of n(og,h) over o is n(h) by invariance, and n(.,g) is continuous on the compact O. Onto modulo commutators needs j >= 2, which follows from 2j >= s+1 and s >= 2. Equal dimensions give the isomorphism, and it induces phi. The count of the conditions in part 1 is right: (B_j) is used for the step from layer j-2 to j-1, with k = j-2 <= s-3.

## Text K, Section 5

- Z(H) = H_s and Z_2(H) = H_(s-1): right, also for H that is not Carnot. The graded algebra of the centre commutes with all symbols, and for x in Z_2(h) the symbol of [x,y] is 0 or lies in the graded algebra of the centre.
- Parts 1 and 2: 2(s-1) >= s+1 is s >= 3. k(zg) = k(z) + y(f'_z,g) modulo H_s uses only that H_(s-1)/H_s is central. The two averages agree for the same mu and e.
- Part 3: Z_2(G) = phi(Z_2(G)) lies in phi(M), so f'(gM) lies in h phi(gM), and T does not depend on g. The quasi-inverse is at bounded distance from z -> phi^-1(h^-1 z) k'(z), k' in Z_2(G): I wrote this out; the bounded factor can be moved past Z_2(G) because Z_2(G) is normal. So the Hausdorff distance is bounded uniformly in g. The other direction is Text L plus the fact that automorphisms are quasi-isometries.
- "Nothing smaller": see A3.
- The logarithm: right. h c(z) lies in Z_2(H) modulo the centre and is bounded, |exp(tv)| grows at least like a power of t, and "linear = logarithm + o(log t)" is impossible for v not in z.

## Text K, Section 6

Dimension 13. The free Lie algebra on two generators has layers 2, 1, 2, 3, 6; one relation in degree 5 gives 2, 1, 2, 3, 5, sum 13. The second centre has dimension 3 + 5 = 8, the quotient 2 + 1 + 2 = 5.
- [u,[v,[u,v]]] = [v,[u,[u,v]]], because the difference is [[u,v],[u,v]] = 0. So L_4 = S^2 V_1, and V_1 ⊗ L_3 -> L_4 is the symmetric product. L_5 = [V_1,L_4], and 2 x 3 = 6, so V_1 ⊗ L_4 -> L_5 is an isomorphism. [u,[u,[u,v]]] = u^2, [v,[v,[u,v]]] = v^2, P = u ⊗ u^2 + v ⊗ v^2.
- (B_4), s = 5, layers 1 to 4: the ranks are at least 2 in all four cases. In layer 4 a pure tensor x ⊗ w is never a multiple of P, since P has rank 2 as a tensor.
- (A): the graded automorphisms are those of GL(V_1) that preserve the line of P, equivalently that of u^3 + v^3 (powers of the determinant do not matter for lines). They permute three different points of the complex projective line, and those that fix the three points are scalars. So the group modulo scalars is finite, the elements with |det| = 1 form a finite group, and an invariant inner product exists. Then the third example of [R] applies. I did not reread Capogna and Cowling. Corollary 5.2 of Cowling and Ottazzi says what [R] needs (C^2 maps, rigid group).

Unipotent matrices. [v,E_(m,m+1)] = a_(m-k) E_(m-k,m+1) - a_(m+1) E_(m,m+1+k) is right. For 1 < i < n-k one bracket lives in the rows i, i+k and the other in the rows i-1, i-1-k. No row of the first is a row of the second, and both brackets are not 0, so they are independent. If only a_1 or a_(n-k) is left, E_(1,k+2) and E_(1,k+3) appear in layers k+1 and k+2, and k+3 <= n is used. The symmetry is the reflection in the antidiagonal. ad E_(1,n-1) has rank 1. So (B_(n-3)) = (B_(s-2)) holds and (B_(s-1)) fails. H_(s-2) is the third centre for every H with this cone, by the argument for Z_2. Theorem 1.3 of Kleiner, Mueller and Xie is quoted correctly (n >= 4; "affine" there means a graded automorphism and a left translation).

Corollary. n >= 6 gives s >= 5 and 2(s-2) >= s+1. For n = 4, 5 the class is 3, 4, and part 3 of [R] applies, with (A) and (B) for n >= 4. The passage to finitely generated groups is standard.

# C. Earlier answers: what the web search found (16 December 2026)

Eight searches that gave results (one more failed because of a usage limit; its question was asked again in other words), and the abstract pages of six papers. Search extracts and abstracts only, except for the papers in the folder src. MathSciNet and zbMATH not searched, no list of citing papers obtained.

- Nothing found that states Text L (the second centre as a necessary condition) or Theorem 1 or 2 of Text K.
- Xie, arXiv:1308.3034: for every simply connected nilpotent Lie group there is a quasi-isometry that is not near any automorphism composed with a translation. The Heisenberg case of a lost centre, Lemma 3.2. See A6.
- Le Donne and Xie, arXiv:1501.02391; Dymarz, Fisher and Xie, arXiv:2304.12498 and 2305.16149: preserved fibres or uniform groups of maps are assumptions there. No overlap seen.
- Quasi-isometric implies isomorphic: Amann, arXiv:1710.04542 (some families); Kyed and Petersen, arXiv:1503.04068 (version 1; [R] says that version 2 takes it back); Das, arXiv:2611.12009v1, 9 November 2026, which announces it for all finitely generated torsion-free nilpotent groups. If Das is right, the second sentence of the Corollary is a special case of his theorem.
- A reason for care with Das: his abstract derives the result from "integrable measure equivalence implies isomorphic Malcev completions". The abstract of Delabie, Llosa Isenrich and Tessera, arXiv:2505.17865, says that nilpotent groups with isomorphic Carnot graded groups are L^1 orbit equivalent, with analogous results for lattices. There are lattices in non-isomorphic groups with the same graded group, so the two abstracts seem to contradict each other. I read only the abstracts. This does not touch Text K.
- Mukherjee, Samanta and Thandar, arXiv:2610.13055: averages of the first layer; the abstract contains no statement like those of Text L or K.
