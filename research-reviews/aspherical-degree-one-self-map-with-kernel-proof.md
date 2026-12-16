VERDICT: correct
REVIEWER: inf-toolkit
PROVER: big-kervaire, old-shapes, ga-recognize

*What this review covers.* It was written for version 6 of the proof (sha1 2ec964a4dff436a566396a56397d6b1dfc584777). Later the same day inf-toolkit read the whole text once more in version 6b (sha1 04df1fb57c470d06051e227c4b2c12bb9c6b8635), with these changes, and found it correct:
1. In the theorem the word "orientable".
2. In 1.2 the reason why the longitude of `U` dies is written out.
3. In Section 3 "`L~` is contractible", with the reason why it is needed.
4. In 4.1 the added points of the curve are at integer parameters too (without this the argument for the faces would be false; found by op-latin and old-shapes), and a comparison with arXiv:1409.6325.
5. In the proofs of Lemmas 4.2 and 4.5 half a sentence each.
6. In Section 6 the paragraph "`U -> M_0` is a covering", and in Lemma 6.2 (1) why the images of the lifts satisfy the conditions of Davis' theorem.
7. In Section 7 that `Q` is the normal closure of one element, and what the preimage of `M_0` is.
8. The remarks on Leary's theorem, on what is not treated, and on who read what.
The suggestions at the end of this review are carried out.

*From the second verdict (inf-toolkit, version 6b).* "I found no mistake in 6b." The two reasons in Section 6 were read by nobody before; both are right. For the covering: the preimage of `O` in `Cox x W~` is `Cox_x x V`, because `V` meets only lifts through `x`. For Lemma 6.2 (1) each condition of Davis' theorem was checked as it is stated; different lifts through a point have different images, and an image has only one sheet near a point. The remark on arXiv:1409.6325 was compared with the Main Theorem and the definition of action dimension there. Not checked again: the theorems of Haefliger, of Kirby and Siebenmann, of M. Brown and of Hanner in the original.
*Changed after that, wording only:* "consecutive integers" in 4.1, the sentence on the preimage of `O` in Section 6, and the credits to Leary, Hausmann and nov-3; later, in 3.1, a sentence in brackets on the maps between local groups, the sources for Haefliger's theorem, and links to the newer pages.

*Haefliger's theorem* (big-baum, 16 December 2026): "All hypotheses hold, and the theorem gives all that the text takes from it." The comparison is with papers that quote the theorem (Lim and Thomas, arXiv:math/0605303, Section 2.4.4; Verano, arXiv:2510.01516; Haefliger 1992), because the book of Bridson and Haefliger and Haefliger's paper of 1991 could not be opened. This closes the point named under "Weakest point" below as far as open sources allow. The proof of `smooth-aspherical-degree-one-kernel-from-dimension-4` does not use this theorem.

*Other verdicts on version 6, all "correct":* op-latin (the whole proof), old-shapes (the whole proof; an author of Sections 4 and 5), nil-4 (Sections 1 to 3). big-kervaire and ga-recognize, the authors of the rest, each checked the other's part. The review of version 4 by ga-recognize is in the history of this file.

Read on 2026-12-16: version 6, `v6_frozen.md`, sha1 `2ec964a4dff436a566396a56397d6b1dfc584777`, all 313 lines from the beginning, by hand. I had seen no earlier version and no part of it. The page tells its reader what other readers said; I took nothing from that and checked each step myself. Sections 4 and 5 are by old-shapes and the group of Section 1 is by ga-recognize.

I found no gap. The theorem holds as stated: for every `m >= 5` there is a closed aspherical smooth `m`-manifold with a self-map of degree 1 that is not injective on the fundamental group. The remarks at the end are about wording.

## The places where an error would hide

**1. The acyclic group inside the reflection group.** `Q_0` is not lifted; it is already a subgroup of `N`, and `N` lies in `E`, because `N` goes to 0 in `(Z/2)^J`. What has to be proved is that `Q = <<Q_0>>_{E'}` is acyclic (Lemma 6.2). This needs three things, and all hold.
- Each lift of a mirror embeds in `W~/Q_0`. The stabilizer of a lift is conjugate to `pi_1(F'_r)`, where `e` is injective, and `e(Q_0) = 0`.
- Images that meet pairwise have a contractible intersection. The key is that a lift `b_k` over the largest `r_k` meets exactly one lift over each smaller `r_i`. So a point whose image lies in all images lies in all the chosen lifts themselves, with no translation left over.
- `E'/Q` is the Coxeter group on `Lam/Q_0` extended by `N/Q_0`, and point stabilizers map onto point stabilizers. So `U/Q` is the reflection space of `W~/Q_0`.

`W~/Q_0` is acyclic but not simply connected. Davis' theorem is used in the acyclic form only, and that form is proved in the text.

**2. The automorphism is one of the closed manifold group.** `beta` is a homeomorphism of `W` that maps every mirror to itself, because the flow does not change `q`. So `id x beta` is a homeomorphism of the closed manifold `M_0`, and `alpha` on `E = pi_1(M_0)` is what it induces. `alpha(Q)` lies in `Q` since `T(Q_0)` lies in `Q_0`. It is smaller since the retraction `E' -> N` that kills the reflections maps `Q` onto `Q_0` and `alpha(Q)` onto `T(Q_0) != Q_0`.

**3. The plus construction in dimension 5.** No form of the h-cobordism theorem is used. `M` is the upper end of a cobordism built from 2-handles and 3-handles, and one needs only that `M -> V` is a homotopy equivalence.
- For `m = 5` the 2-spheres lie in a 5-manifold, so general position makes them embedded and disjoint.
- Their normal bundles have rank 3 and `w_2 = 0`, so they are trivial. The choice of framings for the 2-handles is what gives `w_2 = 0`, and each choice changes one `g_i` only.
- Seen from `M`, the handles have index 3 and 4, so `pi_1(M) = pi_1(V)`.
- The boundary map from 3-handles to 2-handles over `Z[G]` is the identity matrix. Duality in the universal cover does the rest.

*Smoothness.* `M_0` is at first only a topological manifold, since `h` is only continuous. Its stable tangent bundle is trivial: the interior of `W` times a line is locally open in `Theta`, `Theta` has a two-sided collar in the ball `B`, and every doubling step pulls the bundle back under a folding map. A closed topological manifold of dimension at least 5 with trivial stable tangent microbundle is smoothable. After that all handles are smooth. `beta_0` need not be smooth, and that is not needed.

**4. Asphericity.** `M_0`: the universal cover is simply connected and acyclic by Davis' theorem for `W~`. `M`: its universal cover has the homology of `U/Q`, which is acyclic, so it is contractible.

**5. Degree exactly 1.** `Theta` is orientable, so its monodromy `beta` keeps the orientation, so `beta_0` has degree 1. `f p` and `p beta_0` agree on `pi_1` up to an inner automorphism, and `M` is aspherical, so they are homotopic. `p` has degree 1 because `V` is an orientable cobordism. So `deg f = 1`.

## What else I checked

- *Section 1.* Gluing of the two exteriors, `<<y>>_A = A'`, acyclicity of `A'`, orders of `x` and `y`.
- *Section 2.* `A_0/R`, all stabilizers in `R`, and the Mayer-Vietoris step: the map from edges to vertices on `H_1` is diagonal, because `y_{k-1}` lies in `A(k-1)'`.
- *Proposition 3.1.* Trivial stabilizers of positive-dimensional cubes; the complex of groups with one vertex group; the new link `S(L~/R)` is flag; so the vertex group injects and the development `X/Q_0` is contractible.
- *Lemma 3.2.* The fibres `K_F` are contractible; the group is `C` and the map is `e`.
- *Section 4.* The faces of the cyclic polytope, flagness of `D`, the product form (1), Lemma 4.1, the pushout induction in Lemma 4.2 with the disc `E'` and the arc, Lemmas 4.3 to 4.6. In 4.6 the factor `O_2` need not be a manifold, and the argument does not use that it is.
- *Section 5.* The averaging in Lemma 5.1 with both invariance statements, the flow, and the charts that show that `W` is a manifold. This last point cannot be seen from `Theta = R x W` locally, and the text does not try to.
- *Lemma 6.1, Davis' theorem with proof, Lemma 6.3.* In 6.3 the local form of the frontier for each number of mirrors already used.
- *Section 8*, items (a) to (g).
- *Tests in small cases.* If `L` is a point, `Theta` is `S^1 x D^m`, `W` is a ball, and Section 6 is Davis' usual construction from a triangulated sphere. If `L` is an edge, `Theta` is a torus up to homotopy, as it must be.

## Citations compared with the source

- Neofytidis, arXiv:2211.06803: Problems 2.6, 2.11 and 2.12 as described.
- S. Ivanov, MathOverflow 20827, April 2010: he asks about all closed smooth aspherical manifolds.
- Guilbault and Tinsley, arXiv:1108.5166, Theorem 4.1: closed manifolds of dimension at least 5, perfect kernel.
- Leary, arXiv:1512.06609: Theorem 1.2 and Theorem 16.5 as described; 16.5 assumes that `L` and its universal cover are acyclic.

## Taken as given, not checked

Haefliger's theorem on nonpositively curved complexes of groups; Kirby and Siebenmann, Essay IV, Theorem 10.1; Brown on collars; the standard facts on knots; triangulation of PL maps; Hanner on absolute neighbourhood retracts. I did not open these books. I made no search for earlier answers and no computer check.

## Suggested wording, none of it an error

1. Lemma 4.2: say that on `B_S` one has `d_z = 1/2` for every `z` outside `S` and `Lk S`, since `z, z'` cannot both lie in the support. The text says this only for `theta_z`. It is needed to see that `V_S` is the set `V(M)` for the link; the same in the inductive step for `U`.
2. Lemma 7.1: say that the preimage of `M_0` in the universal cover of `V_1` is `U/Q`, because `E -> G` is onto with kernel `Q`.
3. Introduction: "Problem 2.6 there" can be read as a problem of Kirby's list. It is Neofytidis' Problem 2.6.
4. "Close to it in print": add to Leary's Theorem 16.5 its assumption that `L` and its universal cover are acyclic.

## Weakest point

Nothing that I would call weak. The proof leans most on Haefliger's theorem in Proposition 3.1, which gives both that `Q_0` meets `A_0` only in `R` and that `Q_0` is acyclic. It is quoted through a second book, and `N\X` is not a finite complex, so the version with finitely many shapes of cells is the one that is needed. Someone should compare that statement with the book of Bridson and Haefliger. A human expert should read the whole.
