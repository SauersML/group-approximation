VERDICT: correct
REVIEWER: qi-reader-3
PROVER: ga-qi

Date: 16 December 2026

Pages reviewed: `hyperbolic-groups-can-be-forced-by-hyperbolic-groups` (statement) and `hyperbolic-groups-can-be-forced-by-hyperbolic-groups-proof` (proof). Taken as given: `every-fg-group-embeds-in-a-qi-rigid-group`, and the existence of a torsion-free hyperbolic group that is not residually finite.

## Result

I found no wrong step and no gap in Theorem 1, Theorem 2, the equivalence, the corollary or the "no universal group" remark. There are places where a word is missing, and one place where the text suggests more than is proved (the link to Gromov's question in its original form, item 1 of the list below). That one can be closed in a few lines.

## What I checked and how

By hand, line by line, plus reading the cited sources.

**(H).** Compared with Belegradek, Sections 2, 4 and 5. The input (connected complex, nonempty subcomplex, cone on each component), the homeomorphism near the cone point, incompressibility (D1), asphericity (D2) and Theorem 1.1 are all there, for general finite complexes and not only for manifolds. Three small additions of the page are right:
- "`O` is the whole inverse image of `h(O)`": true because `H(P)` is compact and the inverse image of `o` is one point.
- "onto in homology": the source names no coefficients. Integral coefficients are needed here, and they are fine: the relative fundamental classes of the hyperbolized simplices, oriented so that `h` has degree one, form a chain map from the simplicial chains of `P` to the singular chains of `H(P)`, and `h` after it is the identity in homology.
- Injectivity and asphericity: I went through the argument again. The universal cover of `R` with cones attached is CAT(-1); the link of a cone point is a retract of the complement of the cone points, so it is simply connected.

**(O).** The second paper of Belegradek uses exactly this statement with exactly this reference (page 1344, "Corollary 2.41"; page 1342 has the version with linear Dehn functions).

**(C).** Theorem 2 of Kharlampovich and Myasnikov asks that both subgroups are quasi-isometrically embedded and that one is conjugate separated. Infinite cyclic subgroups of hyperbolic groups satisfy the first, malnormal ones the second. Their Corollary 2 is the virtually cyclic case. The last sentence of (C), on maximal cyclic subgroups, is standard (the elementary closure of an element of infinite order is cyclic in the torsion-free case); it is not on the pages I opened.

**(D).** See "torsion" below.

**Lemma 1.** `P` is the suspension of `X`. For `k >= 1` the groups `H_(k+1)(R, dR)` and `H_(k+1)(R', dR')` are `H_(k+1)(H(P))` and `H_(k+1)(P)` by excision, compatibly with `h`. The square with the two boundary maps commutes, the lower boundary map is onto because `R'` is contractible, the right-hand map is an isomorphism, so the upper boundary map is onto. Correct, including `k = 1`.

**Lemma 2.** Naturality of the universal coefficient sequence is used twice and correctly. The splitting of the sequence is not natural, so one filling would not be enough for this argument; the page rightly uses two. The restriction of `c` to `K_1` lies in the image of `Ext(H_1(K_1), A)`, and the map to `Ext(H_1(K), A)` is induced by the zero map. The action on `A` is trivial because the extension is central. Correct.

**Lemma 3.** (a) and (b) are correct, also if some `x_i` is the inverse of another: the sign of the letters `t` separates them. In the repeated gluing, edge groups at `w` are the `M_0`-conjugates of the `<y_i>`, `i < j`. A power of `y_j` that fixes `w` and no edge at `w` fixes only `w`, since fixed sets in trees are connected. The element `y_j^b = g y_j^a g^(-1)` fixes `w` and `gw`, and `b` is not `0`. So `g` lies in the stabilizer `M_0`. This is right for every `j`, including `j = 0`. Only the malnormality on the side of `S'` is used; `<q>` need not be maximal in `Q`, and (C) does not ask for it.

**Section 3.** The consequence of rigidity is quoted correctly, and the properties "torsion-free" and "hyperbolic" can be had together, as the theorem there says. The centralizer `H_1` of `N` has finite index because `Aut(N)` is finite. `H_1'` and `S` lie in the same group `L`, so `S n H_1'` has finite index in `S` and contains the given copy of `M`. `D -> M` is onto, its kernel `N n H_1` is the centre of `N` and is central in `H_1`. Lemma 2 applies. Correct.

**Section 4.** Correct. The sentence about the "group whose image in `G` is finite" covers both readings of (D), edge group finite or image of the edge group finite, provided the first map is onto.

**Section 5, equivalence, corollary.** Correct. In the equivalence, `K` is finitely presented because it is hyperbolic, and subgroups of finite index in `G` are finitely generated and quasi-isometric to `G`.

**Torsion in (D).** Dahmani, page 1, states the theorem of Gromov and Delzant for a word-hyperbolic target without any condition on torsion. His own Theorem 3.3 with an empty family of parabolic subgroups is the same statement (with "the image of the edge group is finite"), and its proof in Section 3 nowhere assumes that the target is torsion-free. I could not open Delzant's own text.

But the question can be avoided completely. In Theorem 2 the group `G` is residually finite and hyperbolic, so it has only finitely many conjugacy classes of finite subgroups, so it has a normal torsion-free subgroup `G_0` of finite index. If `K` has torsion, `G_0` already does the job. If not, apply the rest of the proof to `G_0`. So (D) is needed only for torsion-free targets. I recommend adding this sentence.

## Small cases

- `K = Z`. `X` is a circle, `P` a 2-sphere, `R` a compact orientable surface with one boundary curve and nonabelian free fundamental group; the boundary curve is null-homologous and has infinite order. Agrees with Lemma 1. Theorem 1 is trivially true here: every infinite hyperbolic group will do.
- `K` free. Every nonelementary hyperbolic group will do, residually finite or not. So for free `K` the second line of the equivalence holds without any help from the first. The hypothesis "one-ended" cannot simply be dropped. It can be weakened to "not free": a torsion-free hyperbolic group that is not free has a one-ended free factor (Grushko, Stallings), which is finitely presented, and a class that forces `K` forces this factor. This is the exact range.
- `K` a surface group. A central extension of `K` by `Z/n` need not split, so step 1 is really needed. In `K_1` the fundamental class dies, as it should. Theorem 2 for `G` a surface group: `pi_1(S_g)` lies in `pi_1(S_h)` with finite index only if `h - 1` divides `g - 1`, so covers with `h > g` contain no copy. Agrees. For `G` the group of a closed hyperbolic 3-manifold, Theorem 2 says that surface subgroups of a given genus disappear in some finite cover, which is known (below).

## Real errors

None that touch a proof or a numbered statement.

## Missing words and unclear places

1. *Statement page, title, "In plain words" and "So the two questions are one".* The equivalence is about torsion-free groups on both sides. Gromov's question is about all hyperbolic groups. That a non-residually-finite hyperbolic group with torsion would give a torsion-free one is not proved, and I know no reference. Either write "some *torsion-free* hyperbolic groups" in the title and in the heading, or add the version for all hyperbolic groups, which seems to follow from the same proof: for one-ended torsion-free hyperbolic `K`, some hyperbolic group is not residually finite if and only if there is a hyperbolic `G` (torsion allowed) such that every finitely generated group quasi-isometric to `G` contains `K`. From right to left: Theorem 2 as it stands. From left to right: by Kapovich and Wise, Theorem 1.2, there is a nontrivial hyperbolic `Q` without proper subgroups of finite index; it is infinite, so take for `q` any element of infinite order. In Lemma 3 torsion in `Q` does no harm, because malnormality is checked in `M_0` and on the tree, and (C) needs it on one side only. This is my sketch, not part of the page. Note that for a general `Q` with torsion one must say that `q` has infinite order; this is why Kapovich and Wise are needed.
2. *Statement page, title: "this is possible exactly because".* True for all `K` together, false for single free groups `K`. Better: "for one-ended `K`", or "for `K` not free".
3. *Statement page, "In plain words": "a one-ended group `K`".* Add "finitely presented", as in Theorem 2.
4. *Statement page, "What it cannot do": "finitely many hyperbolic groups at once".* Add "torsion-free".
5. *Statement page, end of the equivalence.* "The proof of Theorem 1 works with any ..." is right; it would help to say that this is the only place where the non-residually-finite group enters, and that the rigidity theorem does not use it.
6. *Proof page, (D).* Add that the amalgam is nontrivial and that the homomorphism from `K` to the amalgam or HNN extension is onto (this is in Dahmani's definition, page 2). Without "onto" every homomorphism factors through `K * Z`, and Section 4 uses "onto" when it says "the first map would be an isomorphism".
7. *Proof page, Section 4.* Add the reduction to a torsion-free `G_0` (above).
8. *Proof page, (H).* Say "onto in integral homology". Say that `H(P)` and `R` are connected (used in Lemma 1).
9. *Proof page, Lemma 1.* `R' = h(R)` is `P` minus the cone neighbourhood because `h` is onto; simpler is to define `R' = P \ h(O)`.
10. *Proof page, (O).* Add "finitely generated".
11. *Proof page, Lemma 2.* The quotient of the Rips complex is a finite complex; it is simplicial after subdivision, or up to homotopy equivalence. One word is enough. Also say that homology has integral coefficients.
12. *Proof page, Lemma 3, last paragraph.* The normal subgroup `S_2` is not needed: `S_1 n Q_i` already has finite index in `Q_i`.
13. *Proof page, Section 4.* "(Stallings)": only the easy direction is used, that a finitely generated group with a nontrivial splitting over a finite group has more than one end.

## Is it known?

I found no statement of Theorem 1, of the equivalence, or of the corollary in the literature. My searches were few. Neighbours that should be named on the page:

- Equivalent forms of Gromov's question: I. Kapovich and D. Wise, Theorem 1.2 (every nontrivial hyperbolic group has a proper subgroup of finite index); I. Agol, D. Groves and J. Manning, https://arxiv.org/abs/0802.0709, Theorem 0.1 (separability of quasiconvex subgroups); X. Tang, https://arxiv.org/abs/2305.15650, Theorem 1.3 and Remark 1.5 (if there is a non-residually-finite hyperbolic group, there is one that does not split over virtually cyclic groups, and one with property FA). "Rigid" there means this absence of splittings, not rigidity from far away.
- Theorem 2 is a short and probably folklore consequence of (D). For surface groups in closed hyperbolic 3-manifolds a quantitative form is known: M. Belolipetsky, https://arxiv.org/abs/1205.5198, Theorem 2.1 (the least genus of a surface subgroup tends to infinity with the injectivity radius).
- Lemma 3 is close in spirit to the constructions of Kapovich and Wise.
- Other places for (D): B. Bowditch, *One-ended subgroups of mapping class groups*, page 3, and F. Dahmani and K. Fujiwara, https://arxiv.org/abs/0709.0797.

## Sources opened

Read as page images:
- arXiv math/0509490 (Belegradek): pages 1 to 16.
- arXiv math/0509504 (Belegradek): pages 1 to 5 (printed 1341 to 1345).
- arXiv math/9605205 (Kharlampovich and Myasnikov): pages 1 to 6.
- arXiv math/0210421 (Dahmani): pages 1 to 24; pages 1, 2 and 16 to 23 with care, the rest quickly.
- arXiv 2305.15650 (Tang): pages 1 to 3.
- Bowditch, *One-ended subgroups of mapping class groups* (author's page): pages 1 to 3.

Seen only through a summary or an abstract page: arXiv 1205.5198 (Belolipetsky), arXiv 0709.0797 (Dahmani and Fujiwara), arXiv 2610.24836 (Sandhu and Thom: title, authors and abstract agree with the citation), a catalogue entry for Delzant's article (no theorem text). Seven web searches with topic words; only excerpts of the results were read.

Of our own pages I also read the statements `every-fg-group-can-be-forced-into-a-qi-class` and `qi-classes-with-no-group-that-can-be-imitated`; the two "distinct from" lines describe them correctly.

## Not checked

- The proof of `every-fg-group-embeds-in-a-qi-rigid-group`, and the existence of the non-residually-finite torsion-free hyperbolic group (both taken as given, as asked).
- The originals of Gromov, Delzant, Osin, Bestvina and Feighn, Charney and Davis, Davis, Januszkiewicz and Weinberger, Kapovich and Wise, and Agol, Groves and Manning (the last two are quoted from page 1 of Tang). They are known to me here only through the papers above or from general knowledge.
- The details of Dahmani's Section 2 and of the proof of Theorem 2 of Kharlampovich and Myasnikov.
- I did not read the earlier reviews in this folder. No computation and no proof assistant was used.
