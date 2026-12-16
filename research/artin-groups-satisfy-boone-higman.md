---
rg: 2
id: artin-groups-satisfy-boone-higman
kind: claim
root: true
title: Every Artin group with solvable word problem embeds in a finitely presented simple group
distinct_from:
  boone-higman-conjecture: that quantifies over every finitely generated group with solvable word problem; this only over Artin groups with solvable word problem, a named special case that the conjecture implies.
  fp-residually-finite-boone-higman: that is item (12) of the same survey problem, over finitely presented residually finite groups; this is item (13), over Artin groups, which are finitely presented but are not known to be residually finite in general.
  spherical-artin-boone-higman-reduces-to-e6-e7-e8: that is an established conditional reduction of the permutational form for spherical types to three exceptional types; this is the problem over all Artin groups.
  aut-free-groups-satisfy-permutational-boone-higman: that imports the Aut(F_n) theorem and the Artin types it reaches (A, B = C, D, I_2(m), Ã); this is the problem over all Artin groups.
artifacts:
  - research/artifacts/bh-artin-groups-2026-09-12.md
---

**ESTABLISHED (2026-12-16)** by `artin-groups-satisfy-boone-higman-via-bh`, from OpenAI's proof of the Boone--Higman
conjecture
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026),
`boone-higman-conjecture`). The text below was written while this was open. Explicit or smaller hosts are still of
interest.

**The hypothesis always holds (2026-12-16).** Every Artin group on finitely many generators has solvable word problem, by another theorem of OpenAI
(`every-artin-group-has-solvable-word-problem`). So every such group embeds in a finitely presented simple group, and one such group contains all of them
(`one-fp-simple-group-contains-every-artin-group`).

Every Artin group with solvable word problem embeds in a finitely
presented simple group.

This is item (13) of Problem 5.3 in Belk--Bleak--Matucci--Zaremsky,
*Progress around the Boone--Higman Conjecture*, arXiv:2306.16356v3: "Prove the
Boone--Higman conjecture for: ... (13) Artin groups with solvable word problem."
Their footnote 10 notes that solvability of the word problem is itself open for
general Artin groups, and known for right-angled, spherical and Euclidean types.

It is a root because it is a named open problem in its own right. It is a
special case of `boone-higman-conjecture`.

## What is known

Per the attached artifact:
- **Permutational form (PBH):**
  - types A_n, B_n = C_n, D_n, I_2(m) and Ã_n, by BFFHZ Corollary B, imported in
    `aut-free-groups-satisfy-permutational-boone-higman`;
  - the Euclidean triangle types Ã_2, C̃_2, G̃_2, by BLIW Corollary 12.8 and
    Remark 12.7;
  - every C̃_n, `c-tilde-artin-groups-satisfy-permutational-boone-higman`.
    This follows from the Charney--Crisp embedding `A(C̃_n) <= B_(n+2)`
    (arXiv:math/0408412) together with BFFHZ.
  - every B̃_n with `n >= 3`,
    `b-tilde-artin-groups-satisfy-permutational-boone-higman`. A finite-index
    subgroup maps into `Aut(F_r) × P_(n+1) <= Aut(F_(r+n+1))` through the free
    fibre group of the Li--Roushon fibration (arXiv:2403.09533v2).
    Krasner--Kaloujnine then induces up inside `Aut(F_M)`.
- **Boone--Higman:** right-angled Artin groups, by survey Theorem 5.1(3).
- **Forest defining graphs, secondary source only.**
  - Jankiewicz, arXiv:2103.01343, quotes Brunner and Hermiller--Meier: these are
    fundamental groups of graph manifolds with boundary.
  - Przytycki--Wise, arXiv:1110.3513, prove such groups virtually special.
  - Virtually special groups embed in some `GL_N(Z)`, by induction from a
    finite-index subgroup of a right-angled Artin group. Scott's theorem would
    then give Boone--Higman.
  - Not imported as a claim, because the identification was read only through
    that quotation (see the artifact, §5.5).
- **Stated open** (BFFHZ, survey Remark 5.4): the exceptional spherical types,
  and the Euclidean types other than Ã_n and the triangle cases.
- **Forest defining graphs, now in the permutational form** (2026-09-18, lane proof,
  not reviewed): `forest-artin-groups-satisfy-permutational-boone-higman`, by the
  block reduction `artin-pbh-reduces-along-folding-separators`. It uses no 3-manifold
  theory, so the secondary-source caveat above no longer matters for this class.
- **Even graphs** of FC type and more: `even-fc-artin-groups-satisfy-permutational-boone-higman`.
- **Triangle-free graphs with all labels 3** (2026-09-18, lane proof, not reviewed):
  `triangle-free-all-3-artin-groups-satisfy-pbh`, e.g. the
  all-3 four-cycle, which is not virtually cocompactly cubulated. Method: the hub-cone
  reduction `artin-hub-cones-reduce-pbh-to-coned-cliques`.
- **Reduction to free-of-infinity Artin groups** (2026-09-18, lane proof, not reviewed):
  every Artin group lies in `B_A` iff every Artin group with complete defining graph
  does (`artin-pbh-reduces-to-free-of-infinity-artin-groups`).

## Attempts

1. **Subgroups of braid and mapping class groups.**
   - *Works* for A, B, D, I_2(m), Ã (BFFHZ) and for C̃_n: Allcock's
     twice-punctured plane, followed by the Fadell--Neuwirth fibration into
     B_(n+2).
   - *Dies for B̃_n and D̃_n as it stands.* Allcock realizes them only inside
     braid groups of orbifolds with cone points of order 2. A braid around a
     cone point has finite order, so the punctured-plane argument does not
     apply.
   - *B̃_n was later reached another way*, without braid pictures, by
     `b-tilde-artin-pbh-via-free-fibre-kernel-proof`. D̃_n stays open.
   - *Dies for E_6, E_7, E_8.* Paris, §7.1: the Perron--Vannier geometric
     monodromy is faithful only for types A and D.
2. **Linearity.** Spherical types are linear over `Q(x,y)`: Paris, Corollary 6.5,
   together with Crisp's embedding into products of A, D, E factors. The same
   statement is Cohen--Wales, arXiv:math/0010204v2, Theorem 1.1.
   - *Works for every spherical type, in the plain form* (2026-09-12).
     - `char-zero-linear-groups-satisfy-boone-higman` is now established, and so
       is `spherical-artin-groups-satisfy-boone-higman`.
     - Both rest on `polynomial-linear-groups-satisfy-boone-higman`~~, whose review
       is pending (lane `bh-poly-linear-review`)~~. *Reviewed (lane
       `bh-poly-linear-review`, 2026-09-12):* that claim stands, with one corrected
       step, and no step of the spherical chain uses Digne.
     - Zaremsky's `GL_n(Q)` theorem alone does not reach these groups.
   - *Does not reach this root.* Linearity is used here only for spherical types.
3. **Groups acting on locally finite trees** (BLIW Theorem C over F_2).
   - *Works* for the Euclidean triangles, through Squier's finite-index
     splittings.
   - *Stops* for the large-type triangles. Jankiewicz's splittings
     F_3 ∗_(F_7) F_4 have edge group of index 2 in F_4, but finite index in F_3
     is recorded only for (3,3,3).
4. **Decidable-edge HNN permanence.** The Jankiewicz splittings over finite-rank
   free groups reduce the admissibly oriented 2-dimensional Artin groups to
   `bh-embeddability-survives-decidable-edge-hnn`, which is open.
5. **Folding retractions and cut vertices** (lane bh-artin, 2026-09-18). *Works* for
   every graph whose separations fold on both sides.
   - Sending generators outside a parabolic `Λ` to generators of `Λ` or to `1`, edge by
     edge compatibly (`artin-ordinary-foldings-are-retractions`), gives homomorphic
     retractions even across odd edges; the length map onto `<v>` is one for every `v`.
   - With common-retract amalgams this reduces the permutational form to the blocks of
     `Γ` and, further, to pieces without foldable separators
     (`artin-pbh-reduces-along-folding-separators`). Forests follow at once.
   - *Stops* at 2-connected graphs with no foldable separator, e.g. the all-3 four-cycle
     and the hyperbolic triangles.
6. **Hub cones** (lane bh-artin, 2026-09-18). *Works* whenever the graph has a hub
   labelling (a label `k_v ≥ 2` at each vertex dividing every incident label) whose
   coned maximal cliques are in `B_A`.
   - Add a vertex `e` joined to each `v` with label `k_v`. `A_Γ` is a standard parabolic
     subgroup of the cone, and in the cone every vertex star, together with `e`, is a
     separator onto which both sides fold (the vertex and all its non-neighbours go to
     `e`). So the cone splits down to coned maximal cliques
     (`artin-hub-cones-reduce-pbh-to-coned-cliques`).
   - With `k ≡ 3`, triangle-free all-3 graphs reduce to the Euclidean triangle Ã_2.
   - *Stops* where no hub labelling exists (a vertex meeting coprime labels), and at
     complete pieces such as `K_4` with all labels 3 or the hyperbolic triangles.
7. **Clone doubles** (lane bh-artin, 2026-09-18). *Works* at the class level.
   - Add a clone `û` for every vertex, with the labels of `u` to all other vertices,
     `∞` replaced by a fixed finite `L` among clones and between a vertex and the clones
     of its non-neighbours. Along each original non-edge `u|w` the clone double splits
     over a common retract (fold `u ↦ û`, `w ↦ ŵ`), so it reduces to complete pieces
     (`artin-pbh-reduces-to-free-of-infinity-artin-groups`).
   - So the permutational form of this root for all Artin groups is equivalent to its
     free-of-infinity case. The pieces for a single graph are larger than the graph,
     so this gives no new single group by itself.
