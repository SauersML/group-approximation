---
rg: 2
id: virtually-torsion-free-cubulated-groups-satisfy-boone-higman
kind: claim
title: Every virtually torsion-free cubulated group embeds in a finitely presented simple group (Belk--Bleak--Chatterji--Matucci--Perego, Question 1.15)
distinct_from:
  cat0-groups-satisfy-boone-higman: that is BBMZ Problem 5.3(10) for all CAT(0) groups; this is the cubical subclass, asked separately by BBCMP.
  cubulated-hyperbolic-groups-are-virtually-special: that settles the hyperbolic cubulated case via Agol; this asks for all cubulated groups, most of which contain flats.
---

**Second proof (2026-12-16):** `virtually-torsion-free-cubulated-groups-via-cat0`, from the solvable word problem and OpenAI's proof of the
Boone--Higman conjecture (`boone-higman-conjecture`). It does not use the direct proof
below, which gives an explicit host.

**ESTABLISHED (internally refereed, 2026-09-18): the answer is YES.** Route:
`virtually-torsion-free-cubulated-bh-via-f-infinity-hosts`, through
`torsion-free-cubulated-groups-embed-in-f-infinity-simple-groups` (item 2).
- Referees: bh-ref-q115-a (9580d05636) and bh-ref-q115-b (866b27097a, d6778b5f5f, and its
  check of referee A's repairs, recorded on the claim node since 8d6acdcd0c). Both PASS after
  repairs.
- The result is conditional only on published imports: Li's `lem:link:n-conn_1`, Li's
  deduction of `_2` from `_3`, Witzel's criterion, Li's Corollary D, and Matui's `simple2`
  and Künneth formula.
- The host is simple of type `F_∞`.
- Status before 2026-09-19: OPEN. The historical sections below describe the state before
  Attempts 9–11.

**Where it is asked.** Belk--Bleak--Chatterji--Matucci--Perego, *Rational embeddings
of continuous automatic groups* (preliminary preprint, author's page; copy in the
swarm source store `src/bbcmp/`), p. 7: "Finally, recall that a group G is
cubulated if it acts geometrically (i.e. properly and cocompactly by isometries) on
a CAT(0) cube complex." and "Question 1.15. Does every virtually torsion-free
cubulated group admit an embedding into a finitely presented simple group?" They
prove (Theorem 1.13) that such groups are continuous automatic and embed in the
rational group, and note it is unknown whether the topological full group of the
Roller boundary action is finitely presented.

**Known cases (on main).**
1. Virtually special cubulated groups: linear over `Z`, hence in an f.p. simple
   group (`char-zero-linear-groups-satisfy-permutational-boone-higman`); they also
   embed in RAAGs, which embed in Brin--Thompson groups.
2. Hyperbolic cubulated groups: virtually special by Agol
   (`cubulated-hyperbolic-groups-are-virtually-special`).
3. Lattices in products of two trees, residually finite or not
   (`product-of-two-trees-lattices-satisfy-permutational-boone-higman`).
3 bis. **Every cocompact lattice on a finite product of thick leafless trees**, any
   number of factors, torsion allowed, residually finite or not:
   `cocompact-tree-product-lattices-lie-in-type-a-class` (bh-lattices, 2026-09-18,
   lane proof). The host is the full group of the cube `k`-graph of the lattice
   (`tree-lattice-kgraph-power-phase-proof`,
   `stabilized-kgraph-full-groups-have-type-a-actions`,
   `tree-lattice-with-torsion-via-zappa-szep-kgraphs`). This covers the Wise,
   Burger--Mozes and Radu lattices and their higher-dimensional analogues.
4. Groups acting geometrically on `E^n × T`, `H^2 × T`, or `X × T` with arithmetic
   fibres, when cubulated (`cat0-groups-satisfy-boone-higman`, covered items 5--8).
5. **New:** groups acting geometrically on `Y × T` (`Y` a locally finite CAT(0) cube
   complex) whose `Y`-projection has a closure satisfying (FB):
   `cube-complex-times-tree-lattices-with-fb-closures-are-pbh`.
6. **New:** every torsion-free group `G` acting geometrically on a locally finite
   CAT(0) cube complex `X` such that finitely many elements of `Comm_(Aut X)(G)`
   generate, together with `G`, a subgroup whose closure satisfies (FB). This is
   item 3 of `cubical-hecke-members-faithful-when-closure-fixes-bounded-sets`.

**What the new criterion cannot do.** By item 4 of that node, it only ever reaches
residually finite `G`. The non-residually-finite lattices on products of trees are
covered instead by item 3 bis. What remains open is the cubulated groups whose cube
complex is not a product of trees (up to the group action) and which are neither
virtually special nor covered by items 4--6.

## Attempts

1. **(bh-free-36, 09-18) Hyperplane-orbit tree actions.** A `G`-invariant colouring
   of hyperplanes with no crossings inside a colour class embeds `X` in a product of
   dual trees `∏ T_c`. `G` then acts on each `T_c` cocompactly, but the dual trees
   are usually not locally finite and the diagonal action is not proper off the
   image of `X`. So neither BLIW Theorem B nor the product-of-trees results apply.
   The obstruction to type (A) actions on hyperplanes themselves is that the
   combinatorial distance between hyperplanes is a `G`-invariant of pairs with
   unbounded values, so there are infinitely many orbits on pairs.
2. **(bh-free-36, 09-18) Commensurator route.** The t.d.l.c. criterion above,
   producing `G ∈ B_A` from a large commensurator closure. It is void for
   commensurator-rigid and for non-residually-finite `G`.
3. **(bh-free-36, 09-18) Rank-one recoding of Niblo--Reeves normal forms fails on
   products of trees.** `prefix-replacement-actions-recode-into-germ-extensions-of-v`
   needs each generator to act by state-preserving prefix replacements off finitely
   many points. Take `X = T_1 × T_2` (thick trees) with the Niblo--Reeves coding of
   `∂T_1 × ∂T_2` by sequences of squares from the base vertex `(o_1, o_2)`, and `γ`
   hyperbolic on `T_1` with translation length `ℓ > 0` and fixing `o_2`. Such `γ`
   exist in every cocompact lattice: the stabilizer of `o_2` acts cocompactly on
   `T_1`.
   - The Busemann functions `β_i(γ, ·)` (based at `o_i`) are locally constant on
     `∂T_i`, so `U = {(ξ_1, ξ_2) : β_1(γ, ξ_1) ≠ β_2(γ, ξ_2)}` is clopen. Here
     `β_2 ≡ 0` because `γ` fixes `o_2`, and `β_1 = ±ℓ` on a neighbourhood of the
     attracting end `γ^+`, so `U` contains `N × ∂T_2` for that neighbourhood `N`.
   - On `U`, `γ` shifts the `T_1`-index of the square sequence by `β_1` and the
     `T_2`-index by `β_2`. A prefix replacement `λz ↦ μz` shifts both by one common
     amount. If `γ` agreed with `λz ↦ μz` on a cylinder inside `U`, it would do so
     at a point of that cylinder whose two coordinate tails are not eventually
     periodic, which is impossible. So `γ` is singular at every point of `U`.
   - So the singular set is uncountable and the recoding theorem does not apply. The
     obstruction is the rank of the flats, not the choice of coding within rank one;
     the working host is the rank-`k` full group of item 3 bis.
   - For a general cubulated group the same step fails wherever the Roller boundary
     contains a product of two Cantor sets on which one element has mismatched
     Busemann rates. A Garside-category coding in the sense of X. Li
     (arXiv:2110.04505), with a power-and-phase trick as in item 3 bis, is the
     natural replacement. Whether Niblo--Reeves normal cube paths give such a finite
     Garside coding is exactly BBCMP's remark that finite presentation of the
     Roller-boundary full group is unknown.
4. **(bh-free-36, 09-18) A higher-rank coding for every cubulated group.**
   `cubulated-groups-act-by-bisections-of-a-pointed-cube-category`: for `G` acting
   freely and cocompactly on `X`, geodesics modulo square flips form a finite-object
   category `C_X` whose states are cubes (the last-edge hyperplanes pairwise cross), and
   `G` acts by bisections of its left regular groupoid at every point of the regular
   Roller boundary `R`. This replaces the rank-one coding of Attempt 3 and specializes
   to the cube `k`-graph of item 3 bis. The remaining gates for Q1.15 are listed there:
   closedness of `R`, faithfulness, and Li's conditions (St), (LCM), (`t < d`) after a
   power and a phase. The RAAG case (Salvetti covers) is the first calibration to check.

**Lesson for general BH (Attempts 3--4).** The host must match the rank of the
input's flats. Codings where one element moves independent directions by different
amounts need higher-rank categories (`k`-graphs, trace-type categories), not germ
extensions of `V`. The finite-state concatenation criterion of Attempt 4 is the
transferable tool.

5. **(bh-major-cube-a, 09-18) Li's multiplicity gate cannot be passed on pointed-cube
   codings beyond products of trees.** Two lane theorems:
   - `commutative-cube-degree-maps-force-tree-products`: a (UFP*) degree map from `C_X`
     to a commutative monoid exists iff `X` is a product of trees. So the
     power-and-phase trick behind item 3 bis is special to products.
   - `raag-cube-codings-fail-li-multiplicity-at-every-power`: for every RAAG and every
     `N`, the trace-degree coding with the height-`≤ N` Garside family violates Li's
     (`t < d`). A maximal-clique state has exactly one self-return per layer, because
     labels are injective. For `N ≥ 2` the failure is at the one-layer completion that
     (2_Γ) forces.
   - The RAAG calibration passes only after recoding: the free group through its 1-graph,
     the square `F_2 × F_2` through the cube 2-graph. `P_4` is the first RAAG with no Li
     certificate on this coding. That does not matter for Boone–Higman itself, since
     virtually special groups embed in 2V by Salo.
   - The open part of Q1.15 is non-special groups. There labels are not injective, so
     self-returns can multiply and Li on `C_X` is not excluded by this argument. Test
     next on a non-special, non-product example.

**Lesson for general BH (Attempt 5).** Li's (`t < d`) is loop-richness. Deterministic,
label-injective codings never have it, and powers supply it only under an additive
grading, which exists only for products. So a host for groups with non-splitting flats
must get its loops from an overcoding (a full shift, as in Salo) or from a finiteness
theorem for deterministic codings (primitive type matrix in place of diagonal ≥ 2).

6. **(bh-major-cube-b, 09-18) The Garside layer holds for all cubulations; the real
   finiteness gate is merge packing.**
   - `pointed-cube-categories-are-li-garside-categories`: `C_X` satisfies Li's
     `intro:Gars` hypotheses for every free cocompact cubulation, special or not.
   - `perron-weights-do-not-give-li-finiteness`: a Perron weight does not replace
     (`t<d`), and the Perron proof is invalid. Li's proof needs a height plus merge
     packing (Pack).
   - `thin-cycles-decide-li-packing`: (Pack) fails exactly along thin cycles, and on raw
     tree and product codings it fails at every power.
7. **(bh-major-cube-b, 09-18) Cuntz stabilization removes the finiteness gate.**
   `cuntz-stabilized-garside-full-groups-are-f-infinity`: for every Li-Garside category
   with trivial units and (Acyc), `F((𝒢 × G_2)_Y^Y)` is of type `F_∞`. No loops, no degree
   map and no (`t<d`) are needed. For a torsion-free cubulated `G`, Q1.15 now reduces to
   three gates, none of them about finiteness:
   - **(G1) Bisection action on a closed set.** A closed invariant `X ⊆ Ω_∞(C_X)`,
     inside the base cone, on which `G` acts faithfully by global bisections of `C_X`.
     The regular part `R` works if it is closed, which is the old closedness gate.
   - **(G2) (Acyc) on `X`.** No nonempty open subset of `X` lies in `∩_m σ^m·X(v)` for a
     loop `σ` of `C_X`, i.e. beyond the axis ray of one element. This holds for products
     of thick trees on `∏ ∂T_i`.
   - **(G3) From `F_∞` to a host.** Either:
     - comparison for `𝒢_X × G_2` (the degree-category proof of
       `finitely-coded-cantor-actions-give-type-a-hosts`, with Li's cylinder types in
       place of vertex cylinders; not yet checked), which gives `B_A`; or
     - minimality and effectiveness of `𝒢_X` together with Li's acyclicity route of
       `cuntz-stabilized-minimal-full-groups-are-acyclic-and-simple` (stated there for
       action groupoids), which gives a finitely presented simple host.

   Then `G ↪ F((𝒢_X × G_2)_Y^Y)` by `g ↦ g × id`.

**Lesson for general BH (Attempts 6–7).** For higher-rank codings the finiteness wall was
merge packing, not loops or eigenvalues. One Cuntz stabilization gives packing for free,
because every cylinder merges with its own copy. So for cubulated groups, and for every
finite Garside coding, the Boone–Higman host problem is now purely dynamical: find a
closed invariant set with a bisection action and no open set trapped beyond a loop, then
compare clopen sets.

8. **(bh-major-cube-b, 09-18) Gate (G1) is the real obstruction, and it is geometric.**
   `pointed-cube-bisection-locus-is-the-regular-boundary`:
   - **The locus is exactly `R`.** Under (TF), elements of `G` act by germs of the
     pointed-cube groupoid exactly at the regular points.
   - **What goes wrong elsewhere.** At a tail running beside a hyperplane `H`, every `g`
     that moves `H` across the base point changes the last-cube state forever. There
     `Max(o,gz) ≠ g Max(o,z)` at every vertex `z` of the tail.
   - **Consequence.** A closed carrier must lie inside `R`. For `Z² * Z` (a tree of flats)
     every nonempty closed invariant set contains the non-regular point `(+∞,0)` of a
     flat, so (G1) fails outright.

   So the pointed-cube + Cuntz route proves Q1.15 exactly for cubulations with a closed
   regular carrier: products of thick trees (item 3 bis) and whatever else has `R` closed.
   (G2) and (G3) are only needed after (G1).
   - **Next step.** A coding that stratifies the boundary by the hyperplanes a tail runs
     beside. Those strata are Roller boundaries of hyperplanes, one dimension lower, so
     induction on dimension is available. The germ at a stratum point should then be a
     prefix replacement plus a finite flag.
   - **Conjecture.** For essential cocompact `X`, `R` is closed iff `X` is a product of
     trees up to compact and Euclidean factors.

**Lesson for general BH (Attempt 8).** Finiteness and rank were not the obstructions. What
matters is **resynchronization**: a coded host sees `g` as a bisection only where codings
from `o` and `go` agree after a finite prefix. For wall-based geodesic codings that is the
set of tails that eventually leave every wall, so a closed carrier needs "no tail stays
beside a wall" in the limit.

9. **(bh-major-cube-b, 09-18) Proof claimed: YES, for every virtually torsion-free
   cubulated group (not independently reviewed).**
   `torsion-free-cubulated-groups-embed-in-f-infinity-simple-groups`. Three repairs, one per
   gate:
   - **(G1) resynchronization.** `flagged-pointed-cube-category-resynchronizes-cubulated-actions`:
     states may also forbid adjacent walls that the future will not cross. The category
     stays Li-Garside with trivial units, its boundary is the whole Roller boundary, and
     every element acts by a global bisection. The mismatch of Attempt 8 is absorbed by
     one flag on each side.
   - **(G2) (Acyc), and dynamics.** Replace `G` by `G * F_r`, with a free loop at every
     vertex of `X/G`. Fresh `c`-exits give (TF), faithfulness, (Acyc) and minimality.
   - **(G3) host.**
     - Cuntz stabilization gives type `F_∞` (`cuntz-stabilized-garside-full-groups-are-f-infinity`).
     - Li's Corollary D gives perfect and acyclic, since the homology vanishes by Künneth.
     - Matui gives `D(S)` simple.
     - So `S` is `F_∞` and simple.
   - **Finite extensions.** Krasner–Kaloujnine plus Cuntz subcones.

   Status stays **OPEN** until independent review. The referee checklist is in
   `torsion-free-cubulated-f-infinity-simple-host-proof`.

**Lesson for general BH (Attempt 9).** Each gate had a local, generator-level repair:
- a promise move for resynchronization;
- a Cuntz letter for packing;
- a free loop for dynamics.

The resulting template needs no specialness, hyperbolicity or residual finiteness.

10. **(bh-major-cube-b, 09-18) Attempt 9 repaired after referee bh-ref-q115-b (866b27097a).**
    - **The failure.** Full labels `adj(w)` are sink objects, so Li's `∂Ω` also contains one
      isolated point per vertex. As first written, the host was neither minimal nor simple.
    - **The repair.** Build everything on `X_∞ = ∂Ω ∩ Ω_∞`. It is closed and invariant, and
      its base cone is exactly `∂_R X'`.
    - **What survives.** Resynchronization (its labels are never full), (TF), (Acyc),
      faithfulness, minimality, the Cuntz theorem's hypothesis `X ⊆ Ω_∞`, and simplicity.
    - **Status.** Still **OPEN**, pending re-review. bh-ref-q115-a is refereeing
      independently.

**Lesson for general BH (Attempt 10).** When a category has sink objects, Li's boundary
gains isolated principal points. Every host built from `∂Ω` should be restricted to
`∂Ω ∩ Ω_∞` before finiteness or simplicity is claimed. The sink check is the first
calibration to run: here the case `Z²` on `R²` already shows it.

11. **(bh-major-cube-b, 09-19) Status flipped, and a strengthening.**
    - **The flip.** The three-item cross-check by bh-ref-q115-b (link Lemma L, Lemma E′, and
      (St)/(LCM) for the pure-hole datum; all PASS) is recorded on
      `torsion-free-cubulated-groups-embed-in-f-infinity-simple-groups`. So this node is flipped
      to ESTABLISHED (internally refereed). Referee B's cosmetic bound `(n+L(m+1))B` is now in
      Lemma L.
    - **Torsion dropped (OPEN, pending review).** `cubulated-groups-embed-in-f-infinity-simple-groups`:
      every group acting properly and cocompactly on a CAT(0) cube complex, and every group
      commensurable with one, embeds in an `F_∞` simple group. It uses:
      - the orbit category of the flagged path category, with finite cube stabilizers as units;
      - the finite-unit Cuntz theorem;
      - free exits, which still have trivial stabilizers.
    - **The general interface.** `cuntz-garside-coded-actions-embed-in-f-infinity-simple-groups`
      has four conditions: (C1) a Li-Garside coding with finite units, (C2) resynchronization,
      (C3) (Acyc), and (C4) a minimal effective groupoid. It records which feature of a cube
      complex supplies each, and what a non-cubulated input (Ã₂ or C̃_n lattices) must supply
      instead.

**Lesson for general BH (Attempt 11).**
- **What cube complexes supply.** Median joins (only disjoint mcms are needed), a finite local
  state, permanence of leaving a wall's carrier (for promises), finite stabilizers, and closure
  under free exits. Nothing else is used.
- **Kazhdan inputs.** Median joins are what excludes them, and Li never needed joins. So the
  route to Kazhdan lattices is a non-median coding with disjoint mcms and promise moves.
