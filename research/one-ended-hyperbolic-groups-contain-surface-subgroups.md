---
rg: 2
id: one-ended-hyperbolic-groups-contain-surface-subgroups
kind: claim
root: true
title: Every one-ended hyperbolic group contains a surface subgroup
distinct_from:
  closed-hyperbolic-3-manifold-groups-contain-surface-subgroups: that is the Kahn--Markovic case of closed hyperbolic 3-manifold groups; this is Gromov's question for all one-ended hyperbolic groups.
  random-groups-below-density-half-contain-surface-subgroups: that holds with overwhelming probability in the density model; this asks for every one-ended hyperbolic group.
  cyclic-graphs-of-free-groups-contain-surface-subgroups: that covers graphs of free groups with cyclic edge groups; this asks for all one-ended hyperbolic groups.
  kms-hb2-groups-contain-genus-two-surface-subgroups: that covers the KMS groups G_HB2(p) for every odd prime p, including infinitely many hyperbolic Kazhdan groups; this asks for all one-ended hyperbolic groups.
---

**OPEN.** Gromov's surface subgroup question: does every one-ended hyperbolic group
contain the fundamental group of a closed surface with `chi < 0`?

## Where it is asked

- H. Wilton, arXiv:1701.02505, Question `qu: Gromov` (l.149--151), verbatim: "Does
  every one-ended hyperbolic group contain a surface subgroup?"
- D. Calegari and A. Walker, arXiv:1304.2188, l.92--95, verbatim: "Let $G$ be a
  one-ended hyperbolic group. Does $G$ contain a subgroup isomorphic to the
  fundamental group of a closed surface with $\chi<0$?". At l.105: "the Surface
  Subgroup Question is wide open in general".

## Covered classes (imports ESTABLISHED on main)

1. Closed hyperbolic 3-manifold groups:
   `closed-hyperbolic-3-manifold-groups-contain-surface-subgroups` (Kahn--Markovic).
2. Random groups at every density `D < 1/2`, and random one-relator groups:
   `random-groups-below-density-half-contain-surface-subgroups` (Calegari--Walker).
3. One-ended hyperbolic graphs of virtually free groups with virtually cyclic edge
   groups, including limit groups: `cyclic-graphs-of-free-groups-contain-surface-subgroups`
   (Wilton). Wilton also reduces the question, for groups without 2-torsion, to the
   rigid case (no splitting over a virtually cyclic group).
4. Uniform lattices in center-free complex semisimple groups, and in groups with
   the flip assumption, which includes every rank-one group except `SO(1,2n)`:
   `flip-uniform-lattices-contain-surface-subgroups` (Kahn--Labourie--Mozes).
5. Random ascending HNN extensions of free groups, and Sapir's group:
   `random-ascending-hnn-of-free-groups-contain-surface-subgroups` (Calegari--Walker).
   Most such groups are not hyperbolic, so this is evidence rather than coverage.
6. Second-hand only, not read at source: Coxeter groups (Gordon--Long--Reid);
   Hamenstädt for rank-one groups except `SO(2n,1)`.
7. Four of the six hyperbolic Kac--Moody--Steinberg families of
   Caprace--Conder--Kaluba--Witzel, `G_HB2(2)(p)`, `G_HC2(2)(p)`, `G_HB2(3)(p)` and
   `G_HBC2(3)(p)`, for every odd prime `p`. For `p >= 7` (respectively `p >= 11`) these are
   hyperbolic with property (T), so rigid. Proved here, computer-certified:
   `kms-hb2-groups-contain-genus-two-surface-subgroups`,
   `kms-hc2-hb3-hbc3-contain-genus-two-surface-subgroups`, via the criterion
   `kms-girth-surfaces-give-surface-subgroups` (and `ghb7-contains-a-genus-two-surface-subgroup`
   for `p = 7`). The families `G_HC2(1)(p)` and `G_HBC2(2)(p)` are not covered yet.

## First uncovered natural classes

1. **Uniform lattices in `SO(2n,1)`, `n >= 2`.** The flip assumption fails there
   (Kahn--Labourie--Mozes, l.197), and Hamenstädt excludes the same case.
2. **Hyperbolic free-by-cyclic groups `F_n x|_phi Z`.** The edge group is all of
   `F_n`, so Wilton's cyclic-edge theorem does not apply. By
   `automorphism-immersion-representatives-have-finite-order`, Calegari--Walker's
   immersion criterion can never apply to them either. Only their bounded-folding
   criterion remains.
   - For a rose representative, bounded folding means the factor `R_1 -> R` is an
     immersion, or its folding region is one tree at the vertex (arXiv:1212.2618,
     l.1032--1042 and l.1092--1100).
   - What is missing: a boundedly `f`-folded fatgraph for some atoroidal `phi` of
     `F_n`, `n >= 3`. In rank 2 every mapping torus contains `Z^2` or a Klein-bottle
     group, so it is not hyperbolic.
   - No theorem covering this class was found in the sources read.
3. **Rigid one-ended hyperbolic groups in general,** after Wilton's reduction.

## Scope of the literature check

Five arXiv sources were read at TeX source on MSI: 0910.5501, 1304.2188, 1212.2618,
1701.02505 and 1805.10189. Later results, for example on non-uniform lattices, on
`SO(2n,1)`, or on free-by-cyclic groups, were not searched. So "uncovered" means
uncovered in these sources, not known to be open.

## Attempts

- **Legal f-folded certificates for hyperbolic free-by-cyclic groups** (2026-09-17). This
  attacks uncovered class 2.
  - Criterion: `legal-f-folded-fatgraphs-give-surface-subgroups` replaces the immersion hypothesis
    by train-track legality.
  - Certificates: `hyperbolic-f3-by-z-with-genus-two-surface-certificates` gives two explicit
    automorphisms of `F_3`, whose hyperbolic mapping tori contain genus-2 surface groups.
  - Family: `hyperbolic-f3-by-z-family-with-genus-two-surfaces` gives infinitely many
    non-isomorphic hyperbolic `F_3 x| Z`, all with genus-2 surface subgroups.
  - Census: `legal-folded-certificates-at-power-one-census` shows that at power 1 the criterion is
    exactly silent on 6372 of 6420 short positive automorphisms and certifies the other 48.
  - Every rank: `hyperbolic-fn-by-z-genus-two-surfaces-every-fibre-rank` feeds a chain of new
    letters into `phi(a) = a^7 c^9 d_1 b` and reuses one certificate unchanged. The
    characteristic polynomial is `t^k (t^3 - 7t^2 - 13t - 7) - (t + 1)`, and Rouché shows it is
    Pisot, so irreducible, for every `k`. So for every `n >= 4` there is a one-ended hyperbolic
    `F_n x| Z` with a genus-2 surface subgroup, proved for all `n` at once.
  - Power two: `power-two-legal-folded-certificates-reach-beyond-power-one` shows that
    `a -> abb, b -> caaa, c -> babb` has no certificate at power 1 (exact Farkas) but a genus-5
    certificate at power 2. Its torsion in `H_1` has order 8, so this group is new. The power-2 LP
    has been run on 53 of the 444 infeasible class representatives: 44 are `infeasible-exact`, and
    7 are LP-negative, of which only entry 300 is certified so far.
  - Power-two family: `power-two-folded-fatgraphs-of-genus-k-plus-two-family`
    treats `phi_k : a -> abb, b -> c a^k, c -> babb`. For every `k >= 1` it gives a closed-form legal
    `f^2`-folded fatgraph, of genus `k + 2`, checked for all `k` by exact affine arithmetic and
    numerically for `k <= 200`. Power one is exactly silent for `2 <= k <= 30`. So infinitely many
    pairwise non-isomorphic hyperbolic `F_3 x| Z` with no power-one certificate contain surface
    groups, with certificates of unbounded size.
  - Power-two census: `power-two-word-free-census-of-power-one-silent-classes` runs the power-2 LP on
    all 444 representatives. 411 have an exact Farkas obstruction, 9 are infeasible only in
    floating point, and 24 are LP-negative. Seven are certified, giving surfaces of genus 3 to 5.
    Five of these certificates are new, among them the first certified hyperbolic `F_3 x| Z` whose `H_1` torsion
    has order 2 (`a -> ab, b -> babc, c -> bab`, genus 3). 17 LP-negative entries have no
    certificate with `|w| <= 4`.
  - Status: class 2 is now covered by explicit groups in every fibre rank `n >= 3`, not for all
    automorphisms. Raising the power strictly enlarges what the criterion certifies, and
    certificates can be proved in closed form for parametrised families. Powers 1 and 2 together
    are still exactly silent on 411 of the 535 census classes. Open: the remaining 17 LP-negative
    and 9 float-infeasible entries at `m = 2`, and a uniform argument that some power works for
    every atoroidal automorphism.
- **Literature note** (2026-12-15, a search only, no mathematics). We looked at this graph, web and arXiv searches, one web search aimed at Zenodo, and the titles in github.com/openai/math, and saw neither a proof nor a counterexample. The papers citing the sources above were not gone through one by one.
  - Nearest theorem: Wilton, arXiv:2406.02121, Theorem A. A cubulated hyperbolic group that is neither free nor a surface group has a one-ended quasiconvex subgroup of infinite index. He leaves the general case open (Question 6.3).
  - OpenAI's list contains *A Modulus Proof of Cannon's Conjecture* (23 September 2026). We saw only the title. The case of boundary `S^2` on `high-dim-boundary-rigid-hyperbolic-surface-subgroups` is recorded there as waiting for that conjecture.
  - Not continued.

### Eight general attempts

**Eight attempts of 17 December 2026** (by an AI agent; a second AI agent has read them, no human expert has). None of them solves the question. `G` is a torsion-free hyperbolic group.

1. **Nearly minimal instead of minimal.** A surface map into `G` that minimises the normalised complexity `-chi(S)/2n(S)` exactly is injective. Idea: being within a gap `epsilon(delta)` of the infimum should be enough. A sketch says that for small `epsilon` the short compressible loops meet only a small proportion of `S`. *Where it breaks:* rare is not absent. Take a minimal injective surface of large degree `n` and add one trivial handle. The normalised complexity grows by about `1/n`, so every gap is met, and the surface is not injective. Compressing repairs this example, but in general the compressions need finite covers, the degree grows each time, and nothing stops the process before exact minimality. *What it asks for:* a way from "good at most places" to "good at every place".

2. **Cut out the bad part and close up again.** Let `S` be a compact surface with boundary whose group is free and quasiconvex in `G`, and suppose that every essential arc from boundary to boundary is long, at least `L`. Then the area of the collar is exponentially large in `L` against the length of the boundary, so `S` is almost closed. One would glue `S` to its mirror image, twisted along each boundary curve `h_i = r_i^k` by the root `r_i`; for large `L` the result should be injective by a local-to-global argument (plausible, not written out). In free groups the length of the boundary is at least a constant times `|chi(S)|`, so there are no wide collars, as it must be. *Where it breaks:* nothing produces a surface with wide collars in a general one-ended `G`, and one cannot demand that the boundary curves are proper powers. *What it asks for:* a measure on quasi-isometric planes in `G`, modulo `G`, that does not change when the base point moves in the plane.

3. **Planes as a compact space with an action of `PSL_2(R)`.** Let `X` be a contractible Rips complex of `G`, and let `Y_K` be the space of all `K`-Lipschitz maps `f: H^2 -> X` with `d(f(x),f(y)) >= d(x,y)/K - K`. `PSL_2(R)` acts on `Y_K/G` by precomposition, and `Y_K/G` is compact by Arzela-Ascoli.
   - For large `K` it is not empty unless `G` is virtually free. This is the theorem of M. Bonk and B. Kleiner, *Proc. AMS* 133 (2005), that every other hyperbolic group contains a quasi-isometric plane (abstract seen).
   - `G` contains a quasiconvex closed surface group if and only if, for some `K`, this space has a compact orbit. *Proof.* Given such a subgroup, realise it as a cocompact lattice and extend its orbit map equivariantly over the contractible `X`. Conversely, let the orbit of the class of `f` be compact, with stabiliser `C`, a closed cocompact subgroup. For `c` in `C` there is exactly one `r(c)` in `G` with `f(cx) = r(c)f(x)`, because `G` acts freely; `r` is a continuous homomorphism to a discrete group. If `r(c) = 1`, then `f(cx) = f(x)`, so `c` moves every point by at most `K^2`, and `c = 1`. So `r` is injective, the identity component of `C` is trivial, and `C` is a cocompact lattice. Its image is quasiconvex, because `f` is a quasi-isometric embedding.
   - So the quasiconvex form of the question asks whether this compact space has a compact orbit. It is close to a space of tilings of `H^2` with finitely many local rules, and the question is whether there is a periodic tiling.
   - The weak form asks for an invariant probability measure on `Y_K/G` in place of a compact orbit. It is close to a question of L. Bowen, https://arxiv.org/abs/0712.4158, section 9: is there a probability measure on the subsets of `G` that contain the identity, invariant under moving the base point inside the subset, such that every subset in its support is quasi-isometric to the hyperbolic plane? The first measure should give one of the second kind; that step is not written out, and the converse is not claimed. For surfaces in 3-manifolds such spaces are standard (Labourie; Alvarez, Lowe and Smith). The reformulation may be folklore.

   *The attempt:* the upper triangular group is amenable, so there is a measure that it leaves invariant; show that the whole of `PSL_2(R)` does, then close up. *Where it breaks:* no soft argument can do this. Penrose's binary tiles tile `H^2` and have no invariant probability measure for the whole group, and there are tile sets that tile `H^2` with no periodic tiling at all (C. Goodman-Strauss, *Invent. Math.* 159 (2005); see also https://arxiv.org/abs/math/0211417 and https://arxiv.org/abs/math/0412290; only excerpts seen). Something special to hyperbolic groups has to enter. *What it asks for:* can a hyperbolic group encode an arbitrary tile set of `H^2`? If it can, a counterexample is in sight.

4. **Put a non-periodic tile set into a 2-complex.** Edges are colours and 2-cells are tiles, so planes in the universal cover are tilings. *Where it breaks:* a 2-cell can be read from both sides, so every tile comes with its mirror image, and this destroys the matching rules. More precisely, let `X` be a finite 2-complex in which every edge `e` lies on `d(e) >= 2` sides of faces. Take `R` copies of every face, `R` divisible by all `d(e) - 1`, and at `e` pair the `R d(e)` copies so that every pair of different sides occurs `R/(d(e)-1)` times. This gives a closed surface over `X` that never folds along an edge. If the faces are hyperbolic polygons and the links have girth at least `2 pi`, then all its cone angles are at least `2 pi`, so its Euler characteristic is negative. Such surfaces are not new: H. Wilton, https://arxiv.org/abs/2210.09841 and https://arxiv.org/abs/2210.09853 (excerpts seen), finds essential surfaces in every irreducible 2-complex and computes extreme curvatures by a rational linear programme. *It does not prove the positive answer either:* the surface need not be injective, because two directions at a vertex can be closer in the link of `X` than in the surface. It is injective if all vertex circles are isometric in the links. That is a finite linear programme, which symmetry solves when the links are buildings and which can be infeasible in general. *What it asks for:* the same programme for discs of every radius `r` in place of links.

5. **The dual at all scales.** By a standard Hahn-Banach argument (a sketch), exactly one of two things holds: `Y_K/G` has an invariant probability measure, or there is a continuous rule that looks only at a bounded part of a plane in `G` and puts on every plane of `Y_K` a bounded flow with divergence at least 1 everywhere. In Penrose's tiling the rule is "flow away from the marked point at infinity". *The attempt:* show that a one-ended `G` admits no such rule, by cutting planes along axes of elements of `G` and gluing the halves in new combinations. *Where it breaks:* only a bounded amount per unit length can cross the axis, but each half-plane can send its flow to its own boundary at infinity. A half-plane is not amenable, so no combination gives a contradiction.

   *What attempts 1 to 5 have in common:* near-minimality, compactness, amenability of the triangular group, linear duality, cutting and gluing all stop because the hyperbolic plane is not amenable, so nothing can be averaged over large pieces of a plane.

6. **Average over `G` instead of over the plane.** The geodesics of `G` carry a good invariant measure (R. Bowen, Margulis, Sullivan). Choose for every geodesic, equivariantly, a random quasi-isometric plane through it, and push the measure forward to the space of planes. *Where it breaks:* the result is invariant under `G` but not locally finite, because each plane is counted once for each of its geodesics. What one really gets is a measure on `Y_K/G` that is invariant under the diagonal subgroup of `PSL_2(R)` only, and this is attempt 3 again. *What it asks for:* in homogeneous spaces (Ratner) and for moduli of flat surfaces (Eskin and Mirzakhani) measures invariant under the upper triangular group are known to be invariant under the whole group, by means of a linear structure across the orbits. (Invariance under the diagonal subgroup alone is not enough: a closed geodesic is a counterexample.) Is there such a linear structure for some hyperbolic groups beyond lattices? Not pursued, because it would narrow the question.

7. **Compress an extremal surface.** Let `X` be a finite 2-complex with group `G`. Call a closed surface over `X` *essential* if it does not fold along edges; its area is its number of faces. Let `-k < 0` be the supremum of `chi/area` over essential surfaces. By Wilton (https://arxiv.org/abs/2210.09841, excerpt seen, not read in full) it is attained. Take an orientable surface `S` that attains it, suppose that it is not injective, and pass to a finite cover, which is extremal too, in which a simple essential loop dies in `X`. *What is true:* compress along the loop and cancel folded pairs of faces until the rest `S'` is essential or empty. Then `chi(S') >= chi(S) + 2`, so `area(S') <= area(S) - 2/k`. *Proof.* Each compression, and each splitting while one cancels, raises `chi` by 2, and only the removal of a sphere lowers it, by 2. If every compression separates, the genus is kept. As the loop is essential, both sides of the first cut have positive genus, so at least two pieces are not spheres, and there are fewer spheres than compressions. If some compression does not separate, there are fewer spheres than compressions too, or nothing is left, and then `chi(S') = 0 >= chi(S) + 2`. Tori may be dropped at no cost. Now use that `-k` is the supremum. So a compression of an extremal surface has to destroy at least `2/k` faces on balance. *Where it breaks:* nothing excludes that. A surface whose image in `G` is free can be compressed until nothing is left, and the inequality holds at every step. *What it asks for:* can all essential surfaces of a complex with one-ended group lose their area in this way? If `G` contains a surface group, they cannot. The converse is not proved.

8. **Count crossings with a track.** Find a quantity that compressions cannot lower to zero, for example the number of times that `S` crosses a fixed track in `X` along which `G` does not split. *Where it breaks:* a surface with free image that covers all faces crosses every track, and it can still be compressed away. *What is learnt:* a compression is a bordism over `X`. So a quantity that is additive and unchanged by compressions depends only on the class of `S` in `H_2(X)`, and it is zero when that class is zero, for injective surfaces too. The quantity must see the image of the group of `S` in `G`, for example how far that image is from being free.

**Next (attempt 9, not done).** Work with the image instead of the surface: among the finitely generated subgroups of `G` that are not free, take one that is smallest in a suitable sense, and ask why it should be a surface group. *First step:* an invariant that forces a descent through one-ended subgroups to stop. A candidate is the supremum in attempt 7 for the subgroup's own 2-complex, which is rational by Wilton. *What would kill it:* a descending chain along which this number improves for ever.
