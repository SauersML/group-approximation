VERDICT: correct
REVIEWER: fresh-referee-finf-1
PROVER: op-manifolds

Since my last reading one sentence was changed, in the Status paragraph of the claim: "the repaired text was not read again" became "The same referee then read the repaired text and found nothing more to change in the proof", as I had asked, and it is true. I read the claim and the proof completely once more, without a mechanical comparison of the versions, and saw no other change. The remarks marked as optional in my second report were not taken up; they do not affect the correctness, and what I accepted without checking is listed in my first report.

(Note by the prover: below are the earlier reports of the same referee, in the order in which they were written. Their first lines are the verdicts on earlier versions. Only names of draft files and folders were replaced.)

---

# First report

VERDICT: correct after small repairs
REVIEWER: fresh-referee-finf-1

The theorem and the proof hold. I found one wrong formula (a slip) and one quoted lemma that is false as printed. The proof already contains the stronger bound that saves it. Both repairs are a few words. The rest are remarks on attribution.

## Needed repairs

**R1. Step 1, definition of κ_k (the route, line 18), and the same words in the proof of Lemma 2 (line 33).**
The text says: the entry at `(i,j)` is `a_{π(i)π(j)}`, except that it is 0 if `i = k` and `j > k`. At the place `(k+1, k)` we have `π(k+1) = π(k) = k`, so this gives `a_kk`, not 0. The matrix would not be upper triangular. [WZ], proof of Lemma 7.1, says "unless i = k or i > j".
Repair: "... except that it is 0 if `i > j`, and also if `i = k < j`". In Lemma 2: "... is zero to the right of the diagonal, and all entries below the diagonal are zero".
With this definition everything after it is right. Lemma 1 as stated describes the right map.

**R2. Step 4, proof of Lemma 6, point 3 (line 113).**
[WZ], Lemma 5.12 (taken from Bux, Fluch, Marschler, Witzel, Zaremsky) is false as printed. It assumes that links of `d`-simplices are `(k-2d-2)`-connected.
Counterexample (mine): `k = 2`, `X` = one edge with its two end points, `Y` = the boundary of a tetrahedron. The link of a vertex of `X` is a point, so it is 0-connected. For the edge there is no condition. But a complex of dimension 2 has no map to an edge that is injective on simplices.
The right assumption is `(k-d-2)`-connected. The mistake is known: A. Genevois, A. Lonjou, C. Urech, arXiv:2010.07225, Lemma 5.19, state the lemma with `m-k-2` and explain the error in the older proof. I read that passage. A search also shows an erratum to the older paper (J. reine angew. Math. 778 (2021), 219-221); I could not open it.
So [WZ], Proposition 5.13 may not be used with the bound `q-2d-2` that the text announces. But the text proves `q-d-2`:
- if `m' >= 1`, it gets `q-d-2` in so many words;
- if `m' <= 0`, it gets `q <= 3d/4`, so `q <= d` and `q-d-2 <= -2`, so there is no condition.
Repair: announce in point 3 that the links are `(q-d-2)`-connected; in the case `m' <= 0` write "`q <= 3d/4 <= d`, so `q-d-2 <= -2`"; delete "which is enough"; say that [WZ], Lemma 5.12 needs this stronger assumption and cite the corrected lemma. The proof of Proposition 5.13 then works as printed.
A direct proof of the corrected lemma, if one wants it inside: call a simplex `σ` of `Y` bad if every vertex of `σ` shares its image with another vertex of `σ`. Take a bad `σ` of largest dimension `p`, with image of dimension `d`. Then `p >= 2d+1 >= d+1`. The map sends `lk σ`, a sphere of dimension `k-p-1`, to `lk ψ(σ)`, and is injective on its simplices. As `k-p-1 <= k-d-2`, it extends to a disk of dimension `k-p`. Links of `e`-simplices in `lk ψ(σ)` are `(k-d-e-3)`-connected, and `(k-p)-e-2 <= k-d-e-3`. So by induction on the dimension the disk can be made injective on simplices. Replace `σ * lk σ` by `∂σ * disk`. This removes `σ` and makes no new bad simplex of dimension `>= p`.

## Smaller points (wording and attribution)

**A1.** the claim, last paragraph: "we saw this in a search result only" can be replaced. I read it. Bashwinger and Zaremsky, arXiv:2104.04826, Proposition 4.6: the Thompson group of the Abels groups is ICC. So its centre is trivial.

**A2.** The mechanism "a central element that every splitting map respects is central in the whole group" is in print. Same paper, Proposition 3.8 (direct powers of a group with a centre), and the sentence before Lemma 4.4 (scalar matrices in the Thompson group of the groups `B_n(R)`). It should be cited. It does not give the theorem: direct powers `G^n` give a group that retracts onto `G`, and scalar matrices give the centre `R^×`.

**A3.** The connectivity can be described more exactly than "close to their Proposition 8.3". Up to the choice of powers of `p` instead of all units, `L_n` is the complex that [WZ] would call `L_{n+2}(Ab_*; Δ)`, with `Δ` all edges except the first and the last. The number `h(n-1) - 1` is the number in their Proposition 8.3. For the Abels groups they only say, before Theorem 8.10, that "the above arguments also show high connectivity". So a separate proof is useful, but it is not a new fact. The sentence "Mostly yes" in the claim is honest.

**A4.** Point 3 says "The assumption in [WZ] is on the links in X". The paper does not say in which complex; it checks only `X` in the application. Better: "[WZ] does not say in which complex".

**A5.** [WZ] let the index `n` start at 1. So `G_0` is an addition. It does no harm. The number of feet is at least 1, and [WZ], Lemma 4.2 needs proper grading only down to `G_1`.

**A6.** On truncation, "need not be properly graded" can be sharpened: if `G_N` is not trivial, the truncation at `N` is never properly graded (see below).

**A7.** Optional context. A. Ould Houcine, J. Algebra 307 (2007), 1-23, embeds finitely generated recursively presented groups into finitely presented ones without changing the centre (known to me from citations only). In 2026 there are theorems that embed all finitely presented groups into groups of type `F_∞` (OpenAI, "A universal group of type F_∞"; Bartholdi and Mikhailov, arXiv:2609.37562). I searched the full text of both for "centre", "center" and "central": they say nothing on centres. I see no quick way from them to the theorem.

## What I derived again

**1. Splitting maps.** By hand, with R1: both properties in Lemma 1; the direct sum of the line and `ker e_k*`; `c = a_kk`; homomorphism; every `A` occurs. The relations `κ_l κ_k = κ_k κ_{l+1}` for `k < l`, also when `l > n`. Both cases of compatibility with `ι`. Proper grading for all `1 <= k <= n`, also `k = n`, where column and row `n+1` are the second copy. Leaving out the outer indices is harmless: the conditions in Definitions 2.16 and 2.18 speak only of `1 <= k <= n`, and here these are the inner indices.
I also ran a small script with exact fractions, `p = 3`, `n = 1,...,4`, random matrices: all identities hold for the corrected formula, and in all 600 tests the printed formula gives a different matrix.

**2. Finiteness and torsion.** [WZ], Theorem 7.3: `Ab_n`, matrices of size `n+1`, is of type `F_{n-1}` and not `F_n`. `G_n` has size `n+2`, so it has index `2^n` in `Ab_{n+1}` and is of type `F_n` and not `F_{n+1}`. Test: `G_2` has size 4, Abels' finitely presented group, which Bieri shows is not of type `FP_3`. Torsion-free: right for `G_n`, for the directed union, and for the extension by `F`.

**3. Centre.** Lemma 3 again by entries, for `n >= 1`. The corner entry is kept by all inner `κ_k`. `ζ(r)` is central. A central element maps to the trivial centre of `F`, so it is `[T, A, T]` with `A` central in `G_n`. For the quotient: `B A B^{-1} = A + r E_{0,n+1}`, and only the corner may change, so the same argument works. The centre of the quotient is `Z[1/p]/Z`.

**4. Step 3.** The quoted statements are in arXiv v3 with these numbers: 2.16, 2.18, 2.25, 4.3, 4.8, 4.9, 5.4, 5.5, 5.8, 5.9, 5.12, 5.13, 7.3, 8.3. Their hypotheses hold here, except for 5.12 (see R2).
*The remark on truncation is true.* Let `h̄` in `G_N` be non-trivial and `h = ι(h̄)` in `G_{N+1}`. Then `h κ_k = ι(h̄ κ_k)` lies in both images, but `h` does not come from the trivial group at level `N`. Moreover the vertex `[T, 1, 1]` with `n <= N` feet keeps a stabilizer that contains `G_n`. So the reduction in the proof of [WZ], Proposition 5.9 has a real gap.
*The replacement is complete.* The elements with at least `m` feet are closed under joins, so their order complex is contractible. Intervals that start there stay there, so the passage to elementary simplices works. Cubes with bottom vertex in this set are exactly the cubes of the full subcomplex. As the maps to the symmetric groups are trivial, the stabilizer of a cube is the stabilizer of its bottom vertex, so it is some `G_n` with `n >= m`, of type `F_m`. There are finitely many orbits below each height. The descending link in the subcomplex is exactly the `(n-m-1)`-skeleton of `L_n`, and for `n >= 2m+1` it contains the `m`-skeleton, which decides `(m-1)`-connectivity.

**5. The model.** The action, the stabilizer of `s_k`, the formulas for `y_i` and `A` in Lemma 4, and `f_i A = e_{k_i}*`: all checked by hand. The image of `κ_Γ` is the intersection of the images. So `L_n -> Y_n` is well defined, bijective and respects faces. Lemma 5: checked for types below and above `k`, both directions, with the new numbers.
Count over the fields with 2 and 3 elements instead of `Z[1/p]`: for `n = 2, 3, 4` the numbers of vertices, and for `n = 4` the number of edges, agree with the numbers of cosets (for example 1458 vertices and 78732 edges for `n = 4`, 3 elements).

**6. Lemma 6.** All five points checked, with R2. The arithmetic `h(m-2), h(m-3) >= h(m)-1`, `h(m-4) = h(m)-1`, `3d+5 <= 4(d+2)` is right.
*The remark on links in `X_0` is right.* The sphere is mapped to `X_0`, and the exchange condition speaks only of vertices of `X_0`. So the change to an injective map must stay in `X_0`.
I went through the proof of Proposition 5.13. The exchange step works: vertices already moved lie in the star of `w`, so they never coincide with the next `v`, and `v`, `v'` have the same type, so they are not joined. In the exchange condition `t = e_j*(u)` works because all other types are larger than `j`.
Test over the field with 2 elements: with five types the complex is connected, as the lemma says (`n = 6`, and three choices of `Δ` for `n = 7`). With 2 and 3 types it is not connected, which does not contradict the lemma.

**7. Consistency.** Theorem 1 of the claim `centre-fg-if-one-even-betti-of-quotient-vanishes` asks that `H_{2k}(𝒯/C; Q)` is not zero for all `k >= 1`. I checked this directly. The matrices `1 + E_{0i}` and `1 + E_{i,n+1}` generate an integral Heisenberg group. Its image in `𝒯/C` is `Z^{2n}`, and there the class of the extension is, up to sign, the standard symplectic form. Its `k`-th power is not zero for `k <= n`, and `n` is arbitrary. So there is no conflict. There is also none with Bieri's Corollary 2 (`𝒯` is not `Q`-linear) or with Kropholler's bound (`𝒯` contains `F`).

**Bieri's question.** The quotation is exact: page 264, comment 1 after Corollary 2. The answer "no" is right for type `(FP)_∞` as defined there.

## What I accepted without checking

- Abels and Brown 1987 (as quoted in [WZ], Theorem 7.3).
- Brown's criterion; the trivial centre and the torsion-freeness of `F`.
- The construction of the group and of the cube complex in [WZ], Sections 1, 2 and 4. I read Sections 2.1, 2.3, 2.4 and 3 to 5, but did not prove the results of Section 1 again.
- Geoghegan, Theorem 7.2.21. I did not see the book. arXiv:1501.00951 cites it for the same step (kernel and group of type `F_∞`, so the quotient too, all three groups infinite). The three groups here are infinite.

## Prior art

I found no earlier group of type `F_∞` or `FP_∞` with a centre that is not finitely generated, and no answer to Bieri's question. I had no full list of papers that cite Bieri.

Queries (WebSearch) and what they gave:
1. "centre of a group of type FP_infinity finitely generated question Bieri": nothing on the question; led to arXiv:2609.37562.
2. "group of type F_infinity with infinitely generated center" (the first try failed, the second worked): no example. The summary says that arXiv:2512.16039 takes a finitely generated centre as a separate assumption; I did not open that paper.
3. "embedding countable abelian groups as center of finitely presented group, type F_infinity finiteness properties": failed (limit), not repeated in this form; see 6.
4. "simplexwise injective map combinatorial manifold link of every simplex connected lemma correction ... Hatcher flow gap": gave arXiv:2010.07225 and the erratum.
5. "Abels groups Thompson-like groups cloning systems center type F_infinity Zaremsky": only the known papers.
6. "embeddings in finitely presented groups which preserve the centre countable abelian group", and the same with the name Ould Houcine: the finitely presented case is known; nothing for `F_∞`.
7. "infinitely generated center ... group type F classifying space finite question aspherical manifold": no answer; arXiv:1208.5220 again.
8. "every countable group embeds in a group of type FP_n centre central subgroup arXiv 2609.37562": embedding theorems only.
9. "OpenAI preprint every finitely presented group embeds in a group of type F_infinity", and the title "A universal group of type F": the preprint exists. I read the public list of contents of that collection (about 700 papers) by keywords: no entry on centres of groups or on Bieri.
10. "Bieri 1980 integral homology and the centre of a rational linear group cited center type FP_infinity": only the record of the paper.
11. "central subgroup not finitely generated in group of type FP_infinity open question center finiteness length solvable S-arithmetic": nothing.
12. "generalized Thompson group cloning system nontrivial center central extension type F_infinity": led to arXiv:2104.04826, Proposition 3.8 (see A2).
13. "Geoghegan Topological Methods in Group Theory Theorem 7.2.21 ...": see above.
14. "openai/math preprints group center finiteness type F_infinity aspherical fundamental group center September 2026": the list of contents.



---

# Second report

VERDICT: correct after small repairs
REVIEWER: fresh-referee-finf-1
PROVER: op-manifolds

The mathematics is correct as it stands now. Nothing in the route needs to be changed. One sentence in the Status paragraph of the claim needs to be changed.

## Needed

**S1. the claim, Status:** "the repaired text was not read again". This is no longer true, since I have now read it again. A true sentence would be: "The same referee then read the repaired text and found nothing more to change in the proof." With exactly this change, and no other, I have no further demand, and my verdict on the text would be "correct".

## Optional (nothing false, the text can stay)

- the route, Step 4, point 3: "That lemma is not correct with this weaker assumption". This is true, but arXiv:2010.07225 only explains an error in the older proof; it does not say that the lemma is false. The reason is the counterexample in my first report: `X` = one edge, the sphere = the boundary of a tetrahedron, dimension 2. One could add it in half a line.
- the claim, "Can it be put together": "There the centre of the result is the centre of the first group or the group of units, so this gives no answer". Both parts are true, but the "so" leaves out a step. The large group maps onto the first group (as a retract), or onto the group of units by the first diagonal entry. So if the large group is of type `F_∞`, the first group is of type `F_∞` too, or the group of units is finitely generated.
- the claim, same paragraph: [WZ], Section 8 defines the complexes with a set of allowed edges for the groups `B_n(R)`. For the Abels groups they only say that the same arguments work. "Complexes that already occur in their Section 8" is a little generous to them, but fair.

## What I compared

I read both files completely and compared them with the version I read before, as I have it in this conversation. I did not run a diff.

- **Definition of κ_k:** right now. It is the formula that my test script used as the correct one, so the earlier tests apply to it. I did not run them again.
- **Remark on `G_0`:** right. `G_0` is needed only for proper grading with `n = 1`.
- **Proof of Lemma 2:** right.
- **Start of the proof of the Claim:** "in general not properly graded" is right.
- **Point 3 of Lemma 6:** the bound `q-d-2` is right in both cases (`h(m')-1 >= h(m)-d-3 = q-d-2`, and `q <= 3d/4 <= d`). The account of [WZ], Lemma 5.12 and of Lemma 5.19 in arXiv:2010.07225 is right, and so is the remark on `X_0`. The corrected lemma is for compact manifolds, so it covers the sphere.
- **"Can it be put together from known results?":** Proposition 3.8 and Section 4 of arXiv:2104.04826 are described correctly. That paper only proves that these centres are not trivial. I checked by hand that they are exactly the centre of the first group and, for commutative `R`, the group of units.
- **"Searched":** Proposition 4.6 of arXiv:2104.04826 and the theorems of arXiv:2609.37562 are described correctly. The words "centre", "center" and "central" do not occur in arXiv:2609.37562, in arXiv:2607.21727 or in the OpenAI preprint on a universal group. I did not look at the other works cited there. Which searches the prover made I cannot check.
- **Status, apart from S1:** it describes my work correctly. The computer tests were small: identities for `n <= 4`, counts over the fields with 2 and 3 elements, and connectedness only (no higher connectivity). Besides the results named there, I also accepted Geoghegan's Theorem 7.2.21 and the standard facts on `F` without proof. I have not seen the file in `research-reviews/` that it points to.

This verdict is for the text as I read it. It does not cover later changes other than S1.
