VERDICT: correct
REVIEWER: ga-qi6-referee-3
PROVER: ga-recognize

Reviewed: `ga-qi6/out/dim6-claim.md` and `ga-qi6/out/dim6-route.md`. The four claims that the route requires were taken as given; I only checked that they are used as stated. All computations below were done by hand.

Sections "Result" to "Wording" are about the first version. I have since reread the corrected version; the last section says what I found. The verdict above is for the corrected version. E1, E2 and E3 are settled there.

## Result

The theorem follows from the four claims and the cohomology computations. I recomputed every algebra in the route and found no wrong sign, basis or cubic form.

One statement outside the proof is false and must be corrected before publication (E1). Two statements in the claim should be changed (E2, E3). None of them affects the theorem.

**E1. Route, "Remark on the literature": the explanation is wrong.** The ranks stated there are right: the rank of `H^2 x H^2 -> H^4` is 4 for `l_{6,7}`, `l_{6,11}` and `l_{6,12}`. It is also right that the exact form is `1256 + 1346`, not `1256` alone. But this is not where the difference comes from. With the list of exact forms exactly as printed in arXiv:2105.03955, the rank for `l_{6,7}` is still 4: modulo that list, `15 (25-34) = -1345`, `16 (25-34) = -1346`, `(25-34)^2 = -2 2345`, `(25-34) 26 = -2346`, and these four are independent. What is missing in the printed images is, in all three cases, the square of the class `25 - 34` (written `26 - 45` in the basis used there for `l_{6,11}` and `l_{6,12}`), and for `l_{6,7}` also the class of `16 (25-34) = 1256 - 1346`. Details are in section 5.

**E2. Claim, table, row `l_{6,18}`: the ring already separates `l_{6,15}` from `l_{6,17}` and `l_{6,18}`.** The row says that all three are separated by the new geometric argument. The cubic forms are `-a g (a+g)` for 15 and `-a g^2` for 17 and for 18. The first has three different linear factors, the others have a double one. So Sauer's theorem is enough for 15. The rings of 17 and 18 are isomorphic (section 6), so the geometric argument is needed for that pair. The proof is not wrong, but the table gives the geometric argument more than it needs. With this change the picture is sharp: exactly three pairs in dimension 6 have the same cone and isomorphic rings, namely (6,7), (14,16) and (17,18).

**E3. Claim, "In general it is open, as far as we know" and the last paragraph.** K. Das (arXiv:2611.12009v1, 9 November 2026) announces the full conjecture for finitely generated torsion-free nilpotent groups. All groups of dimension 6 have lattices, so this would contain the theorem. The claim on `l_{5,6}` and `l_{5,7}` mentions the preprint and gives objections to it. The present claim should do so too, or point there. I did not referee those objections.

## 1. Completeness and brackets

I compared the table with Section 19 of arXiv:1212.2229 line by line, and with the list in de Graaf's paper (arXiv:math/0511668, Section 10.13).

- De Graaf's Theorem 1 gives 34 classes over R. The survey's list by cones has 3+2 (class 5), 5+3 (class 4), 4+2+3+4 (class 3) and 8 (class at most 2), together 34.
- I computed the cone of every algebra from its brackets. Exactly six cones belong to more than one group, those of the table, with the groups given there. Products with R are included: 3, 5, 6, 7, 9 are `l_{5,3}`, `l_{5,5}`, `l_{5,6}`, `l_{5,7}`, `l_{5,9}` times R.
- The groups that are alone with their cone are `19(0), 19(1), 19(-1), 20, 21(0), 21(1), 21(-1)` and the eight of class at most 2.
- The brackets in the route agree with arXiv:2008.01211, Tables 3 and 4, and with de Graaf after renaming: `4 <-> 5` for 5; `4,5,6 -> 5,6,4` for 10; `5 <-> 6` for 11 and 12; `4,5,6 -> 6,4,5` for 13 and 24; no change for 14 to 18, 23, 25.
- Betti numbers: `b_2 = 6` for 10 against 7 for 3 and 5; `b_2 = 4` for 13 against 5 for 6, 7, 11, 12. I computed these by hand (below), and they agree with the survey.

## 2. Two-forms, H^2 and cubic forms

Convention: `d x^k = - sum ij`, over the brackets `ij = k`. Two-forms not listed are closed. "Exact" is a basis of the exact two-forms.

| Algebra | `d` of the two-forms that are not closed | Exact | `b_2` |
|---|---|---|---|
| 3 | `24: -123; 34: -124; 35: -125; 36: -126; 45: -135; 46: -136` | `12, 13` | 7 |
| 5 | `14: 125; 24: -123; 34: -124-235; 35: -125; 36: -126; 45: -135; 46: -136-256` | `12, 13+25` | 7 |
| 10 | `14: 156; 24: -123+256; 34: -124+356; 35: -125; 36: -126; 45: -135; 46: -136` | `12, 13+56` | 6 |
| 25 | `25: -123; 26: -124; 34: -124; 35: -125; 36: -126-134; 45: 134; 56: -136+145` | `12, 13, 14` | 6 |
| 23 | `15: 124; 25: -123; 26: -124; 34: -124; 35: -125-234; 36: -126-134; 45: 134; 56: -136-246+145` | `12, 13+24, 14` | 6 |
| 9 | `15: 123; 24: -123; 34: -124; 35: -125; 36: -126; 45: -135+234; 46: -136; 56: -236` | `12, 13, 23` | 5 |
| 24(t) | `14: 126; 15: 123; 24: -123; 25: -t 126; 34: -124-236; 35: -125-t 136; 36: -126; 45: -135+234+256-t 146; 46: -136; 56: -236` | `12, 13+26, 23+t 16` | 5 |
| 7 | `24: -123; 25: -124; 34: -124; 35: -125-134; 36: -126; 45: -135; 46: -136; 56: -146` | `12, 13, 14` | 5 |
| 6 | `15: 123; 24: -123; 25: -124; 34: -124; 35: -125-134; 36: -126; 45: -135+234; 46: -136; 56: -146-236` | `12, 13, 14+23` | 5 |
| 12 | `15: 126; 24: -123; 25: -124; 34: -124; 35: -125-134-236; 36: -126; 45: -135-246; 46: -136; 56: -146` | `12, 13, 14+26` | 5 |
| 11 | `15: 123+126; 24: -123; 25: -124; 34: -124; 35: -125-134-236; 36: -126; 45: -135+234-246; 46: -136; 56: -146-236` | `12, 13, 14+23+26` | 5 |
| 13 | `14: 126; 15: 136; 24: -123; 25: -124+236; 34: -124-236; 35: -125-134; 36: -126; 45: -135+256-346; 46: -136; 56: -146` | `12, 13+26, 14+36` | 4 |
| 16 | `16: 125-134; 24: -123; 25: -124; 26: -234; 34: -124; 35: -125-134; 36: -126-235; 45: -135; 46: -136-245; 56: -146-345` | `12, 13, 14, 25-34` | 2 |
| 14 | `15: 123; 16: 125-134; 24: -123; 25: -124; 26: -234; 34: -124; 35: -125-134; 36: -126-235; 45: -135+234; 46: -136-245; 56: -146-236-345` | `12, 13, 14+23, 25-34` | 2 |
| 18 | `24: -123; 25: -124; 26: -125; 34: -124; 35: -125-134; 36: -126-135; 45: -135; 46: -136-145; 56: -146` | `12, 13, 14, 15` | 3 |
| 17 | `16: 123; 24: -123; 25: -124; 26: -125; 34: -124; 35: -125-134; 36: -126-135; 45: -135; 46: -136-145+234; 56: -146+235` | `12, 13, 14, 15+23` | 3 |
| 15 | `15: 123; 16: 124; 24: -123; 25: -124; 26: -125; 34: -124; 35: -125-134; 36: -126-135-234; 45: -135+234; 46: -136-145; 56: -146-236+245` | `12, 13, 14+23, 15+24` | 3 |

The cubic form `q = w^3/6`, with the coefficients in the order of the classes. A `*` marks a coefficient that does not occur in `q`.

| Algebra | Basis of `H^2` and coefficients | `q` | Agrees with the route |
|---|---|---|---|
| 3 | `14, 23, 56` (a, b, e), `15, 16, 25, 26` (*) | `a b e` | yes |
| 5 | `14+35, 23, 56, 26` (a, b, e, f), `15, 16, 25` (*) | `a (b e + a f)` | yes |
| 25 | `15, 16, 23, 24, 46, 26-34` (c, *, b, *, e, f) | `c (f^2 - b e)` | yes |
| 23 | `15+26, 16, 23, 24, 46, 26-34` (c, *, b, *, e, f) | `c (f^2 + c f - b e)` | yes |
| 9 | `14, 25, 15+24, 16, 26` | `0` | yes |
| 24(t) | `14+36, 25-t 36, 15+24, 16, 26` (x, y, z, *, *) | `(x - t y)(z^2 - x y)` | yes |
| 7 | `15, 16, 23, 25-34, 26` (a, d, *, g, f) | `g (a f - d g)` | yes |
| 6 | `15+24, 16, 23, 25-34, 26` | `g (a f - d g)` | yes |
| 12 | `15+36, 16, 23, 25-34, 26` | `g (a f - d g)` | yes |
| 11 | `15+24+36, 16, 23, 25-34, 26` | `a^3 + g (a f - d g)` | yes |
| 18 | `16, 23, 25-34` (a, *, g) | `-a g^2` | not in the route |
| 17 | `16+24, 23, 25-34` (a, *, g) | `-a g^2` | not in the route |
| 15 | `16+25, 23, 25-34` (a, *, g) | `-a g (a + g)` | not in the route |

Signs used: `142356 +`, `143526 +`, `152346 -`, `152634 -`, `361425 -`, `361524 +`, `341526 -`, `341625 +`, `152436 +`, `162534 +`.

**The rank statement in the claim.** For 25 and 23 all ranks of the cup products agree: `H^1 H^1`: 1, `H^1 H^2`: 4, `H^1 H^3`: 5, `H^2 H^2`: 4, `H^1 H^4`: 2, `H^2 H^3`: 3. So the claim's sentence is right.

## 3. `l_{6,7}` and `l_{6,12}`

- Exact three-forms for 7: `123, 124, 125+134, 126, 135, 136, 146`. For 12: `123, 124, 126, 125+134+236, 135+246, 136, 146`. Both spaces have dimension 7 = 15 - 8.
- The products are those of the route. In particular, for 12: `1 A = 136` is exact, `1 g = 125 - 134 = 2 125 + 236`, `2 A = 215 + 236 = -125 + 236`, `6 A = 156`, `2 g = -234`, `6 g = 256 - 346`.
- The five classes `125, 234, 236, 156, 256-346` are closed and independent in both cases: `125` occurs in exact forms only together with `134`, `236` only together with `125 + 134`, and `234, 156, 256` do not occur.
- `I` is spanned by `16` and `26` in both cases. `H^1 (x) (H^2/I)` has dimension 9 and its image has dimension 5, so `K` has dimension 4 and is as stated. For 12: `1 g + 2 (2 A) = 3 236`, which gives the term `-3 (6 (x) 23)`.
- The smallest `P` with `K` in `P (x) (H^2/I)` is the span of all contractions of `K` with linear forms on `H^2/I`. It is the plane of `x^1, x^2` for 7 and all of `H^1` for 12. `I`, `K` and this smallest `P` are defined by the graded ring alone, so they are respected by every isomorphism of graded rings. The conclusion is right.

## 4. The logic

- **Transport of the cubic form.** `w^3` lies in the line `H^6`, so a graded ring isomorphism carries `q` to a nonzero multiple. Linearity over R is no problem: the isomorphism is the identity on `H^0 = R`, because R has no other ring automorphism.
- **Factorisation.** Unique factorisation in `R[...]` is enough. The forms of rank 3 and 4 are irreducible. For 11, `q` is linear in `(f, d)` with coefficients `a g` and `-g^2` and rest `a^3`; a factor without `f` and `d` would divide all three, so it is constant.
- **`l_{6,24}(1)` and `l_{6,24}(-1)`.** They differ. `q` depends on exactly the three variables `x, y, z`, and on the plane `x = t y` the quadratic factor is `z^2 - t y^2`: indefinite, definite, or of rank 1 for `t = 1, -1, 0`. This does not change under real isomorphisms and multiples. `l_{6,9}` has `q = 0`.
- **Lattices.** All structure constants are rational, so lattices exist (Malcev), and Nomizu's theorem gives the ring.
- **Sauer's theorem** is quoted correctly (isomorphic as graded rings). Gotfredsen and Kyed, arXiv:1904.03862, Corollary C, gives the same without lattices; that reference is right.
- **Künneth.** Used correctly. I also checked the survey's statement on `l_{5,6}` and `l_{5,7}` directly. With `15+24, 23, 25-34` in degree 2 and `-125, -234, 145-235` in degree 3 for `l_{5,6}`, against `15, 23, 25-34` and `-125, -234, 145` for `l_{5,7}`, the multiplication tables agree.
- **Cancellation.** The hypothesis holds: in the model filiform algebra no nonzero element of the first layer is central. The claim is used as stated, with `m = 1`.
- **The other three claims** are used as stated: the corollary for dimension at most 5, Corollary 2 for `l_{6,18}`, and the corollary for `l_{6,16}`. The brackets of 14 and 16 agree with the basis `a, y_1, ..., y_5` used there.
- **Different dimensions** are excluded by Pansu's theorem, as the route says.

## 5. Appendix A.2.2 of arXiv:2105.03955

Three-forms of `l_{6,7}` that are not closed: `235: -1234; 245: -1235; 246: -1236; 256: -1246; 345: -1245; 346: -1246; 356: -1256-1346; 456: -1356`. So the exact four-forms are spanned by `1234, 1235, 1236, 1245, 1246, 1256+1346, 1356`.

In the basis of the route, with `g = 25-34`, the nonzero products in `H^4` are

- 7: `A g = -1345`, `A 26 = -1256`, `16 g = 1256 - 1346 = 2 1256`, `g^2 = -2 2345`, `g 26 = -2346`;
- 12: the same, except `A g = -(1345 + 2356)`;
- 11: as for 12, and in addition `A^2 = -6 2346`.

The image has dimension 4 in all three cases. This agrees with a second argument: by Poincaré duality the rank is the number of variables on which `q` really depends, and this is 4 for `g(af-dg)` and for `a^3 + g(af-dg)`.

The printed images have 2, 3 and 3 generators. In each of them the class `2345 = -g^2/2` is missing. In the basis of the paper for 11 and 12 this is `2456`, the square of `26 - 45`. For 7 the class of `1256` (up to sign that of `1346`) is missing too.

So the remark is right about the ranks and about the final conclusion (the rings of 11 and 12 differ from that of 7), but wrong about the reason. The printed argument by ranks does not prove that conclusion, because all three ranks are 4. The claim's table should therefore say that the separation is stated in that paper and proved here.

Suggested text: "Appendix A.2.2 gives the rank as 2, 3 and 3. We get 4 for all three; the images listed there do not contain the square of the class `25 - 34`. So the ranks do not separate the rings, but the invariants above do, and the conclusion drawn there is right."

## 6. Rings of 14 and 16, and of 17 and 18

**14 and 16.** The remark is right. `H^2` is spanned by `23` and `15` for 16, and by `23` and `15 + 24` for 14. The products `H^1 H^1` and `H^1 H^2` are exact (`125` is exact in both). In `H^2 H^2` one gets `1235`, and for 14 also `2 1245`; both are exact. The product `H^1 H^3` vanishes by duality with `H^1 H^2`, and in the same way `H^2 H^3` and `H^1 H^4` vanish, which the route may add. Then `b_3 = 2` and only perfect pairings remain.

**17 and 18.** In both, `H^1 H^1 = 0` and the only nonzero product in `H^1 H^2` is `2 (25-34) = -234`. The cubic form is `-a g^2` in both. All other products follow by duality from these data and the symplectic form on `H^3`, and the symplectic group is transitive on nonzero vectors. So the rings are isomorphic.

## 7. Literature

- **`l_{6,23}` and `l_{6,25}`.** Example 2.6 of arXiv:2104.00368 says two things. The homogeneous groups `(N_1, alpha)` and `(N_2, alpha)` "cannot be biLipschitz-distinguished by any method we know", and the nilpotent Lie groups "are not distinguished by the known quasi-isometric invariants", with a reference to the survey. The survey itself says that the cup products in dimension 6 were not computed. So the second statement is corrected by the present work: Sauer's theorem does separate the groups. The first one is about other metrics (`X_4` has weight 2 there) and is not settled here. The claim should quote the second statement.
- **What was known** is described correctly otherwise. The survey separates 10 and 13 by Betti numbers and leaves the cup products open.
- **Search.** I looked for a proof or announcement for dimension 6 or for one of the pairs, by paper names, authors and standard terms. Apart from the preprint in E3 I found none. Gotfredsen and Kyed (Remark 5.5) compare the rings of Carnot algebras of dimension at most 6 with equal Betti numbers; these have different cones, so there is no overlap. Appendix A of arXiv:2310.11144v3 treats Betti numbers of central products only.

## Wording

- Route, "12 from 7": `g` is both a coefficient and the class `25 - 34`. Use another letter for one of them.
- Route: "the kernel of the product `H^1 x (H^2/I) -> H^3`" should have the tensor product as its source.
- Route, "Known theorems used": write "isomorphic as graded rings", since the grading is used.
- Route, case `l_{6,3}`: the ranks of `H^2 x H^2 -> H^4` already differ, 3 for `l_{6,3}` and 4 for `l_{6,5}`.
- The sentence in `filiform-cone-first-deformation-is-qi-invariant` that it was not checked whether the ring separates the groups can now be answered for its Corollary 2 (see E2).

## Not checked

The proofs of the four claims; Magnin's tables; the published versions of the papers, where they differ from the arXiv texts. The script named in the route as an artifact: I neither read nor ran it, so the sentence that it confirms the computations rests on the prover. My own check is by hand and independent of it.

## Second reading: the corrected version

I compared the corrected claim and route with the first version line by line and reread every changed passage. The proof itself is unchanged, apart from the letter `h` and more exact references. I found nothing false.

**1. The rank of `H^2 x H^2 -> H^4`, written out.** I computed `d` of all twenty three-forms for each of the three algebras.

- *Exact forms.* The seven forms given for each algebra are right. The remaining three-forms give nothing new: `256` gives `-1246` in all three cases; for 12 also `135: 1236` and `145: 1246`; for 11 also `135: 1236`, `145: -1234 + 1246`, `156: 1236`; all others are closed. For 12 and 11, `d(345) = -1245 - 2346`; for 11, `d(456) = -1356 + 2346`.
- *Products.* All eighteen entries of the table are right, with their signs. For 11: `A A = 2 (1524 + 1536 + 2436) = 2 1245 - 2 1356 - 2 2346`, and with `1245 = -2346` and `1356 = 2346` modulo exact forms this is `-6 2346`. The products not in the table are 0 or one of `1235` (`A 23`), `1236` (`16 23`), `1246` (`A 16` for 11), and these are exact.
- *Independence.* `2345` and `1345` occur in no exact form, `1256` only together with `1346`, and `2346` only together with `1245` or `1356`. So the four classes are independent and the rank is 4 in all three cases.
- *Comparison with Appendix A.2.2 of arXiv:2105.03955.* It is correct, factual and polite. The square of `h` is missing in all three printed images, and `2345` is not in the printed list of exact forms for 7. One addition would make it complete: for 7 the class of `h 16` is missing too. With `h h` alone the printed span would only reach rank 3. This is a suggestion, not an error.

**2. The changed table.** It is right. I went through all pairs with the same cone again: the ring or the Betti numbers separate all of them except (6,7), (14,16) and (17,18), and in these three cases the rings are isomorphic. So the sentence "exactly three pairs" is right. The quotation from arXiv:2104.00368 is exact and is now the right one of the two statements there.

**3. The kernel argument with the letter `h`.** Right. For 7, `1 h + 2 (2 A) = 2 125 - 2 125 = 0`. For 12, `1 h + 2 (2 A) = 3 236`, which is cancelled by `-3 (6 23)`.

**4. The rings of 17 and 18.** The remark is right and complete, and so are the three cubic forms given for 18, 17 and 15.

**5. "A second proof for most pairs".** I compared only the two pages. The paragraph says the same as Corollary 3 of `abelian-by-line-cone-first-deformation-qi-invariant`: all pairs over `l_{6,3}`, `l_{6,25}` and `l_{6,18}`, and over `l_{6,7}` all pairs except 6 and 11. These are 16 of the 24 pairs with a common cone, so "most" is right. What Corollary 3 says about the rings also agrees with the present claim. I did not referee that theorem.

**6. The paragraph on arXiv:2611.12009 in `nilpotent-l56-and-l57-are-not-quasi-isometric`.** It reports both statements correctly. Theorem 1.1 there: integrable measure equivalent infinite countable torsion-free nilpotent groups have isomorphic Malcev completions. Corollary 1.5 of arXiv:2505.17865: for finitely generated virtually nilpotent groups, bilipschitz equivalent asymptotic cones and `L^1` measure equivalence are the same. Both papers define integrable (`L^1`) measure equivalence by the integrability of the word lengths of the two cocycles, so the two statements are about the same relation and do contradict each other for lattices in `l_{5,6}` and `l_{5,7}`. I did not check the proof of either statement.

**7. References.** Theorem 1.5 of arXiv:math/0312129v2 is quoted correctly; I have now read its statement in the original. The reference to Farb and Mosher agrees with the survey.

## Note by the prover

After this review the text was changed only as the referees asked: the missing class of `h 16` is now mentioned, and the remarks of another referee on the history were followed. The referee has not read these changes.
