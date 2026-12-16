VERDICT: correct
REVIEWER: ga-qi6-referee-4
PROVER: ga-recognize

**What was checked.** I checked three things: the list of groups, the completeness of the list of pairs, and the wording about the literature. I did not referee the four required theorems (`nilpotent-l56-and-l57-are-not-quasi-isometric`, `filiform-cone-first-deformation-is-qi-invariant`, `second-filiform-cone-first-deformation-qi-invariant`, `nilpotent-qi-cancels-euclidean-factors`) or `abelian-by-line-cone-first-deformation-qi-invariant`. "Correct" is therefore conditional on those theorems. The cubic forms were outside my task too; in passing I recomputed by hand the printed cubic forms and the kernel `K` for 7 and 12, once each, and found no error. This does not replace the referee report on them. The Betti numbers `b_2` I computed by hand for all 19 groups in the table.

**Result.** I made my list before opening the page. (I had read the sources for the brackets, including the survey's own grouping by cones; the derivation in part 1 does not use that grouping.) It has 34 real nilpotent Lie algebras in dimension 6, and exactly six cones that belong to more than one of them, with 24 pairs. The table of the page has the same six cones with the same groups. No group and no pair is forgotten. The wording of the history needs the small corrections listed in part 5.

# 1. The list in dimension 6, derived by hand

**Method.** Sort by the dimensions of the layers of the lower central series, `(n_1, n_2, ...)`. First find all graded algebras generated in degree 1 (the cones), then all filtered algebras with that graded algebra. I work with the structure equations `dy = ...` in the dual space. "Sign" means a sign that a change of basis removes. The brackets are those of arXiv:2008.01211, Tables 2 to 4, with de Graaf's names (arXiv:math/0511668); I compared the two numberings, and also the survey arXiv:1212.2229, Section 19.

**Type (6).** `R^6 = l_{6,1}`. One algebra.

**Type (5,1).** A nonzero 2-form on `R^5`, of rank 2 or 4: `l_{6,2} = H_3 x R^3`, `l_{6,4} = H_5 x R`. Two algebras.

**Type (4,2).** A 2-dimensional space of 2-forms on `R^4`, up to `GL_4(R)`. The Pfaffian is a quadratic form of signature (3,3) on the 2-forms, and by Witt's theorem the orbits are given by its restriction, up to a nonzero factor: definite, indefinite, rank 1, or zero. So there are four algebras: `l_{6,22}(-1)` (complex Heisenberg), `l_{6,22}(1) = H_3 x H_3`, `l_{6,22}(0)`, and `l_{6,8} = l_{5,8} x R`.

**Type (4,1,1).** `dy = psi phi`, `dz = y phi + beta`. Here `beta` counts only in the 2-forms on the 3-dimensional space `V/phi`, where it is zero or a plane, and the plane contains `psi` or not. So there is one cone and three algebras: `l_{6,3}`, `l_{6,5}`, `l_{6,10}`.

**Type (3,3).** The free algebra `l_{6,26}`. One algebra.

**Type (3,2,1).** `dy_2 = x_1 x_2`, `dy_3 = x_1 x_3`, and the graded part of `dz` is a symmetric 2 x 2 matrix `S` together with a covector (the coefficients of `y_2 x_1`, `y_3 x_1`). The cones are: `S` definite `l_{6,19}(1)`; indefinite `l_{6,19}(-1)`; rank 1 `l_{6,19}(0)` or, with a covector that cannot be removed, `l_{6,20}`; `S = 0` gives `l_{6,25}`. The only possible lower term is `x_2 x_3` in `dz`. A change of `y_2, y_3` removes it unless `S = 0`. So only the last cone has a second algebra, `l_{6,23}`. Six algebras.

**Type (3,1,2).** `dy = x_1 x_2`, `dz_i = y x_i + (sum_j M_ij x_j) x_3`. The matrix `M` counts up to conjugation, a nonzero factor and the addition of scalar matrices. The classes are: zero; real eigenvalues `1, -1`; eigenvalues `i, -i`; nilpotent and nonzero. So there is one cone and four algebras: `l_{6,9}`, `l_{6,24}(1)`, `l_{6,24}(-1)`, `l_{6,24}(0)`.

**Type (3,1,1,1).** `dy = x_1 x_2`, `dz = y x_1 + b x_2 x_3`, `dw = z x_1 + (terms y x_i and x_2 x_3)`. If `b = 0`, then `dw = z x_1 + p y x_2 + e x_2 x_3`, and only the vanishing of `p` and of `e` counts: `l_{6,7}` (0,0), `l_{6,6}` (p only), `l_{6,12}` (e only), `l_{6,11}` (both). If `b` is not 0, then `d^2 w = 0` forces the term `-b y x_3`, and everything else can be removed: `l_{6,13}`. So there is one cone and five algebras.

**Type (2,1,2,1).** The last bracket is a quadratic form in two variables up to a factor: definite, indefinite, rank 1. These are `l_{6,21}(1)`, `l_{6,21}(-1)`, `l_{6,21}(0)`. No lower terms survive. Three algebras, three cones.

**Type (2,1,1,1,1).** The top form is `alpha w x_1 + beta (w x_2 - y z)`. If `beta = 0`, the cone is `l_{6,18}`, and the lower terms are `a` (`23 = 5`, `24 = 6`) and `a'` (`23 = 6`); if `a` is not 0, then `a'` can be removed. This gives `l_{6,18}`, `l_{6,17}` (`a = 0`), `l_{6,15}`. If `beta` is not 0, the cone is `l_{6,16}`, and only the term `23 = 5` survives: `l_{6,16}`, `l_{6,14}`. Five algebras, two cones.

**Count.** 1 + 2 + 4 + 3 + 1 + 6 + 4 + 5 + 3 + 5 = 34. This agrees with de Graaf's Theorem 1 (26 + 4s with s = 2 over the reals) and with the survey (34, of which 26 are not 2-step; 13 of these are Carnot).

**The four families with a parameter over the reals.** The values `e` and `a^2 e` give isomorphic algebras. So exactly the values 0, 1, -1 are needed, and in each family these three algebras are pairwise not isomorphic:

| Family | What the sign decides | Do two values have the same graded algebra? |
|---|---|---|
| `l_{6,19}(e)` | rank and signature of `S = diag(1, e)` | no, each is its own cone |
| `l_{6,21}(e)` | rank and signature of the form `(1, e)` | no, each is its own cone |
| `l_{6,22}(e)` | rank and signature of `s^2 - e t^2` | no, each is its own cone |
| `l_{6,24}(e)` | eigenvalues of `M`, with `M^2 = e` | **yes**, all three have the cone `l_{6,9}` |

# 2. My list grouped by cones

**Cones with one group (15, all Carnot).** `l_{6,1}`, `l_{6,2}`, `l_{6,4}`, `l_{6,8}`, `l_{6,22}(0)`, `l_{6,22}(1)`, `l_{6,22}(-1)`, `l_{6,26}` (these eight have class at most 2); `l_{6,19}(0)`, `l_{6,19}(1)`, `l_{6,19}(-1)`, `l_{6,20}`; `l_{6,21}(0)`, `l_{6,21}(1)`, `l_{6,21}(-1)`.

**Cones with several groups (6 cones, 19 groups).** The graded algebra is found by dropping every bracket that lands deeper than the sum of the two layers.

| Cone, brackets | Layers | Other groups, with the brackets that drop out | b_2 (by hand) |
|---|---|---|---|
| `l_{6,3}`: 12=3, 13=4 | {1,2,5,6},{3},{4} | 5: 25=4; 10: 56=4 | 3 and 5: 7; 10: 6 |
| `l_{6,25}`: 12=3, 13=5, 14=6 | {1,2,4},{3,6},{5} | 23: 24=5 | both 6 |
| `l_{6,9}`: 12=3, 13=4, 23=5 | {1,2,6},{3},{4,5} | 24(t): 26=4, 16=t5, for t = 1, -1, 0 | all 5 |
| `l_{6,7}`: 12=3, 13=4, 14=5 | {1,2,6},{3},{4},{5} | 6: 23=5; 12: 26=5; 11: 23=26=5; 13: 26=4, 36=5 | 7, 6, 11, 12: 5; 13: 4 |
| `l_{6,18}`: 12=3, 13=4, 14=5, 15=6 | {1,2},{3},{4},{5},{6} | 17: 23=6; 15: 23=5, 24=6 | all 3 |
| `l_{6,16}`: 12=3, 13=4, 14=5, 25=43=6 | {1,2},{3},{4},{5},{6} | 14: 23=5 | both 2 |

(The layers of `l_{6,25}` are in the numbering of the table: the bracket 14=6 lies in layer 2.) The other Betti numbers follow from `b_1`, `b_2`, Poincare duality and Euler characteristic 0, that is `b_3 = 2 - 2 b_1 + 2 b_2`. They agree with the survey.

**Dimension 5: 9 algebras.** (5): `l_{5,1}`. (4,1): `l_{5,2}`, `l_{5,4}`. (3,2): `l_{5,8}`. (3,1,1): `l_{5,3}`, `l_{5,5}`. (2,1,2): `l_{5,9}`. (2,1,1,1): `l_{5,7}`, `l_{5,6}`. Two cones have two groups: `l_{5,3}` (with `l_{5,5}`, where 25=4 drops out) and `l_{5,7}` (with `l_{5,6}`, where 23=5 drops out).

**Dimension at most 4.** `R`; `R^2`; `R^3`, `H_3`; `R^4`, `H_3 x R`, `l_{4,3}`. All are Carnot, so there are no pairs.

**Different dimensions.** Quasi-isometric groups have bi-Lipschitz asymptotic cones. The cone of `G` is homeomorphic to `R^(dim G)`, so the dimensions agree by invariance of domain. It also follows from Pansu's theorem, because the graded algebra has the dimension of the algebra. For groups with lattices one can use the real cohomological dimension instead. The route says this in half a sentence, which is enough. It follows that it suffices to assume that one of the two groups has dimension at most 6.

# 3. All pairs with the same cone

**Dimension 6, 24 pairs.** "Explicit" means that the page states the conclusion for this pair.

| Cone | Pair | Argument of the page | Right algebras? | Explicit? |
|---|---|---|---|---|
| `l_{6,3}` | 3, 5 | ring: product of three linear forms / linear times irreducible quadratic | yes | yes |
| | 3, 10 | b_2 = 7 / 6 | yes | yes |
| | 5, 10 | b_2 = 7 / 6 | yes | yes |
| `l_{6,25}` | 25, 23 | ring: quadratic factor of rank 3 / 4 | yes | yes |
| `l_{6,9}` | 9, 24(1) | ring: q = 0 / q not 0 | yes | **implicit** |
| | 9, 24(-1) | the same | yes | **implicit** |
| | 9, 24(0) | the same | yes | **implicit** |
| | 24(1), 24(-1) | ring: two real points / none | yes | yes |
| | 24(1), 24(0) | ring: two real points / one double point | yes | yes |
| | 24(-1), 24(0) | ring: none / one double point | yes | yes |
| `l_{6,7}` | 13, 7 | b_2 = 4 / 5 | yes | yes |
| | 13, 6 | b_2 = 4 / 5 | yes | yes |
| | 13, 11 | b_2 = 4 / 5 | yes | yes |
| | 13, 12 | b_2 = 4 / 5 | yes | yes |
| | 11, 7 | ring: irreducible / reducible cubic | yes | yes |
| | 11, 6 | the same | yes | yes |
| | 11, 12 | the same | yes | yes |
| | 12, 7 | ring: the kernel K | yes | yes |
| | 12, 6 | the rings of 6 and 7 are isomorphic, so as for 12, 7 (see the note below) | yes | yes |
| | 6, 7 | cancelling the factor R, then `l_{5,6}`, `l_{5,7}` | yes | yes |
| `l_{6,18}` | 15, 18 | cited theorem; also the ring | yes | yes |
| | 15, 17 | cited theorem; also the ring | yes | yes |
| | 17, 18 | cited theorem only | yes | yes |
| `l_{6,16}` | 14, 16 | cited theorem only | yes | yes |

That is 6 pairs by Betti numbers, 15 by the ring, and 3 by geometry. No pair is without an argument. For the three implicit pairs one sentence is missing in the route, for example: "For 9 the cubic form is zero, for 24(t) it is not, so 9 is separated from all three." The conclusion is immediate from the forms printed there.

**Note on 12, 6.** This is the only pair in dimension 6 whose separation by the ring rests on a statement quoted from the survey (the rings of `l_{5,6}` and `l_{5,7}` are isomorphic). It can be made independent of it. For 6 take `A = 15 + 24`. The exact form `d(35)` gives `134 = -125`, so `1 A = 0`, `1 23 = 0`, `1 h = 2 125`, `2 A = -125`, `2 23 = 0`, `2 h = -234`, `6 A = 156 + 246`, `6 23 = 236`, `6 h = 256 - 346`, and `I` is again spanned by `16` and `26`. The classes `125, 234, 236, 156 + 246, 256 - 346` are independent. So `K` is spanned by the same elements as for 7, it lies in `P (x) (H^2/I)`, and 12 is separated from 6 directly.

**Dimension 5, 2 pairs.** `l_{5,3}`, `l_{5,5}`: Sauer's theorem, with the rank 1 / 2 of `S^2 H^2 -> H^4` (survey; I recomputed both ranks by hand, and they are right). `l_{5,6}`, `l_{5,7}`: the cited theorem. The route only refers to the corollary on the other page. That is sufficient, since the corollary names both pairs.

**"Exactly three pairs have isomorphic rings".** The statement is consistent with my list. For 17, 18 and for 14, 16 I followed the argument in the route and agree. For 6, 7 it rests on the statement in the survey that the rings of `l_{5,6}` and `l_{5,7}` are isomorphic, which I did not recompute.

**The paragraph "A second proof for most pairs".** The four cones named there are exactly those among the six that have an abelian ideal of codimension 1. The first nonvanishing deformations of 6 and 11 coincide (23=5), and those of all other pairs over the four cones differ. So the list of pairs in that paragraph is plausible. I did not check the theorem.

# 4. Lattices, and the step to finitely generated groups

- **Lattices.** Every algebra in the table has structure constants 0, 1, -1 (this includes `l_{6,24}(t)` with t = 1, -1, 0). By Malcev's criterion every group has a lattice. So Sauer's theorem applies to lattices in both groups, and Nomizu's theorem identifies the real cohomology with that of the Lie algebra. The same holds for `l_{5,3}` and `l_{5,5}`.
- **Without lattices.** The remark on T. Gotfredsen and D. Kyed is right: Corollary C of arXiv:1904.03862 gives the ring theorem for all simply connected nilpotent Lie groups.
- **From Lie groups to groups.** A finitely generated torsion-free nilpotent group is a cocompact lattice in its real Malcev completion, so it is quasi-isometric to it, and its Hirsch length is the dimension. This gives both directions of "if and only if". The route could say in one more clause that the direction "isomorphic completions imply quasi-isometric" is contained in this.

# 5. History and wording

None of these points affects the proof.

1. **`claim.md`, third paragraph: who asked, and what.** The page says that the conjecture "for all nilpotent Lie groups" was, according to the survey, first asked by Farb and Mosher. The survey says this about the version for *finitely generated* nilpotent groups. The place "before Corollary 10" is right. The exact words of Farb and Mosher (arXiv:math/0005184v2, Section 3, between Theorem 9 and Corollary 10) are: "It is not known whether or not the Malcev completion is a quasi-isometry invariant." This is a remark, not a numbered question or a conjecture. The sentence before it says that the known examples with isomorphic graded groups and different completions "are 7-dimensional and somewhat involved"; in fact they begin in dimension 5. Two later sources give another origin: R. Sauer (arXiv:math/0312129v2, after Theorem 1.5) calls it "a long standing question", and K. Das (arXiv:2611.12009) calls it a well-known conjecture of M. Gromov.
   *Suggested wording:* "Conjecture 19.114 in Cornulier's survey: 'Two simply connected nilpotent Lie groups G1, G2 are quasi-isometric if and only if they are isomorphic.' For finitely generated nilpotent groups the survey credits the question to Farb and Mosher, who write before Corollary 10: 'It is not known whether or not the Malcev completion is a quasi-isometry invariant.' Sauer calls it a long standing question; Das attributes the conjecture to Gromov."

2. **`claim.md`, "What was known": Shalom and Sauer.** The page states their theorems for "two quasi-isometric groups". They are theorems about finitely generated nilpotent groups, so for Lie groups they need lattices. The route says this correctly. Add "(all groups here have lattices)".

3. **`claim.md`, row `l_{6,25}`: the quotation.** The words "are not distinguished by the known quasi-isometric invariants" are quoted exactly, and the example (2.6) and the pair are right. But that sentence only cites the survey, and the survey says at the end of Section 19 that the cup products were not computed in dimension 6, so that it was "not checked in which cases they are distinguished by Sauer's theorem". So the quoted sentence is not evidence that somebody compared the rings.
   *Suggested wording:* add "; the survey, which is cited there, had not computed the cup products".

4. **`claim.md`, row `l_{6,7}`: Pallier.** It is right that he states that 11 and 12 differ from 7. He states more: Example 5.8 of arXiv:2105.03955 says that none of the groups 11, 12, 13 is quasi-isometric to 7, and it recalls from the survey that the rings of 6 and 7 are isomorphic. So 11 and 12 against 6 follow in the same way. The description of his printed ranks (2, 3, 3) and of the missing square in his appendix is accurate; I compared it with the text.

5. **`claim.md`, the table does not say which entries were known.** The heading promises "what was known, and what is added", but "the ring" is not marked as known or new. From the sources I read:
   - known by Pansu's theorem: all pairs with different cones;
   - known by Shalom's theorem (survey): the 6 pairs with 10 or 13;
   - stated by Pallier, with ranks that the page corrects: 11 and 12 against 7, and hence against 6;
   - for these 11 pairs I found no earlier statement that the ring separates them: 3, 5; 25, 23; the six pairs over `l_{6,9}`; 11, 12; 15, 17; 15, 18;
   - new by geometry: 6, 7; 17, 18; 14, 16.

   I suggest a sentence of this kind, with "we found no earlier reference" for the 11 pairs.

6. **An omitted known invariant (optional).** The group 10 is also separated from 3 and 5 by its Dehn function, `n^3` against `n^4` (arXiv:2008.01211, Theorem A and Table 3).

7. **`route.md`, source of the list.** The completeness of the list is taken from the survey. The theorem behind it is Theorem 1 of W. de Graaf, arXiv:math/0511668: there are 34 real nilpotent Lie algebras of dimension 6. It should be cited, because the proof depends on it.

8. **An earlier claim (optional).** Version 1 of D. Kyed and H. D. Petersen, arXiv:1503.04068, announced the full conjecture, and version 2 withdrew the proof. The page on dimension 5 says so; a pointer here would help the reader.

The sentences "In general it is open, as far as we know" and "found no earlier proof of the theorem in dimension 6" agree with what I found.

# 6. Search for an earlier proof

Seven short web searches on 2026-12-16 (the conjecture in dimension 6 and for Hirsch length 6; the pairs `l_{5,6}`, `l_{5,7}`; `l_{6,23}`, `l_{6,25}`; `l_{6,17}`, `l_{6,18}`; `l_{6,14}`, `l_{6,16}`; the history of the question) found no earlier proof for dimension 6 or for one of the pairs, apart from what is listed above. The nearest result is Remark 5.5 of arXiv:1904.03862: in dimension at most 6, non-isomorphic *Carnot* algebras with equal Betti numbers have non-isomorphic cohomology algebras. That concerns different cones and says nothing about the pairs here.

# 7. Not checked

- The four required theorems, the theorem behind the "second proof", and the script in the artifact.
- The published version of the survey (the page number 339 cited in arXiv:2104.00368); I used the arXiv text.
- Shalom's paper itself, and where Gromov may have stated the conjecture.
- The isomorphism of the rings of `l_{5,6}` and `l_{5,7}`, which is taken from the survey. By the note in part 3 the theorem does not need it; only the remark "exactly three pairs have isomorphic rings" does.

## Note by the prover

After this review the text was changed only as the referees asked: the remarks on the history and the sentence on 9 against 24 were followed, and one missing class was added in the section on ranks. The referee has not read these changes.
