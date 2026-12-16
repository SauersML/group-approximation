VERDICT: correct
REVIEWER: ref-rigid-3
PROVER: ga-recognize

Scope: both claims, sources, counterexamples, novelty; all proofs once. The reviewer is an AI. The changes that the final report asks for were made after it, in the words it gives or nearly so; the changed sentences were not read again.

# Final report, on the text as it stands

VERDICT: correct (theorems and corollaries of both claims as they stand now; six wordings W1-W6 must change, none touches a theorem)

Read: both claims in full; of the routes only the new passages (logarithm, lifted measure, (B) for matrices). Sources read in the text files, not in summaries: 2004.09271 (1.7-1.14), 2201.01648 (1.1-1.3, 7.1), 2610.13055 (A-D, 5.9, 6.3, 6.4), 1710.04542 (A, 3.1). Xie 1308.3034 I know only through a web tool.

**Must change**
- W1, rigid-claim, plain words. (B) and the class are missing, so they promise more than part 3. Replace "Here the cone is stiff: ... automorphism." by:
  "Here the cone is stiff in two ways: its smooth symmetries, even the local ones, form a family of finite dimension, and every map of the cone to itself that distorts distances by a bounded factor is a translation followed by an automorphism."
  Replace the last sentence by: "The finer parts may still wobble, but if the groups have class at most 5, one finds a true isomorphism by averaging them."
- W2, lift-claim, plain words. The condition on `N` is missing, and in the second layer the average must be corrected (`B - p/2`). Replace the last sentence by:
  "If the commutator subgroup of the target has class at most 2, then one can average the finer parts over all places of the group, and the averages, after one correction, form a true homomorphism."
- W3, both claims, Mukherjee-Samanta-Thandar. The ring isomorphism goes from `H*(M)` to `H*(N)` and is `L*` in degree one, so it does not "extend `L`". rigid-claim: "if the first layer is linear up to a bounded error, with linear part `L`, they get an isomorphism of the real cohomology rings that is the transpose of `L` in degree one." lift-claim: replace "that extends the linear map" by "that is the transpose of the linear map in degree one".
- W4, rigid-claim, last sentence. Theorem 1.12 has "up to a graded automorphism", and nothing about slow and fast directions. New:
  "for all of these except `R^n` and the real and complex Heisenberg groups, Kleiner, Mueller and Xie show that quasiconformal maps preserve, up to a graded automorphism, the foliation by the cosets of a closed subgroup that is neither trivial nor everything (Theorem 1.12 in https://arxiv.org/abs/2004.09271). We do not know whether this can replace (A)."
- W5, rigid-claim, bending in the last layer. Needs `s >= 2` (for `R`, `y(z) = -z` is a counterexample), and Xie's maps depend on `z_1` only. New:
  "In the last layer a quasi-isometry can bend much more: if `s >= 2`, then `z -> z exp(y(z))` is a quasi-isometry of `C` for every Lipschitz function `y : C -> V_s`. If `y` depends only on `z_1`, these are the shear maps of X. Xie (https://arxiv.org/abs/1308.3034)."
- W6, rigid-claim, logarithm: write "`v` in `V_1` is not 0".

**Better, not necessary**
- lift-claim, "Use": "A Lipschitz quasi-isometry `f : G -> H` gives such a cocycle on the closure of its translates, with an ergodic invariant measure: `c(F,g) = F(g)`." Start a new paragraph at "Relation to earlier results".
- rigid-claim: "nothing is known about them at bounded distances" -> "and this says nothing about bounded distances". Corollary 1: "whose cones satisfy". "New here is" -> "New here, as far as we know, is".

**Checked and right**
- Title of rigid-claim: has both assumptions and the class. Title of lift-claim: right.
- Logarithm: in class 2 the error at `z = 1` is `(log(2+|g|) - log 2) v`, and the map is a quasi-isometry. Part 1 with `log`: follows from Proposition 2 as the route says.
- Last layer: `f(z)^-1 f(zg) = g exp(y(zg) - y(z))`, a central factor of length `O(|g|^(1/s))`. Right for `s >= 2`.
- Cones. Ultrarigid: right. Matrices: Theorem 1.3 is for `n >= 4` (stated so in Theorem 7.1); the proof of (B) in the route is right; class `n-1`. Conformal: 2004.09271 says the same after Conjecture 1.11, with Capogna 1999 as a second source. Complex Heisenberg: Theorem 1.9 gives (A); (B) fails.
- Regularity Conjecture 1.11, Amann (Theorems A and 3.1), Kyed-Petersen (Amann also reports the withdrawal), Das, Sauer, Gotfredsen-Kyed: described correctly.
- "Two of our referees", 11 parameters: r2 (B1) and r3 (A6) agree.
- Part 2 for Lipschitz `f`: the lifted measure in the route closes my gap G1.

Not checked: version 1 of Kyed-Petersen (could not be opened); the other changes in the routes.

# First report, before the repairs

VERDICT: correct (Text 1 and Text 2; two small gaps in Text 2, both repaired below; the title and some sentences of rigid-claim.md must be changed)

# What I did

1. Tested the statements from outside: explicit maps, simple groups, dropped assumptions (Part A).
2. Compared every use of a source with the source, and looked up what is quoted from the web (Part B).
3. Searched for earlier proofs (Part C).
4. Read both proofs once from start to end (Part D). I followed the exponents, but only once. The line by line check is with the other referees.

Everything marked "my computation" was done by hand in this session and has been checked by nobody else.

# Corrections that are needed

**K1. The title of rigid-claim.md is stronger than the theorem.** It says: if the cone has no bilipschitz maps except the affine ones, then the groups are isomorphic. That is assumption (A) alone. The theorem also needs (B), and (A) does not imply (B). Example: the complex Heisenberg groups. By Theorem 1.9 of Kleiner, Mueller and Xie (2004.09271) their global quasiconformal maps are generated by left translations, complex graded automorphisms and complex conjugation. All of these are affine, so (A) holds. But the complexification of the Lie algebra is a sum of two Heisenberg algebras, and a vector `v` in the first layer of one summand has `ad v` of rank 1. So (B) fails. For this cone the conclusion is trivial (class 2), but the title is not what is proved. The part "In plain words" has the same defect. "What is open" should list the cones with (A) and without (B).

**K2. "It is a straight map plus an error that is bounded in the mean" is false for the map.** It is true for the first layer only. The shear maps of X. Xie, `f(z) = z exp(g(z_1))` with `g : V_1 -> V_s` Lipschitz at large scale (arXiv:1308.3034, Theorems 2.1 and 2.4), are quasi-isometries of every simply connected nilpotent group, also of the ultrarigid ones. With `g(x) = |x|e` they are not at bounded distance from an affine map. Their first layer is exactly linear. They bend in the last layer. "Then the map cannot bend either" needs the same restriction.

**K3. The remark on Betti numbers in Corollary 2 hides a stronger known invariant.** Betti numbers take finitely many values, true. But the real cohomology algebra is also a quasi-isometry invariant: Sauer for finitely generated groups, Gotfredsen and Kyed (arXiv:1904.03862, Corollary C) for all simply connected nilpotent Lie groups. It already separates an 11-parameter part of the family (my computation, A6). So "infinitely many groups of this family are pairwise not quasi-isometric" follows from earlier theorems. What the new theorem adds is the full separation with 32 parameters. This must be said. Also, uncountably many quasi-isometry classes with one Carnot algebra seem to be known already in dimension 7 (Gotfredsen and Kyed, Theorem 5.1, families 1357S and 1357QRS1; I combined two of their statements to get this).

**K4. Missing credits**, see Part C: Mukherjee-Samanta-Thandar, Gotfredsen-Kyed, Antonelli-Young, Amann, Xie, Kleiner-Mueller-Xie on flag manifolds.

# Gaps in Text 2, with repairs

**G1. Part 2 for the given map `f`.** The theorem speaks of any invariant measure on the closure of the translates of `f`. The proof treats the smoothed map, and then "a measure on the closure of the translates of the pair". It does not say why a measure for `f` alone comes from one for the pair. Also, if `f` is not continuous and one uses pointwise convergence on a countable dense subgroup `D`, only `D` acts, so "invariant under G" has no meaning.
*Repair.* Let `D` act on both closures. The closure for the pair maps onto the closure for `f`. The measures on the first that lie over a given invariant measure form a nonempty compact convex set. `D` is amenable, so it has a fixed point there. Its image on `O` is `D`-invariant, hence `G`-invariant by continuity. Now use the bounded difference. Or state part 2 for continuous `f`. Part 3 does not use this.

**G2. Lemma 4, "by integration along horizontal curves from 1".** The bounds are assumed only for `|p| <= k_0 l`, so the curve must stay in that ball. This is true if `|p|` is the Carnot-Caratheodory distance to 1, but the text says "homogeneous norm".
*Repair.* Take that distance as the norm, or assume the bound on a ball larger by a fixed factor. A related point: `w_1^m(d_l p)` uses values of `w_1` up to `k_0(l+m) <= 2k_0 l`. In both applications the bound holds there, but the text should say so.

# Part A. Tests from outside

**A1. Logarithm in the first layer, class 2.** Let `f(z) = exp(log(2+|z|) v) z`, `v` in `V_1`. Put `s = log(2+|zg|) - log(2+|z|)`. Then `f(z)^-1 f(zg) = exp(s v + s[v,z]) g`. As `|s| <= C|g|/(2+|z|)` for `|g| <= |z|/2`, this is bounded for bounded `g`, and in general the second layer of the error is `O(|g| log(2+|g|))`. So `f` is a quasi-isometry of every Carnot group of class 2. Its first layer is `z_1 + log(2+|z|) v`.
- The theorem survives: the error in part 1 is `s v`, at most `C log(2+|g|)`. In the closure `O` the invariant measures see only limits where the error is 0.
- It shows that "bounded in the mean" in part 2 cannot be replaced by "bounded".
- For quaternionic Heisenberg groups (A) holds by Pansu. There `f` is not at bounded distance from a product of affine maps and shears, since those are affine in the first layer. That seems to answer Question 4.1 of Xie (1308.3034) in the negative. I know the question only through a web tool that quotes it. Worth a check and a remark.

**A2. Part 1 can be sharpened for free, and is then sharp.** Proposition 2 gives `|D_i| <= C`, because the `h_j` are bounded. So `|Y_(2^i)| <= C(1+i)`. With `m` about `(1+|p|)^(4/3)` in the last formula of the proof of Proposition 3, `|v_o(p)| <= C(1 + log(1+|p|))`. So the error in part 1 is `O(log)`, not only `O(|g|^beta)` for every `beta`. By A1 this is the right order in class 2. (My computation.)

**A3. Slowly varying dilation.** `f(z) = d_(t(z)) z` with `t` changing very slowly has affine blow-downs at 1, with different factors on different scales. This looks dangerous for Lemma 3 and part 1. But the second layer of `f(z)^-1 f(zg)` contains `2(t'-t)z_2`, of size about `|z|^2 |t'-t|`, which is unbounded unless `t` converges fast. So it is not a quasi-isometry. No contradiction. In the language of the proof: `X_j w_2 - [w_1,x_j]` is not bounded.

**A4. Shears in the centre** (Lipschitz or logarithmic). First layer exact, so parts 1 and 2 are empty. In Text 1 the average of `y(og) - y(o)` type terms gives a homomorphism into the centre. Correct.

**A5. Does the lemma of Text 1 prove too much?** I tried four cases.
- `H` of class 2. Then (1) is not needed at all, and `G = H` is known by Pansu. Consistent.
- `G = R^2`, `H` Heisenberg, `L` the identity. The lemma says that no such cocycle exists. Directly: the mean `B` of the central part satisfies `B(g+h) - B(g) - B(h) = w(g,h)/2` with the left side symmetric and `w` skew, so `w = 0`, a contradiction. Measurable cocycles of this kind do exist (amenable actions), but not integrable ones. This agrees with Austin's theorem on integrable measure equivalence. So integrability is needed, and it is used.
- `N` abelian (class 3, metabelian). One average is enough. Correct, and it covers Corollary 2.
- `N` of class 2. The term `q` is the cup product of `a` with itself, and `a` is a limit of coboundaries, because a unitary representation of a nilpotent group without invariant vectors has zero reduced cohomology. So `q` is a limit of 2-coboundaries, and these are closed. Correct. For class 3 one meets Massey products, where this argument stops. That is the honest limit: the cohomology algebra alone does not determine a nilpotent Lie algebra (Amann, 1710.04542, Theorem 3.1).

**A6. The family against the cohomology algebra (my computation).** Write `e_i` for the dual basis, `K` for the span of the six components of the bracket `V_1 x V_1 -> V_2`. In the cochain complex of `c_w` the exact 2-forms in `L^2 V_1*` are `K`. The exact 3-forms in `L^3 V_1*` are `V_1* ^ K + R (e_1 ^ w)`. (`d(e_1 ^ e_17)` gives `e_1 ^ w`. No other combination with `L^2 V_2*` or `V_2* V_3*` contributes, because the six components are linearly independent.) An isomorphism of cohomology algebras preserves `K`, so it is a scalar on `V_1*` by the ultrarigidity of Example 3.4. So it preserves the line of `e_1 ^ w` modulo `V_1* ^ K`. I solved `e_1 ^ w` in `V_1* ^ K`: it holds exactly for `w` in `B' = B + V_1* ^ <e_2,e_5,e_6>`, which has dimension 33 (the three forms for `e12, e13, e14` have no linear syzygy modulo `e_1`; I checked the triples by hand). So the cohomology algebra separates the points of a projective space of dimension 45 - 33 - 1 = 11. Whether the full algebra sees the other parameters I do not know. The authors should find out or say that it is not known.

**A7. The family itself.** Checked by hand: the Jacobi identity for Example 3.5 and for `c_w` (`e11` occurs only in `[e1,e2]`); lower central series of `c_w`; the formula for isomorphisms; `dim B = 9 + 3 = 12`; `45 - 12 = 33`. All correct. The factor `t` may be negative, which the text allows.
The ultrarigidity of Example 3.4 rests in the source on a MAPLE computation. Partial checks by hand: a derivation of `V_1*` that sends `e_j` to multiples of `e_1` and `e_1` to 0 vanishes, and the only diagonal derivations are multiples of the dilation. I did not check the rest of the 9 x 9 block. Example 3.5 follows from 3.4, because a graded automorphism induces one modulo `V_3`, and `V_1` generates.

**A8. If (B) is dropped.** For real `v` with `ad v` of rank at most 1 there are nonaffine bilipschitz maps (`p -> p exp(h(p_1) v + ...)`), so (A) fails too. For the Heisenberg group part 1 is false. So some condition is needed, and (A) gives the real half of (B). Only complex `v` matter (K1).

**A9. If (A) is dropped.** I found no counterexample. (A) is used only in Lemma 3. In the norm of `L^2(mu)` the conclusion of Lemma 3 holds with no assumption on the cone: `o(g)_1` minus its mean `L(g)` is a limit of coboundaries, so its norm is `o(|g|)`. This suggests a proof with (B) alone, in `L^p(mu)` instead of the supremum. The obstacle I see is the error `S^2/l` in Lemma 5, which costs integrability. Not a proof, only a direction.

**A10. Classes of cones.** The text lists only ultrarigid cones. There are more with (A) and (B): the groups of real unipotent upper triangular `n x n` matrices, `n >= 4`. (A): Kleiner-Mueller-Xie, Rigidity of flag manifolds (arXiv:2201.01648), Theorem 1.3, global quasiconformal maps are affine. (B): my computation, rank at least 2 for all complex `v`. Class `n-1`, so part 3 applies for `n <= 6`. Also the quaternionic Heisenberg groups (Pansu), where parts 1 and 2 are of interest. These should be named.

# Part B. Sources

| Use in the texts | Source | Result |
|---|---|---|
| (A) for ultrarigid cones | 1104.3071, Theorem 1.2 | Correct. The source says it for quasiconformal embeddings of open sets, dilation factor in `R \ {0}`. Bilipschitz homeomorphisms are a special case. |
| Definition of ultrarigid | same, Definition 3.1, [1.2.2] | Correct. "Not abelian" is a harmless addition. |
| Example 3.5, dimensions 10, 6, 1 | same | Correct. See A7 for MAPLE. |
| "a group with an ultrarigid tangent cone is locally quasiconformal to it only if isomorphic" | same, Theorem 4.2 | Correct. The description of its proof is correct too. |
| (B) is equivalent to finite Tanaka prolongation | 1408.1778, proof of Lemma 3.2, quoting Ottazzi-Warhurst, J. Lie Theory 21 (2011), Theorem 1 | Correct ("rank 0 or 1", complexified). Cite the original paper as well. |
| (B) gives (A) for `C^2` maps | same, Theorem 5.1 | Correct. Corollary 5.2 is the bilipschitz version and fits better. |
| Regularity conjecture | 2004.09271, Conjecture 1.11 | Exists, for quasiconformal maps between open sets of rigid groups. "Open as far as we know" agrees with what I found. Say that it is proved for some groups (A10; groups whose graded automorphisms are conformal on `V_1`; products of such). |
| K. Das, 2611.12009v1 | abstract and introduction read | Announces the full conjecture for finitely generated torsion-free groups, even under integrable measure equivalence. The description is correct. I did not check that paper. |

I read the web papers through a tool that summarises pages (ar5iv and arXiv HTML), not in the original, except pages 1 to 4 of Das.

# Part C. Earlier work

I found no earlier proof of the theorem and none of the cocycle lemma. The nearest results:

- **M. Mukherjee, S. Samanta, S. Thandar, arXiv:2610.13055 (October 2026).** The closest to Text 1. They average the displacement cocycle of a quasi-isometry over invariant means. If the first layer is linear up to a bounded error ("bounded Abelian defect", Proposition 5.9, Corollary 6.4), they get an isomorphism of the real cohomology algebras that is `L*` in degree one. Corollary 5.7 characterises uniform sublinear error. No isomorphism of the groups is stated in the parts that the tool showed me. Must be cited in both claims.
- **G. Antonelli, R. Young, arXiv:2405.18598.** Averages of pullbacks under ergodic maps, isomorphism of the cohomology algebras for Lie groups. They name higher cohomology operations as the open point. Text 1 is a case where that point can be settled.
- **T. Gotfredsen, D. Kyed, arXiv:1904.03862.** See K3.
- **M. Amann, arXiv:1710.04542.** Proves for four types of nilpotent Lie groups that quasi-isometric implies isomorphic. Belongs in "Relation to earlier results".
- **D. Kyed, H. D. Petersen, arXiv:1503.04068, version 1.** Announced the full conjecture; removed in version 2 "due to a flaw in the proof". I could not read version 1 (the fetch was refused), so I do not know whether its flawed step resembles one here. I found no flaw in Text 1.
- C. Llosa Isenrich, G. Pallier, R. Tessera (arXiv:2008.01211) and J. Garcia-Mejia, Llosa Isenrich, Pallier (arXiv:2310.11144): groups with the same cone separated by Dehn functions. Context for Corollary 2.
- T. Austin, M. Cantrell (arXiv:1509.08966) on integrable cocycles between nilpotent groups: context for Text 1.

Papers that cite 1104.3071: OpenCitations lists ten. By their titles none is about quasi-isometries of nilpotent groups (nearest: Connell, Nguyen, Spatzier, "Carnot metrics, dynamics and local rigidity"). OpenAlex counts 16, so up to six are unseen. Its list, Semantic Scholar and the Exa search were not available to me (rate limits, no credits). So the search is good but not complete.

# Part D. The proofs, read once

*Text 1.* Every step holds: change of gauge, first average, formula for `b`, the identity for `q_i`, closedness of the 2-coboundaries by finite codimension, the induction in the Claim, the passage to `W (x) U`. The last two sentences of Section 5 (slower growth than the square root) are not proved and should be marked as a guess.

*Text 2.*
- Lemma 1: correct. The rank argument in (a) and the trace argument in (b) are both sound.
- Lemma 2 and (2): correct.
- Smoothing, translates, (3), Lemma 3: correct.
- Lemma 4: the derivative formula and the second layer are correct; the error terms agree with my count, using `S <= l`. See G2.
- Lemma 5, (4), (5): correct.
- Proposition 1: (6) and the choice of scales are correct. The order `theta`, `delta`, `delta'`, then `i` works because `C_delta` does not depend on `delta'`.
- Proposition 2: the telescoping sum is correct. For small `i` the condition `S <= l` may fail; these finitely many `i` are trivial, but one word is missing.
- Proposition 3: correct. The kernel must be cut off before transference, as the text does.
- Section 6: correct.
- Section 7: (B) for ultrarigid cones is correct, also for central `v`.

# Unclear places

- Part 1: say that `|g|` is a word or Carnot type norm.
- Corollary 1, second part: "Malcev completions" are the real ones.
- Lemma 1: say that `X^I` acts from the left on functions in the order of the word.
- rigid-claim, "What was searched": name the papers of Part C.
