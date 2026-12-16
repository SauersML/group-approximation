VERDICT: correct
REVIEWER: ref-patterns-1
PROVER: op-patterns

Route `decidable-domino-on-a-one-ended-nonamenable-group-proof`. I read the claim page and the proof page line by line, redid each step by hand, and tried to break it with known groups. All four items of the theorem follow from the proof as written. The corrections at the end concern credit and wording. I found no mathematical error.

## What I checked, section by section

**Known facts.** (V1)-(V4) are quoted correctly and their hypotheses hold at each use. (V3): a free subgroup of finite index in `G/P` lifts because the extension by the finite group `P` splits over a free group. (V4) is applied to `N_0` inside the free group `E_0`, where `N_0` is nontrivial, normal and of infinite index, so it has infinite rank. (V5) is proved in Section 5; see there.

**Section 1.** Sides are consistent: rules use right multiplication `g w`, the group acts on the left, and `ker pi` acts on the left, so `x pi` is `ker pi`-invariant. If two words of a pattern become equal in `Q` but carry different colours, the pattern never occurs, which does no harm. Lemma 1: Stallings gives one orbit of edges, so all edge stabilizers have the same finite order `c`. Both cases (P fixes a vertex; P fixes none) are complete. The step `v_m != v_n` is right since `v_m` lies in `T_m` and `v_n` does not. The two-ended case is covered.

**Section 2, Lemma 2.** I checked:
- `E_0` exists (residual finiteness, then the normal core), and `N_0` has infinite index in `E_0` because `E_0/N_0` has finite index in the infinite group `W`.
- `N_0/N_1` is infinite, `N_1` is normal in `E`, `P` is locally finite as an extension of a locally finite group by a finite one.
- The finite graphs of finite groups: `H_v^j` can contain the images of all `H_e^j` because the graph is finite. The maps `U'_j -> U'_(j+1)` need not be injective, and the proof does not say they are. The direct limit is `H`, by comparing presentations.
- "For all large j" is used for finitely many conditions each time: the finitely many relators of `E`, and one nontrivial element of `N_1`.
- `ker(E -> U_j)` lies in the torsion-free group `N_1`, so nontrivial implies infinite. `ker(U_j -> W)` maps onto the infinite `P`.

**Section 3.** (a), (b), (c) are right. In (b), equality in the ball needs words of length `2n'`, edges need `2n'+1`, so `2n'+2` is enough. In (c) an infinite component reaches every length from `rho+1` on, because lengths change by at most 1 along an edge.

**Section 4.** Order of quantifiers: `n, n'` are chosen from `H`, then `j`, then `r_i`, and only then the later groups. This is the right order. (F) holds because the length of an element cannot grow in a quotient. The map `E' -> G` is `r_i`-faithful in both branches of item 3, so `Pi(i; n, n')` passes to `G`. The invariant `(E_i, W_i) in R` survives both branches. Residual finiteness uses `G -> W_i -> W'` in both branches, correct. The free subgroup, (S) and item 3 are correct; `K` is infinite, since otherwise (V3) makes the one-ended group `G` virtually free.

Item 4: if `f(g) = g b`, then `g = h b^(-1)`, so preimages of `h` correspond exactly to the `b` with `x(h b^(-1)) = b`. The law of a random point of a finite orbit is invariant under left translation, so `Prob(x(h b^(-1)) = b)` does not depend on `h`, and the sum is 1, not 2. Correct.

**Section 5.** Every condition searched for is decidable or can be confirmed by a search, and Lemma 2 guarantees success. The proof of Section 4 uses only `(E',W) in R`, faithfulness and `Pi`, so it does not matter that the search may find another `E'` than the `U_j` of Lemma 2. The one real decision, emptiness of `X_(D_i)^(a_i)(U)`, is (V5). The proof of (V5) is the usual pruning on a tree and is right. The reductions of the domino and the recurring problem to the seeded one are right. The recurring one uses that `K` is infinite.

**Claims made only on the statement page.** "Not finitely presented": if it were, `G = E_i` for some `i`. "No torsion group": the finitely many relations `s^k = 1`, `(s t)^k = 1` would hold in some `E_i`, which would be finite by Serre. Both are true, but neither argument is on the proof page.

## Tests against known results

- `Z^2`, `F_2 x Z`, surface groups, Baumslag-Solitar groups: fits. Every finitely presented subgroup of `G` embeds in some `E_i`, so it is virtually free. None of these groups can be `G` or lie in `G`.
- Lamplighter group `L` (it has a strongly aperiodic subshift of finite type): fits. It is a limit of virtually free groups, so this is the dangerous case. If `L` were in `G`, extend its rules to `G`; item 3 gives a colouring invariant under `K`; then `K` meets `L` trivially, and `L` embeds in the virtually free `G/K`, which is false. So `L` does not embed in `G`, and the choices in step 3 are what prevents it.
- Groups with several ends (Cohen): fits. `G` has one end, and Cohen's theorem gives only a necessary condition.
- Recursively presented groups with undecidable word problem: fits. They cannot embed in `G`.
- Jeandel: fits. `G` has decidable word problem, so his condition holds; it is necessary, not sufficient.

## Weakest point

Lemma 2, "Approximation": one paragraph carries the Bass-Serre argument, the lifting of the generators and the passage to the images `U_j`. It is correct, but a reader needs the direct-limit statement spelled out. Second is the uniformity in (V5), which rests on searching for a certificate that the group is virtually free.

## Corrections

**Real, about credit and quotation (statement page)**

1. **Bartholdi and Salo are missing.** L. Bartholdi, V. Salo, *Snakes can be fooled into thinking they live in a tree*, arXiv:2409.14525, build a non-virtually-free group as a limit of virtually free groups (a tower of HNN extensions), treat one tile set at each stage, and get a decidable snake problem. They conjecture there that the Ballier-Stein conjecture is false and that an improvement of their construction will show it. Li's paper names them as the source of its tower. The page must cite them as the origin of the method.
2. "Ballier and Stein asked whether" should be "conjectured". The paper calls Conjecture 1.3 "due to the first author". The same holds for "Barbieri and Carrasco-Vargas asked whether": 6.7 is a conjecture.
3. Item 4 is known for all nonamenable groups (Block and Weinberger 1992; Jeandel; listed in arXiv:2406.04132, Section 2.4). Say so on both pages.
4. "New here: item 3" needs a qualification. In Li's group a stronger statement holds: every nonempty subshift of finite type has a colouring that factors through a finite quotient.
5. Bitar's page 5 adds, directly after Conjecture 2.13, that Jeandel's theorem does not rule out groups with undecidable word problem, and that "some researchers believe such groups exist" (footnote: Barbieri, personal communication). A fair quotation mentions this.

**Wording and small additions**

6. Definition of a pattern: "word in `S`" should be "word in `S` and the inverses".
7. "Its word problem is decidable because its domino problem is": add the reference (Aubrun, Barbieri, Jeandel, Theorem 9.3.28, as cited in arXiv:2406.12777) or the one-line reason: `w` is nontrivial if and only if `G` has a colouring with three colours in which `g` and `g w` always differ.
8. Section 3(a): choose `n` also larger than `rho`.
9. (F): `r_i > i` holds for `i >= 1`, not for `i = 0`.
10. Reason for (V5): take `t_1 = 1`. After recoding by balls the seed `a` becomes a set of colours; the answer is yes if one of them survives.
11. Put the two short arguments for the "Limits" paragraph on the proof page.
12. Optional: `G` also contradicts Conjecture 6.2 of arXiv:2406.12777 (infinite, recursively presented, not virtually free, but only degree zero).

## Literature check

Read directly: arXiv:2502.03602v1 p. 1-3, 2406.04132v1 p. 4-8, 1311.4222v4 p. 1-3, 2406.12777v2 p. 20-23. Conjecture 1, 2.13, 1.3 and 6.7 exist with these numbers, and the quotation of Conjecture 1 is exact. Read through a page-summary tool, not word by word: the README and `paper/domino.tex` of Li's repository, arXiv:2409.14525, 2611.36593 (abstract). The description of Li's group and proof is fair. Not checked at the source: Kuske-Lohrey, Ceccherini-Silberstein and Coornaert, Block-Weinberger. I did not review the pictures.

Search queries used for both reviews:
- Osin Small cancellations over relatively hyperbolic groups and embedding theorems two conjugacy classes uncountably many 2-generated groups
- strongly aperiodic subshifts of finite type groups undecidable word problem Barbieri Salo arXiv 2025 2026
- domino problem decidable not virtually free group Ballier Stein conjecture counterexample 2026
- simulation theorem effectively closed subshifts groups not recursively presented direct product Z^2 enumeration reducibility word problem sofic
- Schupp "Embeddings into simple groups" Goryushkin countable group embeds two-generator simple group (refused, usage limit; repeated in the next form)
- Schupp Embeddings into simple groups J. London Math. Soc. 1976 Goryushkin two-generator simple groups
- Jeandel "Some notes about subshifts on groups" weakly aperiodic nonamenable Block Weinberger aperiodic tilings positive scalar curvature amenability
