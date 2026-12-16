# Reading of the proof that commutants of Kazhdan groups are internal (2026-12-15)

**Question.** Is `kazhdan-commutants-are-internal` proved? At 19:08 on this day, 18 claims of this graph were derived only through it, and more were added in the evening.

**Answer.** No reader found a gap, and nobody met a step that they could not verify. This is the work of AI readers by hand. It is not a formal proof and not a referee's report from a journal.

**Texts.**
- [ALT] V. Alekseev, J. Liu, A. Thom, *Spectral gap, internality of relative commutants, and non-hyperlinear groups*, arXiv:2609.37761v2, the newest version on this day. Preprint.
- [L] J. Liu, *Nonhyperlinear groups exist*, manuscript, copy of this day (57 pages; the copy checked here on 2026-09-20 had 56). No difference that matters was found, but the old copy was not available for a full comparison.
- The derivation on this graph, `kazhdan-internality-from-blocks-and-exhaustion`, with its four required claims, their proofs and artifacts. It follows [L].

[ALT] says that its proofs are based on [L]. So the two are not independent.

The PDF of [L] must not be landed in this repository or uploaded anywhere.

## Who read what

| Reader | Text | Taken as given | Verdict |
|---|---|---|---|
| three readers of `ga-radical`, earlier | [ALT], Sections 2-3, 4, and 5 with the deduction of Theorem B, one each | the other parts | no gap; `research/artifacts/branching-pairs/theorem-b-reading-2026-12-15.md` |
| 1 | [ALT], Sections 2 to 6 as one proof; arXiv:2609.27795, except one lemma that is not needed | nothing inside [ALT] | correct after repairs of wording |
| 2 | [L], Sections 3 and 4 (3.1, 3.2, 4.1 to 4.3), and our version | Lemmas 4.1 and 4.2, which are cited; the reader also proved the cases that are used | correct |
| 3 | [L], Section 5 (5.1 to 5.4), and our version | [L] 3.2 and 4.3 | correct; our version of 5.1 was not complete, see below |
| 4 | [L], Section 6 (6.1 to 6.7), and our version | [L] 3.1 and 5.1 | correct |
| `ga-audit` | how the parts of [L] fit: statements 3.1, 3.2, 4.3, 5.1, 5.4, 6.4, 6.5 and 6.6, and the proofs of 6.6 and 6.7 line by line | the reports of readers 2 to 4 | the parts fit |

Readers 1 to 4 were new to the texts and were asked to break them. Reader 1 compared their result with the three earlier reports only at the end.

## How the parts fit

**[ALT].** The choices are made in the order: lifts, `kappa`, `l_n`, `beta_n`, `alpha_n`, `r_n`, `eta_n`, blocks, `N_n`, `delta_n`, `sigma_n`, `rho_n`. Each uses earlier ones only. Constants depend on `kappa` and `h`, never on dimensions, ranks or the
number of projections, steps or blocks: all sums run against `sum tr(p_i) <= 8`, `sum V_i^* V_i <= 1`, or orthogonal rectangles.

**[L].**
- 5.1 uses 3.2 in the form in which it is stated: one corner `e_n` and one sequence `eta_n`, chosen before any test projection, with no lower bound on ranks.
- 5.1 uses 4.3 in the form in which it is stated: `delta(h, epsilon)` does not depend on the dimension or on the number of outcomes, and energies are summed over outcomes. The list `D_m, B_1, .., B_m` does sum to the identity.
- 6.7 uses 5.1 at each fixed `epsilon_k`. The gap `c_k` may tend to 0, because the error at stage `k` is at most `2 sqrt(epsilon_k)`, whatever `c_k` is.
- The lift `Phi_n` of the expectation is fixed before `k`. So the diagonal choice of `k(n)` only uses finite intersections of sets that are large for the ultrafilter.
- The doubled generating list has the same image, commutant and averaging map as the original one. The factor `1/(8h)` in 5.1 is the one that 6.6 needs.

## Points to repair in the texts (none changes a result)

**[ALT]** (line numbers of the TeX source)
1. Lemma `phy:pruning` (1539-1554): the statement should add that the corrected tuple is scalar on the leftover projection `e_0`. This is proved there and used at 1880.
2. Corollary `phy:lifts` (1937-1948) uses two bounds from inside earlier proofs. With `epsilon_n = |Q_n - T_n|` (operator norm to 2-norm) and `N_n = max(1, min(l_n, floor(epsilon_n^(-1/2))))` the statement of Theorem A is enough.
3. Line 1605, the quantum Cheeger inequality: the cited theorem has the right statement and normalization, but is not proved in the cited paper. Hastings, *Random unitaries give quantum expanders*, Appendix A, proves the case that is needed. It also
   follows from the classical inequality: in an eigenbasis of a self-adjoint `x` the form is that of a symmetric doubly stochastic matrix. [L] proves its own version.
4. Smaller points are in the three earlier reports. Reader 1 agrees with them.

**Our derivation**
1. The September artifacts for `quotient-gap-gives-large-scalar-expanding-blocks` are checking notes. Some steps of the assembly were only in [L]. Reader 3 checked them there and then wrote out the complete proof from its four inputs:
   `research/artifacts/liu-large-block-assembly-2026-12-15.md`. `ga-audit` checked that text line by line. So our derivation is complete.
2. Four small points in `kazhdan-internality-from-blocks-and-exhaustion`, a normalization in `scalar-expanding-kazhdan-blocks-give-internality`, and the constant for property (T) in `quotient-gap-expectations-have-coordinate-lifts` were missing. They are added.

## The most delicate steps
- [ALT], Lemma `pov:selection` inside Proposition `pov:rounding`. It gains only `(log 1/s)^(-1/2)`, so everything rests on Theorem `pre:repair`, which gives one `alpha_n` for all projections, whatever their rank.
- [L], Theorem 4.3, Steps 3 and 4: the range projection is lifted diagonally with respect to an algebra that contains every choice of labels depending on the coordinate.
- [L], Theorem 5.1, Steps 5 and 6: the ranges of the `V_i` overlap, and still their total leakage must vanish. This needs 4.3 to give vanishing energy while the distance to the input stays positive.
- [L], Lemma 6.4: a minimizer that is bounded only in the 2-norm is replaced by an isometry before any limit is taken.

## Tests against known facts
Reader 1 compared the theorem with trivial tuples, tuples with trivial commutant, sums of irreducible representations of a Kazhdan group, and three kinds of commutants that are not internal. In each of the last three the spectral gap fails, as it must. No
contradiction was found. Reader 3 tested the estimates of [L], Lemmas 5.2 and 5.3, on 260 random cases of dimension at most 4. Such tests support formulas and prove nothing.

## Scope
[ALT], Theorem B, is for every unitary tuple with a spectral gap. [L], Theorem 6.7, and the derivation on this graph are for groups with property (T). The claim on this graph is for property (T), so both cover it.

## Not verified
- Nothing was checked by a proof assistant.
- Property (T) of `EL_r` over finitely generated rings (Ershov and Jaikin-Zapirain): not opened by these readers.
- Not opened: Brown and Ozawa, Corollary F.8 (reader 2 proved the finite case separately); Araki and Yamagami (the inequality follows by dilation); Bekka, de la Harpe and Valette.
- Sections 7 and 8 of [L]: outside this reading.
- Opened and matching: Houdayer and Vaes, arXiv:1203.1254, Lemma 2.1; Ioana, arXiv:2108.09589, Lemma 2.2(1) and (2.1); de la Salle, arXiv:2103.14126v2, Theorem 1.2 (credit only).
