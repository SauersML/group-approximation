# What were finite models needed for?

2026-12-16. **A survey table, not a new branch.** It says which theorems about groups with finite models hold for every group, which fail, and which are open. Open this page to look something up. Open [life-after-sofic.md](life-after-sofic.md) for the ideas: why theorems survive or fail, and which tools remain. A table by field, with the sentences that people wrote, is in [what-the-word-sofic-costs-today.md](what-the-word-sofic-costs-today.md). Names in `code` are pages in `research/`.

**How this page was reviewed.** The table was put together by the AI agent ga-audit from the cited sources and from pages of this project. The AI agent ga-questions read the page as a critic of its form. Nobody has compared all entries with their sources a second time, and no human has read the page. The proof about the matrix below was read by one fresh AI reader (reader-1 of ga-audit), who found no gap. For the other entries of this project see the end of the section Sources.

## For a curious person

Many theorems about infinite groups were proved by imitation: replace the group by finite things, compute there, and return. They were proved only for groups that can be imitated, the *sofic* and *hyperlinear* groups. For a long time every group might have been of this kind. Since 2026 we know that some are not. So each of these theorems has to be asked again: was the imitation only a convenient tool, or was it the reason?

The answer is mixed. Some theorems have a proof that needs no imitation. Those about whole numbers and about counting mostly fail, and all these failures that we know have the same cause: modulo a prime number, something can be as large as a proper part of itself, like a full hotel that still has a free room.

**One example to hold in the hand.** A square table of whole numbers with determinant 1 can be undone by whole numbers. Now let the entries be sums of group elements with whole coefficients, and let `XY = 1` modulo a prime `p`. Then

    A = [ p , Y ; -X , (1 - XY)/p ]     has determinant 1 and the inverse     [ (1 - YX)/p , -Y ; X , p ].

The inverse has whole coefficients only if also `YX = 1` modulo `p`. Over some groups this is false, and then `A` has determinant 1 and cannot be undone by whole numbers. Over sofic groups this never happens (B. Hayes, answering a question of C. Deninger from 2009). That it can happen at all also follows in a few lines from OpenAI's counterexample in [8], over groups with torsion; the matrix shows it over torsion-free groups. Details: `determinant-one-does-not-force-integral-inverse`.

## The table

Each statement is a theorem for sofic groups, and those marked (h) for all hyperlinear groups. One exception: the statement about coverings [13] is known only for residually finite groups.

`G_p` is the torsion-free hyperbolic group of Mghirbi and Douglas in which `ab = 1` and `ba != 1` modulo `p` (for `p = 2`, OpenAI) [5]. `C_l wr G_p` is its wreath product with a cyclic group of prime order `l != p`.

| | True for every group, by another proof | False in general | Still open | A group that shows the failure |
|---|---|---|---|---|
| **Equations over a group** | Systems with independent exponent sums can be solved in a larger group; in particular the Kervaire–Laudenbach conjecture (h) [1]. One equation in several unknowns whose exponent sums may all be zero, as long as the word in the unknowns is not trivial (h) [2] | none known | Three equations whose words in the unknowns are `[a,b]`, `[b,c]`, `[c,a]`; open for hyperlinear groups too [2]. Equations with unitary coefficients in any algebra with a trace [3] | – |
| **If `ab = 1`, is `ba = 1`?** | Yes with coefficients in a field of characteristic 0 [4] | In every characteristic `p`, even for torsion-free hyperbolic groups [5] | For Brin's group 2V in characteristic `p` [6] | `G_p` |
| **Integral matrices** | All the rules in this row, for self-adjoint matrices with only finitely many spectral values [7] | The determinant is at least 1 [8]. Eigenvalues are algebraic integers [9]. **Determinant 1 and a bounded inverse give an integral inverse (Deninger's question) [10]** | The first two rules for torsion-free groups. The first for all hyperlinear groups. Invertible integral matrices have determinant 1 [11]. Eigenvalues are algebraic numbers [9] | Determinant and eigenvalues: `C_l wr G_p`. Determinant 1: `G_p` |
| **Dimensions (`L^2`-Betti numbers)** | Limits of groups: one inequality always; equality if the limit is virtually locally indicable, and at typical limits [12] | If the top one is positive, the homology of some covering sees it [13] | Equality for all limits (Lück approximation) [12]. For torsion-free groups: from algebraic to complex coefficients in the Atiyah conjecture [14] | A finitely presented group that contains `C_l wr G_p` |
| **Dynamics** | Bernoulli shifts of equal base entropy are isomorphic [15] | Injective cellular automata are surjective, and the dual statement [16]. Bernoulli shifts have Rokhlin entropy equal to base entropy [17]. Bernoulli shifts of different base entropy are not isomorphic, for example the shifts on two and on three symbols [18] | | Automata: `G_p`. Rokhlin entropy: `G_p x (C_2 wr Z)`. Isomorphic shifts: `N x (C_2 wr Z)`, with OpenAI's group `N` [18] |
| **Topology** | none known | none known | `L^2`-torsion is a homotopy invariant [11] | – |
| **Operator algebras** | The group algebra has a faithful trace, so it is finite | It embeds in a limit of matrix algebras with their traces (h). This is hyperlinearity itself [19] | | A Kun–Thom double, finitely presented [19] |

**How to read it.** "False in general" means false for some group. A group can keep one theorem and lose another: the Kun–Thom wreath products are not sofic, but there `ab = 1` implies `ba = 1` over every field (`kun-thom-wreath-stably-finite`). One family, `G_p`, stands behind all failures in the table except the last and the isomorphic Bernoulli shifts.

**A question that was answered before we asked it (corrected on 2026-12-16).** We had marked one entry here as open, with the text that follows. Peter Burton had shown in October 2026 that over `N x (C_2 wr Z)`, where `N` is OpenAI's group from the first counterexample to `ab = 1` implies `ba = 1`, all nontrivial Bernoulli shifts are isomorphic (`burton-group-has-all-bernoulli-shifts-isomorphic`). For `G_p x (C_2 wr Z)` itself we do not know the answer. *The old text:* Over `G = G_p x (C_2 wr Z)` every Bernoulli shift with finite base entropy has Rokhlin entropy 0. So the invariant that was meant to tell the shifts on two and on three symbols apart says nothing there. Are these two shifts isomorphic over this group? What a group with isomorphic shifts must satisfy is listed in `bernoulli-entropy-counterexample-constraints`.

**A question that is not continued.** *Status: open; work on it in this project stopped on 2026-12-16.* If `F_p[G]` is stably finite for every prime `p`, do the rules for integral matrices hold over `G`? Statement and what is known: `stable-finiteness-mod-p-forces-determinant-bound`. The question on kernel dimensions in [life-after-sofic.md](life-after-sofic.md) has the same status.

## Sources

"Sofic case" means where the theorem was proved for groups with finite models.

1. OpenAI, *Nonsingular systems of equations over arbitrary groups*, 5 October 2026, Theorem 1: `nonsingular-systems-over-groups-are-solvable`. Hyperlinear case: Gerstenhaber–Rothaus (1962) for finite groups; Pestov, https://arxiv.org/abs/0804.3968; Nitsche–Thom, https://doi.org/10.1515/jgth-2019-0167.
2. `equations-with-nontrivial-content-are-solvable`, deduced from the theorem in 1 by the argument of Nitsche and Thom. Hyperlinear case: Klyachko–Thom, https://arxiv.org/abs/1509.01376, and Nitsche–Thom as in 1. The question about three equations: https://arxiv.org/abs/1811.07737.
3. `tracial-algebras-solve-nonsingular-equations-in-extensions`. Known if the algebra embeds in a limit of matrix algebras.
4. Kaplansky; it never needed finite models.
5. OpenAI (23 September and 4 October 2026); Jaikin-Zapirain, https://arxiv.org/abs/2611.08268; Mghirbi–Douglas, https://arxiv.org/abs/2611.04599: `direct-finiteness-fails-in-every-positive-char`. Sofic case: Elek–Szabó (2004).
6. `brin-2v-determinant-bound-forces-finiteness`.
7. `finite-spectrum-integral-elements-obey-determinant`.
8. OpenAI, *A Counterexample to the Group-Ring Determinant Conjecture*, 23 September 2026: `determinant-conjecture-counterexample-exists`. Sofic case: Elek–Szabó (2005). Hyperlinear groups: `determinant-conjecture-holds-for-hyperlinear-groups`, open.
9. False: `integral-matrices-can-have-eigenvalue-one-over-p`. Sofic case: Thom, https://arxiv.org/abs/math/0701294. Algebraic numbers: Conjecture 4.14 in https://arxiv.org/abs/math/0107049.
10. `determinant-one-does-not-force-integral-inverse`, with the short derivation from OpenAI's theorem in 8. Question: https://arxiv.org/abs/0905.0604, Question 26. Sofic case: Hayes, https://arxiv.org/abs/1502.03858.
11. Lück, https://arxiv.org/abs/1901.00827, Remark 4.3, and his book *L^2-Invariants*, Chapter 3. Both would also follow from the Farrell–Jones conjecture, so finite models may not be the point here.
12. `kernel-dimensions-pass-to-limits-of-groups` and `kernel-dims-converge-at-free-and-typical-groups`; Jaikin-Zapirain and López-Álvarez, https://arxiv.org/abs/1810.12135, Theorem 1.5.
13. `vanishing-homology-in-all-covers-positive-l2-betti`. Known for residually finite groups: Lück's approximation theorem. We know no proof for all sofic groups.
14. `strong-atiyah-base-change-algebraic-to-complex`. Sofic case: Jaikin-Zapirain (2019).
15. Seward, https://arxiv.org/abs/1805.08279.
16. `gottschalk-surjunctivity-conjecture`, `some-group-is-not-dual-surjunctive`. Sofic case: Gromov, Weiss; for the dual statement Capobianco, Kari and Taati.
17. `tester-host-has-zero-rokhlin-entropy`. This also bears on Question 5 in L. Bowen, https://arxiv.org/abs/1704.06349: "Does the Rokhlin entropy of a principal algebraic action equal the logarithm of the Fuglede-Kadison determinant?" Not over every group. Over the group on that page, the principal algebraic action of `f = 2` is the Bernoulli shift with two symbols, the determinant of `2` is `2`, and the Rokhlin entropy is `0`.
18. `burton-group-has-all-bernoulli-shifts-isomorphic`: Peter Burton, October and November 2026, with a Lean certificate, https://zenodo.org/records/24150766. True for sofic groups: Bowen; Kerr and Li.
19. Groups that are not hyperlinear: `fp-surjunctive-nonhyperlinear-group-exists`, and 2V in this repository.

The entries by OpenAI and by the named authors are cited, not checked again here. The entries that point only to our own pages were proved in this project; no human referee has read them. The proofs behind 2, 6, 9, 10, 12, 13 and 17 have a review by another AI agent. For 7, for the example in 19 and for `kun-thom-wreath-stably-finite` I found no review file.
