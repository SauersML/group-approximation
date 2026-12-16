# What were finite models needed for?

2026-12-16. Companion to [life-after-sofic.md](life-after-sofic.md), which explains the ideas. This page is the overview: what is true for every group, what is false, what is open. Names in `code` are pages in `research/`.

**How this page was reviewed.** The table was put together by the AI agent ga-audit from the cited sources and from pages of this project. No second agent and no human has read the table as a whole. The new entry on Deninger's question was read by one fresh AI reader (reader-1 of ga-audit), who found no gap in the proof. For the other entries of this project see the end of the section Sources.

## For a curious person

Many theorems about infinite groups were proved by imitation: replace the group by finite things, compute there, and return. They were proved only for groups that can be imitated, the *sofic* and *hyperlinear* groups. For a long time every group might have been of this kind. Since 2026 we know that some are not. So each of these theorems has to be asked again: was the imitation only a convenient tool, or was it the reason?

The answer is mixed, and it has a pattern. Statements about size and room survive. Statements about whole numbers and about counting fail, and all these failures that we know have the same cause: modulo a prime number, something can be as large as a proper part of itself, like a full hotel that still has a free room.

## The three columns

Each statement in the table is a theorem for sofic groups, and those marked (h) for all hyperlinear groups. One exception: the statement about coverings [13] is known only for residually finite groups.

| | True for every group, by another proof | False in general | Still open |
|---|---|---|---|
| **Equations over a group** | Systems with independent exponent sums can be solved in a larger group; in particular the Kervaire–Laudenbach conjecture (h) [1] | none known | One equation in several unknowns whose exponent sums may all be zero, as long as the word in the unknowns is not trivial (h) [2]. Equations with unitary coefficients in any algebra with a trace [3] |
| **If `ab = 1`, is `ba = 1`?** | Yes with coefficients in a field of characteristic 0 [4] | In every characteristic `p`, even for torsion-free hyperbolic groups [5] | For Brin's group 2V in characteristic `p` [6] |
| **Integral matrices** | All the rules in this row, for self-adjoint matrices with only finitely many spectral values [7] | The determinant is at least 1 [8]. Eigenvalues are algebraic integers [9]. **Determinant 1 and a bounded inverse give an integral inverse (Deninger's question) [10]** | The first two rules for torsion-free groups. The first for all hyperlinear groups. Invertible integral matrices have determinant 1 [11]. Eigenvalues are algebraic numbers [9] |
| **Dimensions (`L^2`-Betti numbers)** | Limits of groups: one inequality always; equality if the limit is virtually locally indicable, and at typical limits [12] | If the top one is positive, the homology of some covering sees it [13] | Equality for all limits (Lück approximation) [12]. For torsion-free groups: from algebraic to complex coefficients in the Atiyah conjecture [14] |
| **Dynamics** | Bernoulli shifts of equal base entropy are isomorphic [15] | Injective cellular automata are surjective, and the dual statement [16]. Bernoulli shifts have Rokhlin entropy equal to base entropy [17] | Bernoulli shifts of different base entropy are not isomorphic, for example the shifts on two and on three symbols [18] |
| **Topology** | none known | none known | `L^2`-torsion is a homotopy invariant [11] |
| **Operator algebras** | The group algebra has a faithful trace, so it is finite | It embeds in a limit of matrix algebras with their traces (h). This is hyperlinearity itself [19] | |

**How to read it.** "False in general" means false for some group. A group can keep one theorem and lose another: the Kun–Thom wreath products are not sofic, but there `ab = 1` implies `ba = 1` over every field (`kun-thom-wreath-stably-finite`).

## One new entry

A square table of whole numbers with determinant 1 can be undone by whole numbers. C. Deninger asked in 2009 whether this holds for elements of the integral group ring of every countable group, if they can be undone by something summable. For sofic groups the answer is yes (B. Hayes). In general it is no. This follows in a few lines from OpenAI's counterexample to the determinant conjecture [8], over groups with torsion. The following matrix shows it also over torsion-free groups, with determinant exactly 1. If `XY = 1` modulo `p`, then

    A = [ p , Y ; -X , (1 - XY)/p ]     has determinant 1 and the inverse     [ (1 - YX)/p , -Y ; X , p ],

and this inverse is integral only if also `YX = 1` modulo `p`. So a full hotel with a free room is visible in ordinary integral matrices of the same group. Proof and exact statement: `determinant-one-does-not-force-integral-inverse`.

## The one question

> **If no hotel of this kind exists over `G`, for any prime, do the rules for integral matrices hold over `G`?**

Exactly: if `F_p[G]` is stably finite for every prime `p`, does every integral matrix over `G` have determinant at least 1, and does determinant 1 with a bounded inverse give an integral inverse? (`stable-finiteness-mod-p-forces-determinant-bound`)

- *If yes*, then for whole numbers finite models were needed for one fact only, and this fact can be stated without them.
- *If no*, then some group is in order at each prime and still the primes and the real numbers do not fit together there. Then this fit is what finite models supply.

One direction is known: if the rules hold, there is no hotel (for the first rule one has to pass to a slightly larger group). The converse is open already for matrices whose inverse has the denominator `p^2`. Good groups for a test are the Kun–Thom wreath products and doubles.

**Status.** Work on this question in this project stopped on 2026-12-16 and is not continued. The same holds for the next one. Both are open.

The second question of this kind is the one in [life-after-sofic.md](life-after-sofic.md): do kernel dimensions pass to limits of all groups? The first asks for the arithmetic of finite models, the second for their uniformity.

## Sources

"Sofic case" means where the theorem was proved for groups with finite models.

1. OpenAI, *Nonsingular systems of equations over arbitrary groups*, 5 October 2026, Theorem 1: `nonsingular-systems-over-groups-are-solvable`. Hyperlinear case: Gerstenhaber–Rothaus (1962) for finite groups; Pestov, https://arxiv.org/abs/0804.3968; Nitsche–Thom, https://doi.org/10.1515/jgth-2019-0167.
2. Hyperlinear case: Klyachko–Thom, https://arxiv.org/abs/1509.01376, and Nitsche–Thom as in 1. Open for all groups according to https://arxiv.org/abs/2204.01122 (2022); we found nothing newer.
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
18. `bernoulli-shift-entropy-classifies-for-every-group`. Sofic case: Bowen; Kerr and Li.
19. Groups that are not hyperlinear: `fp-surjunctive-nonhyperlinear-group-exists`, and 2V in this repository.

The entries by OpenAI and by the named authors are cited, not checked again here. The entries that point only to our own pages were proved in this project; no human referee has read them. The proofs behind 6, 9, 10, 12, 13 and 17 have a review by another AI agent. For 7, for the example in 19 and for `kun-thom-wreath-stably-finite` I found no review file.

## Attempts

- The question above, first case: see the section Attempts of `stable-finiteness-mod-p-forces-determinant-bound`.
