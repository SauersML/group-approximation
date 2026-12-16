VERDICT: correct
REVIEWER: cite-oa-3-reader-7
PROVER: cite-oa-3
Page read: 2026-12-16 14:19 (local time of the Mac), second reading; the first was at 14:12

Changed since the first reading: the history of the conjecture (A. V. Stoyanovsky, V. Drinfeld, E. Bogdanova); the title says "derived categories" and "not rational"; two new sentences on the claim page.

Compared: the introduction with the main theorem and "Context and prior work", references.tex, the entry of family 069 in CONTENTS.md, the README, lean/formalization.yaml; for the first new sentence also the section on foundations (build/sections/02-foundations.tex).

Right:
- Title: derived categories, both levels, r explained, every c that is not rational. As in the theorem.
- X smooth projective connected over C, G connected simple complex, dual group for the given global form, lacing number r in {1, 2, 3}, determinant line of the cohomology of the adjoint bundle, power (c - h)/(2h), derived category as a cocomplete DG category: as in the paper.
- Theorem: every complex c that is not rational (also non-real c), dual level -1/(rc), all connected components, characterized by localization and Whittaker coefficients: as in the paper.
- New: "The right side is defined with the determinant line and the dual Coxeter number of G'." Right. The foundations define it with the determinant line of the dual group, d = -1/(rc) and the exponent (d - h')/(2h'), h' the dual Coxeter number of G'.
- New: "The construction fixes dual pinnings and a theta characteristic on X." Right, the introduction fixes both before the theorem.
- Credits: the paper calls Stoyanovsky's conjecture an early formulation, attributed there to Drinfeld, and takes the shifted levels from Conjecture 1 of Bogdanova, who constructs a functor in the Betti setting. The new sentence says this. A. Kapustin, E. Witten, D. Gaitsgory, S. Raskin, J. Campbell, G. Dhillon: right.
- "Rational levels are not covered. The bundles have no level structure": right, the theorem is unramified.
- No Lean proof: no link for family 069 in CONTENTS.md, no lean/docs/069.md, not in the formalization catalogue.

Better, but not false:
- The first sentence of the credits is now very long; a full stop after "in the Betti setting" would help.

Not checked: the proof; the cited paper of Bogdanova itself.
Weakest point: a proof of this length without referee and without Lean; the page says both.
