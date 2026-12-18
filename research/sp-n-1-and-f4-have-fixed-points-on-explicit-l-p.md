---
rg: 2
id: sp-n-1-and-f4-have-fixed-points-on-explicit-l-p
kind: claim
title: "Every isometric action of Sp(n,1), n >= 2, or F_4(-20), or of a lattice in them, on an L^p space has a fixed point for p below an explicit exponent: 8.21 for Sp(2,1), 10 for Sp(3,1), 16.32 for F_4(-20)"
distinct_from:
  quaternionic-lattices-have-fixed-points-on-l-r-beyond-four: "That is about measure preserving actions, with values in Hilbert fields, for r up to 4.4. This is about all isometric actions on L^p, with the full range of the same method, and includes F_4(-20)."
---

**Status, 2026-12-18. PROVED (AI proof, no human has read it),** given the quoted theorems of Marrakchi and de la Salle. Proof: `sp-n-1-and-f4-have-fixed-points-on-explicit-l-p-proof`. Its main part is short and stands by itself. An older proof of that part is behind it; it builds on Part B, the proof of `quaternionic-lattices-have-fixed-points-on-l-r-beyond-four`. Each of the two proofs was read in full by one AI agent and found correct. The Bochner formula of the older one was read in full by two. We found no explicit bound above 2 in print. Searched on 17 December 2026: web, arXiv, DataCite with Zenodo, GitHub, Semantic Scholar (papers citing the main sources), HAL, Crossref, Numdam. The search is not finished. Not searched: OpenAlex, MathOverflow, MathSciNet, zbMATH, Google Scholar.

## Statement
Let r*(n) = 2 + 2 [ (4n-1)(n+1) + (2n+1) sqrt((n+1)(5n+1)) ] / (n+2)^2 for n >= 2, and r*(F) = (26 + 4 sqrt 33)/3.
**Theorem.** Let G = Sp(n,1), n >= 2, and r* = r*(n), or G = F_4(-20) and r* = r*(F). Let 1 <= p < r*. Then every continuous action of G by affine isometries on a space
L^p(Z,m) has a fixed point. The same holds for every lattice in G. [(Z,m) is a standard measure space, and the linear part is complex linear. Real L^p spaces are included, by complexification.]
In the notation of Marrakchi and de la Salle: p_G >= r* and p_Gamma >= r*. (">=", not ">": nothing is said about p = r*.)

**In Lean.** A part of this is proved in Lean. Let Γ be a discrete subgroup with compact quotient of Sp(n,1), n >= 2, or of the isometry group of the Cayley hyperbolic plane, and let r* = r*(n) in the first case and r* = (26 + 4 sqrt 33)/3 in the second. Let Γ act by isometries on the real or the complex space L^r of a sigma-finite measure space. For 2 <= r < r* the action has a fixed point. For 1 <= r < 2 its orbits are bounded; the step from bounded orbits to a fixed point is not in these files. The step to all actions by isometries follows Theorem 4.3 of A. Marrakchi and M. de la Salle (arXiv:2001.02490). The theorems are `exists_fixed_point_quaternion`, `exists_fixed_point_cayley`, `exists_bound_quaternion` and `exists_bound_cayley`, and the same names with `_complex`, in `GroupApproximation/Taut/Isometries/Lattices.lean`. The files were built from scratch on our own machine, and the theorems rest only on the three standard axioms propext, Classical.choice and Quot.sound. The full build of the repository on GitHub and the kernel re-check have not covered these files yet. Not in Lean: lattices without compact quotient, the groups Sp(n,1) and F_4(-20) themselves, and that the isometry group of the Cayley hyperbolic plane is F_4(-20).

| G | r* | known upper bound (Pansu) |
|---|---|---|
| Sp(2,1) | (37 + 5 sqrt 33)/8 = 8.215... | 10 |
| Sp(3,1) | 10 | 14 |
| Sp(4,1) | 11.29... | 18 |
| Sp(10,1) | 14.87... | 42 |
| Sp(n,1), n -> infinity | tends to 10 + 4 sqrt 5 = 18.94..., and stays below it | 4n+2 |
| F_4(-20) | 16.32... | 22 |

What was asked. Bader, Furman, Gelander and Monod (2007, Question 3.2) ask for the critical exponent of a group with property (T), with Sp(n,1) as example; they allow closed subspaces of L^p,
which this page doesn't treat. Marrakchi and de la Salle (Compositio Math. 159 (2023), arXiv:2001.02490, p. 18) ask for the exact value of p_G for Sp(n,1) and F_4(-20), and whether it tends to infinity with n.
They know 2 < p_G <= 4n+2, and 2 < p_G <= 22. Drutu and Mackay (2019, Question 1.4) ask whether the critical exponent of a hyperbolic group with property (T) is the
conformal dimension of its boundary; here that would be 4n+2 and 22. The Theorem agrees with this and decides none of these questions. An open claim with a written proof goes further: `sp-n-1-critical-l-p-exponent-is-4n-plus-2` gives the exact value for `Sp(n,1)`, n = 2,...,7, and the limit.

## Why it is true
The curvature of such a space sees only the 2-planes in the holonomy algebra. The other directions of Lambda^2 give a parallel tensor Q that sees no curvature at all (for Sp(n,1) up to the parallel 4-form, which every curvature tensor ignores), and a Bochner formula
with Q has no bad term. It is so strongly positive that it survives the weight |B|^(r-2) up to r = r*. This gives fixed points for all actions whose linear part moves points and preserves a measure. And an
unbounded action on L^p can be turned into an unbounded one of this kind on L^q for every q > p (Marrakchi-de la Salle).

## What is lost between r* and 4n+2 (or 22)
1. *The primitive.* The proof uses the harmonic primitive. For r > 2 the one that minimises the L^r norm of its derivative is better. Not worked out here.
2. *The estimate at one point.* The proof uses the second derivatives of the harmonic primitive at one point, and only that they are symmetric with trace 0. As a statement about one point the estimate is sharp:
   for every r > r* there are first and second derivatives for which it fails (1.6 of the proof). So this estimate ends at r*. Another weight, another equation or an argument that is not pointwise is not ruled out.
3. *The spectral gap.* Q was chosen to see no curvature. A tensor that sees a little of it, paid for by the spectral gap of L^2(Y), is better only if that gap is large. For general Y it is limited by the complementary series.

## Credit and nearest results
- The upper bounds 4n+2 and 22: Pansu. The question: Bader, Furman, Gelander, Monod, who also give fixed points for exponents near 2, by an argument of Fisher and Margulis.
- Step 2 of the proof, the notation p_G and the passage between G and its lattices: Marrakchi and de la Salle, arXiv:2001.02490.
- The integrated formula with a parallel tensor `Q`, `<Q,R> = 0`, for 1-forms with unitary coefficients on these spaces is known for exponent 2 and gives property (T): Pansu, Bull. Soc. Math. France 126 (1998), 107-139, section 5, Proposition 3 and Lemma 4; before that Corlette, and Mok-Siu-Yeung (after Calabi, Vesentini and Borel). What this page adds is the weight `|B|^(r-2)`.
- Averages that contract because of a spectral gap, on uniformly convex spaces: Druţu and Nowak, J. reine angew. Math. 754 (2019), 49-86, Theorems 1.1 and 3.4. The harmonic equivariant function that this gives for a cocycle of a semisimple group: Boucher and Grützner, arXiv:2601.06322, Propositions 3.6 and 3.8.
- A parallel tensor together with the weight `|du|^(p-2)`, for functions on Kaehler manifolds and with the Ricci term: Blacker and Seto, Proc. Amer. Math. Soc. 147 (2019), 2197-2206, arXiv:1804.10876.
- The Bochner formula for p-harmonic forms, with the Ricci term instead of a parallel tensor: Uhlenbeck, Acta Math. 138 (1977), Theorem 1.10, and Stern, arXiv:2403.19481, Proposition 3.1.
- Nearest explicit range in print: Dat, Dung, Luo, arXiv:2507.07513, Theorem 1.5, on scalar L^p harmonic 1-forms on quaternionic Kaehler manifolds. It is not a statement about fixed points.
- Actions that preserve a finite measure, all p: Lavy and Olivier; Czuron and Kalantar.
- A weaker explicit range follows from printed facts in a few lines (Ricci term, Kato's inequality, Kostant's spectral gap): about 2.75, 3.58, 4.12 for `Sp(n,1)`, n = 2, 3, 4, and 9.63 for `F_4(-20)`. This is our own deduction, and nobody has checked it. All of it is below `r*`.
