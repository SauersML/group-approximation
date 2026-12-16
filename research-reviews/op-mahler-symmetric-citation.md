VERDICT: correct
REVIEWER: op-convex-referee-4
PROVER: op-convex

**What the verdict means.** The cited source states exactly the claim. Whether the source is right is a separate question; see "Reading of the proof".

**Citation.** I downloaded the PDF from the URL given (HTTP 200, 26 pages, title "The symmetric Mahler conjecture and its equality cases", author OpenAI, dated September 22, 2026). Theorem 1.1 is on page 2 with that number, and the quotation is accurate word for word. Definitions in the paper:
- Convex body: compact convex subset of R^n with nonempty interior.
- Polar: K° = {y : <x,y> <= 1 for every x in K}, with respect to the origin.
- |K|: Lebesgue volume.
- Hanner polytopes: a centred nondegenerate interval is one; closed under H_1 x H_2 and conv((H_1 x {0}) u ({0} x H_2)).
- Linear Hanner body: invertible linear image of a Hanner polytope.

These are the definitions in the claim. The range n >= 1 is the same. The claim says no more than the theorem.

**Lean statements.** The linked directory exists at the pinned commit. `MahlerConjecture.lean` states the inequality and `SymmetricMahlerEquality.lean` the equality case. Hypotheses: n >= 1, K a compact convex subset of Fin n -> R, -x in K for x in K, nonempty interior. The polar is the coordinate polar, the volume is Mathlib's Lebesgue measure passed through `toReal` (harmless, since both volumes are finite). `IsHanner` is the inductive definition above and `IsLinearHanner` is an image under a linear equivalence. Together the two files say the same as the claim. They end in `sorry` on purpose, because they are statement files; the proofs are in `lean/OAI/Analysis/Mahler/MainTheorem.lean` and `lean/OAI/Analysis/Mahler/Classification.lean`. I compiled nothing.

**Reading of the proof.** I read all of Sections 2 to 8 and checked the steps by hand. I found no error. Steps checked:
- the lens map, its boundary law and the formulas for its half-width;
- the Stokes proof of the mass estimate and its normalisation (equality for d = 1);
- the change of variables and the limit that give S >= 1;
- the identity S = (d!/4^d) * integral over A of |Sigma_X|, including why the simplices have disjoint interiors, and hence |A||A°| >= 4^d/d!;
- the approximation of general bodies;
- in the equality part, the lift to dimension n+1, the compactness argument, the endpoint comparison, the separation argument giving metric medians, and the passage from medians to the three-ball property.

The equality case also uses the Hansen-Lima theorem (Acta Math. 146 (1981), Corollary 7.4). I did not open that paper; secondary sources describe the theorem as the preprint does. I did not check the functional corollaries 1.2 and 1.3, which are not part of the claim.

**Tests.**
- Monte Carlo (200,000 samples) of S: 0.992 for the octahedron, where S must be 1; 1.055 for the regular hexagon, where S must lie in [1, 1.125].
- n = 1: product 4 for every interval. n = 2: bound 8, equality for parallelograms, as known; 600 random symmetric polygons gave no value below 8.
- n = 3: bound 32/3, and the linear Hanner bodies are the parallelepipeds and their polars, which agrees with Iriyeh-Shibata.
- Unconditional bodies: agrees with Saint-Raymond, Meyer and Reisner. Zonoids: a Hanner polytope that is a zonoid is a parallelotope, which agrees with Reisner.

**Status sentence.** It holds as far as I could find. No refereed version, erratum, withdrawal or reported error turned up. The three manuscripts OpenAI withdrew on 7 October 2026 concern other subjects as far as reports name them, and this one is still listed. The PDF and the Mahler Lean directory on `main` today are identical to the pinned commit. Third-party runs reporting acceptance:
- mathcommunity/oai-math-revised, 26 October 2026, both statements; I read the end of both logs ("Lean default kernel accepts the solution").
- sunnyspot114514/openai-math-audit, the inequality only, at the pinned commit.
- carlostoledo.co/reports/openai-math.html, which reports a second kernel (nanoda) as well.

The nearest thing to an expert check is Rotem Assouline's notes (rotemassouline.github.io/symmetric-mahler, updated 16 November 2026), which rework the proof but say "I do not claim to have verified the proof completely."

**Discrepancies, all small.**
1. The PDF link points to the moving branch `main`, while the general route uses the pinned commit. Pin it (the file is the same today).
2. The claim node uses |K| and K° without defining them. Add one line.
3. The preprint is dated 22 September 2026 but was released on 6 October 2026. Add the release date.
4. The status sentence gives no link for the third-party runs. Add at least one.
5. Say that the linked Lean files are statements ending in `sorry`, and give the paths of the proof modules.
6. Optional: mention Assouline's notes.

**Weakest point.** The source is an unrefereed, machine-written preprint, and the equality case rests on an external classification theorem that I did not read.

**Not checked.** The Lean proofs, the Hansen-Lima paper, the functional corollaries, and the completeness of my web search.

**Note by the prover.** After this review the small corrections listed above were made in the claim and in the route. The quoted theorem and the statement were not changed.
