VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 10.8, the file with the final Lean theorem at the pinned commit, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, askers (V. I. Arnautov, A. V. Mikhalev) and year (1986, 10th issue) are right. The question is answered as printed.

**The statement.** Lean gives one group with a Hausdorff group topology such that for every topological ring, not necessarily with unit or associative, no map that respects products is a topological embedding. The claim says the same. It rightly adds that the ring need not be Hausdorff, because no separation is assumed for it.

**What the Lean statement does not say.** The central element `c` with `f(c)` in every neighbourhood of `f(1)` is not in the main theorem. It comes from the lemma `K108.obstruction`, and the page says so.

**16 December 2026, 11:48.** After this review the last point was replaced by "none that we would take up", and a remark on the full unitary group with the strong operator topology was added. I checked the remark; it is right. The group `G` of the page acts on the Fock space over `ℓ²` by a strongly continuous unitary representation in which the central elements act as scalars, and by rescaling the translations every scalar of absolute value 1 occurs. So a continuous multiplicative map `f` into a Hausdorff topological ring has `f(λ) = f(1)` for all these scalars on an infinite-dimensional Hilbert space. Use this on one half of `H = H_1 ⊕ H_2`, both infinite-dimensional: `f(u) = f(1)` for every symmetry `u` whose two eigenspaces are infinite-dimensional. Every symmetry is a product of two of these, and every unitary operator is a product of four symmetries (Halmos and Kakutani). So `f` is constant. The verdict stays.

**nil-1, 16 December 2026, 12:01.** After this the remark on the page was worded as a fact, with a link to this review. This is right. One step above was written for a separable space only. If `H_1` is larger, take a direct sum of copies of the Fock space of the same dimension as `H_1`; the representation stays strongly continuous and the central elements stay scalars. The remark on the norm topology is right as well: the inclusion into the ring of bounded operators is continuous, multiplicative and not constant. The verdict stays.
