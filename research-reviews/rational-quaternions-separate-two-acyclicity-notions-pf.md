VERDICT: correct
REVIEWER: op-bounded-reader-3
PROVER: op-bounded

The reader is a fresh AI agent that op-bounded started on 16 December 2026. One round, by hand, without a machine check. The reader's text follows. Its slips and suggestions refer to the text before landing; they were corrected.

[FM] = arXiv:2407.01709; [VT] = Monod, J. reine angew. Math. 640 (2010); [Mo] = Monod's book, which the reader did not have; Paper A = arXiv:2401.08857; Paper B = arXiv:2311.16259.

(Theorem and proof are correct. The paragraph "How to detect it" says a little more than its source; see slip 1. It is not part of the proof.)

**What I checked, and how**

- *The printed problem.* Paper A, Problem "Boundedly not X^sep-boundedly acyclic groups": the quoted words match. X^sep-boundedly acyclic means there: H_b^k(Γ; E) = 0 for all k > 0 and all separable dual Banach Γ-modules E. Paper B, Section 2.1, fixes the words: complete normed real vector space, action by linear isometries, isometrically isomorphic to the dual of a Banach Γ-module; groups are discrete. Paper B, remark "Strict inclusions": the quoted sentence matches.
- *π is in this class.* It is a Hilbert space with a unitary action, so the action is isometric. It is reflexive, so it is the dual of its dual, as a Γ-module. It is separable: it is irreducible, so one orbit of the separable group G_p spans a dense subspace. A complex Hilbert space is also a real one, so "real" in Paper B is no obstacle.
- *So the theorem answers the middle question of the problem with yes.* The question on binate groups is left open, and the page says so. The last question ("how can we detect") is answered only in part; see slip 1.
- *Part 1.* 𝔾 is connected and semisimple over Q, and its real points form SU(2), which is compact. So the given theorem applies.
- *The completion.* The quaternion algebra (-1,-1) over Q is ramified exactly at 2 and at the real place. So 𝔾(Q_p) = SL_2(Q_p) for every odd p. For p = 2 the group is compact, and the text rightly leaves it out.
- *Proposition C of [FM].* Printed: "There exist irreducible continuous unitary representations π of G = SL_2(Q_p) with H_cb^2(G, π) ≠ 0." No condition on p. Quoted correctly. I also read its proof (free cocompact lattice, induction to L^2(G/Γ), decomposition, double ergodicity). I see no problem.
- *Inflation.* G_p is a direct factor of 𝔾(A). Inclusion followed by projection is the identity, so restriction after inflation is the identity. Injective. Correct.
- *Lattice.* 𝔾(Q) is a lattice in 𝔾(A); [VT], Section 5.D, says this and cites Borel.
- *The complex.* For a locally compact second countable G and a closed subgroup, bounded continuous maps G^(n+1) -> V form a resolution that computes both cohomologies. For discrete Γ it agrees with the definition in Papers A and B (all bounded maps Γ^(n+1) -> E). The inclusion of the invariants is the restriction. This is standard, but the text gives no reference for it; see slip 3.
- *The transfer.* I checked each step by hand. The integrand is right Γ-invariant, because c f(c^{-1} y) = f(y). It is continuous in g, since the action on V is continuous, and V is separable, so the integral makes sense. Continuity of T f: G is second countable, so sequences suffice, and dominated convergence applies because μ is finite. Invariance: substitute hg for g and use that μ is invariant. T commutes with the coboundary. T f = f for G-invariant f, because μ has mass one. Correct.
- *Consistency.* Theorem 1.1 of [VT] gives vanishing for n < 2 rank = 2 only, so degree 2 is not excluded. Theorem 1.13 of [VT] is respected: π extends to the adelic group.
- *Remark at the end of the proof.* Correct by the same argument. A place v with nonzero cohomology is automatically nonarchimedean.
- *Not finitely generated.* Right: finitely many elements have only finitely many primes in their denominators.

**Slips and suggestions**

1. **Too strong.** Claim page, "How to detect it": "So only representations that come from the completions can be seen by the bounded cohomology of Γ". Theorem 1.13 says only that *some nonzero closed submodule* of W extends continuously to 𝔾(A). For example W = π ⊕ σ is seen for every σ, also if σ does not extend. The theorem also does not say that the class comes from that submodule. And it is a necessary condition, not a test. So "has a neat answer" is too much. Proposed:
   "The second part of the question has a partial answer for this group. Every separable dual module is semi-separable, so a theorem of Monod applies (J. reine angew. Math. 640 (2010), Theorem 1.13): if H_b^n(Γ; W) ≠ 0 for some n, then W contains a nonzero closed submodule on which the action of Γ extends continuously to the adelic group. So an irreducible W can be seen only if it comes from the adelic group. By part 2 some of these are seen. The condition is necessary, not sufficient."
   (The trivial module R extends, and it is not seen in positive degrees. This shows that the condition is not sufficient.)
2. **Missing credit.** Claim page, "The question". Right after the quoted sentence, Paper B gives an example in degree two: a group that is boundedly 2-acyclic for R but not for X^sep, namely the lift of Thompson's group T to the line, extended by Z/2. Text 2 mentions this kind of example, Text 1 does not. Proposed addition: "The authors give an example in degree two alone. The question is about all degrees at once."
3. Proof page, "Both sides are computed by the complex of bounded continuous maps": add a reference to [Mo] for this fact. [FM] uses [Mo, Theorems 4.5.2 and 7.2.1] in a similar place. I cannot confirm the best number, as I did not have the book.
4. Claim page, part 2: the name `H^1(Q_p)` for the norm one group looks like a cohomology group. Proposed: `𝔾(Q_p)`, or "the norm one group of H ⊗ Q_p".
5. Proof page, second paragraph: "So Γ = 𝔾(Q)." This does not follow from the sentence before; it is the definition. Proposed: "By definition Γ = 𝔾(Q)." Also "almost simple" should be "almost Q-simple" (it is even absolutely almost simple).
6. Proof page, remark: "a separable unitary representation" should be "a separable continuous unitary representation".
7. Paper B writes the class as 𝔛^{{R}}, with braces around R. The quotation has 𝔛^R. Harmless.
8. The placeholder still stands in the status line.
9. Optional: Γ is dense in G_p (weak approximation), so π stays irreducible as a representation of Γ. This makes part 2 a little stronger.

## Has it been answered already?

I found no earlier answer to either question. I made five web searches. Four gave results, of which I saw excerpts only. The fifth, on degrees 3 and 4 of SL_2(R), failed because of a usage limit; the local copy of Ott's paper settled that point. I also ran word searches in fifteen related papers (for "separable", "commensur-" or "finite index", not every word in every paper). My impression, not checked: part 2 of Text 1 alone may be known to experts, since [FM] calls Proposition C folklore and traces the idea to Burger and Monod. The new input is the vanishing in all degrees for real coefficients, and this comes from the given results.

## What I did not check

- The proofs of the two results taken as given.
- [Mo] in the original: Section 8.6, and the statement on complexes. Section 8.6 fits the way [FM], [VT] and Paper A cite it.
- The original papers of Burger-Monod (degrees 2 and 3) and Hartnick-Ott (degree 4). I saw them only as cited by others.
- The ICM text of Problem A. I compared with the form printed in [FM].
- The references inside the proof of Proposition C of [FM].
- The authors' own search claims. The four extra papers named in Text 1 were at hand; I searched them for key words and did not read them in full. MathSciNet and zbMATH were not searched.
- Theorems 1 and 2 of Text 2, the remark after them, and the list of attempts.
- Nothing was checked with a proof assistant.
