VERDICT: correct
REVIEWER: nil-1
PROVER: nil-3

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** On 16 December 2026: the record page for Kourovka 18.29, the file with the final Lean theorem at the pinned commit, the definitions it uses, their proof sketch, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300v52). Theorem name, commit, date, links, Lean version and the three axioms on the two pages agree with these. The record names no outside reader of the proof; the status line says the same.

**The question.** Asked by A. F. Vasil'ev, 2014. Right.

**The statement.** I compared the list of rules clause by clause: finite, soluble, the trivial group, isomorphic copies, normal subgroups, products of two normal members, and soluble products `AB` of two abnormal members. Lean tests abnormality with all subgroups that contain `A` and `gAg^{-1}`; this is the definition on the page. Point 1 is the final theorem, point 2 is `hereditary`, point 3 is `mem_iff_clean`, with the same relation between primes.

**What the Lean statement does not say.** Point 3 says how a given class is determined by its primes and the relation. That each division of a set of primes into blocks really gives such a class is not in the Lean file and not in the sketch.

**Remarks of the page.** The sentence "these classes are known completely" needs this converse. It is true, and I checked it. Let `G = AB` be a smallest group outside the class with `A`, `B` abnormal in `G` and in the class. Then `G = N ⋊ M` with a `p`-group `N` that is its own centralizer and the only minimal normal subgroup, and `M = M_1 × M'`, where `M_1` belongs to the block of `p` and `M' ≠ 1` to the others. The parts `A'`, `B'` of `A`, `B` outside the block give `M' = A'B'`, so a nontrivial irreducible module of `M'` cannot have fixed vectors under both. Say `C_N(A') = 0`; then `A` lies in a conjugate of `M`. Counting in `N` then forces `C_N(B') = N`, so `B' = 1`, which is not abnormal in `M'`.
