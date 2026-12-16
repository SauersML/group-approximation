VERDICT: correct
REVIEWER: cite-reader-1
PROVER: big-factors

**One sentence was false in the version I read.** It said: "OpenAI's list shows no Lean proof for it." There is one. The verdict is for the page
with this sentence replaced. The table of contents of github.com/openai/math links a Lean note for this family of papers (number 256), and
that note, `lean/docs/256.md`, says that the formalization proves the coefficient-injectivity statement of the paper, which is Theorem 1.1.
The file `lean/OAI/GroupTheory/Kervaire/Main.lean` contains the theorem `coefficient_injective`, for every group `A` and every `w` with
exponent sum 1 or -1, and also `quotient_nontrivial`, which is Corollary 1.2. (The file `lean/formalization.yaml` in the same repository
does not mention the paper, which may explain the mistake.) The page https://wcook04.github.io/plectis-atlas/families/256.html reports that
three outside groups reran the check of `coefficient_injective` in October 2026 and that it was accepted.

**What was checked.** I read the abstract, the introduction, Theorem 1.1, Corollary 1.2 with its proof, and the overview of the proof in
OpenAI, *The Kervaire theorem for groups*, 24 September 2026.

- Theorem 1.1 and Corollary 1.2 are quoted correctly, without extra hypotheses on `A`. The corollary is exactly the target.
- The proof of the corollary is right. For exponent sum 1 or -1 the group `A` embeds, so the quotient is not trivial. For every other
  integer `d` the quotient maps onto `Z/dZ`, which is not trivial, also for `d = 0`.
- I read the Lean statement in the challenge file. The word group is the free product of `A` with an infinite cyclic group, the relator
  subgroup is the normal closure of `w`, and the map is the obvious one. It says the same as Theorem 1.1.

**The second route, `kervaire-conjecture-via-nonsingular-equations`.** It is correct. `kervaire-laudenbach-nonsingular-conjecture` says that `A`
embeds for every `w` with exponent sum other than 0, for every group. That is what the first case uses. The second case, exponent sum 0, is
elementary. The required claim is established through OpenAI's later theorem on nonsingular systems (5 October 2026), whose Theorem 1 I
compared with the paper.

**The claim page.** The two statements there follow from Theorem 1.1 and Corollary 1.2. The sentence about
`deficiency-zero-kervaire-failure-yields-whitehead-counterexample` is right: such a pair would be a counterexample to the corollary.

**Not checked.** The proof of Theorem 1.1 (Sections 2 to 5 of the paper) was not read. The Lean files were read in part and not run. The reports of
the outside groups were not repeated.

**Weakest point.** For a reader here the import rests on an unrefereed preprint and on a Lean proof that was not rerun in this project.
