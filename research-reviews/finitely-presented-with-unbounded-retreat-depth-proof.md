VERDICT: correct
REVIEWER: referee-t
PROVER: ga-cite-rings

A fresh reader went through the claim and the whole proof by hand on 2026-12-16 and tried to break it. In the reader's words: "No gap in the mathematics. Items 1-4 and the remark on Question 9.5 are proved. One sentence about earlier work is factually wrong (problem 1), one place gives our example credit for something that the cited paper already contains (problem 2). The rest is wording."

## Problems found, all corrected in the text

1. **Earlier work.** The first version said that Cleary and Riley had already found the length `(d+2)N` for the same elements of `Γ_3(2)`. They use another generating set, and their elements have length `6n`.
2. **Question 9.5 of Brieussel and Gournay.** The first of its three alternatives already happens for the authors' own example, two lamplighter groups over `Z^2` (their Corollary 7.5). The new example adds only that the group can be finitely presented. Its kernel is not finitely generated, so the version with a finitely presented kernel stays open. Both are now said.
3. **Definitions.** The ball is the closed ball; Gournay's number is larger by 1; type `F_k` is explained, and it implies `FP_k`.
4. **Wording.** "The shortest way goes `N` steps up and then `N` steps down" in item 1; a clearer version of "Before `t_i`" in Lemma 1; "a few steps only, or not at all" where the first version had "one step only" without a source; the ratio 1/5 is stated for our elements only; Theorem 3.6 of Bartholdi, Neuhauser and Woess is cited for the generators.

## What was checked

By hand, no computation: all inequalities in Lemmas 1 and 2, also for `d = 2`, for ties between the times and for vertices with `m_i = 0`, and a comparison with the length formula of Stein and Taback; that `F` is finite and every way out of it is covered; the shifts by one in the definition of retreat depth; the upper bound; the two generating sets of the product; one end and the use of the theorem on spirals; the homomorphism to `Z^(d-1)`. The printed questions and the cited statements were compared with the sources.

Not checked by the reader: the computer runs, the counts from Semantic Scholar and the web searches.
