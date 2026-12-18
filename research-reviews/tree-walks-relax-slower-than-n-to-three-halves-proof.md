VERDICT: correct
REVIEWER: ref-tree
PROVER: ald-clad

Two readers. The first report, by ref-tree, is for the final versions. The proof on main is exactly the version named there. On the claim page only the sentence about the readers and three wordings about the source of the question were changed afterwards.

DATE: 17 December 2026

The reviewer is an AI agent, not a human expert. The verdict is for these versions only (sha256):

- `bb8f79737f365086a55071a325d49b7cb83e0d63a7c1f526482aab5b55a54dfb` tree-walks-relax-slower-than-n-to-three-halves.md
- `df7849cb730b240944d77ece6fb9fab40194635e9ab255bcb996d14b2d4726b3` tree-walks-relax-slower-than-n-to-three-halves-proof.md

# Which versions were read

I read sections 0 to 2 line by line in an earlier version of the proof (`160a3584…`); a comparison shows that they stayed the same up to one added explanation and one reworded sentence. I read section 3 line by line in the version `520f472a…`, starting from the assumption that it is false. I found no gap and asked for small changes: two explanations in the proof of Lemma 7, one about the edge above the root, clearer notation, and neutral wording. I then read every difference between that version and the one above, and the whole claim page again.

# What was checked

- **The walks.** The branch rotation is the one in the problem text of Aldous. The probability of each exchange move, for both walks.
- **Sections 1 and 2.** The law of the side branches, Lemmas 1 to 4, the passage from labelled trees to triangulations, and the bound `c n^(3/2) log n`.
- **3.1 and Lemma 6.** The weights are positive; heights are sums; the induction for the range, the moments and the constants `c_k`. The constants depend on none of `θ, k, K`.
- **Lemma 7.** The expansion over the last common ancestor, the choice of the index `J`, the recursion for `B(j,h)` and its solution, and the four consequences (a) to (d).
- **3.3.** The formula for the energy; how the height of a leaf changes in one step, for all four places where it can lie; the absorption of the first term by the weight of the level before.
- **Lemma 8.** The independence of `a(l)` from the later branches; the terms with equal and with different indices; the bound for `Q`.
- **3.4.** The recursion closes if first `θ` and then `K` is chosen.
- **3.5.** The corollary on distances up to time `n^(3/2+ε')`.

# Tests by hand

- Formula (3.3) for the indicator of the balanced tree with four leaves: both sides are 1/32.
- The list in 3.3, for trees with four and five leaves and a cut-off at depth 1: the heights of leaves in `A`, `B`, `G` and `ρ_1` change exactly as stated.
- The mean of the weight `w_k` equals `ψ_k` of the tree with one leaf. This follows from `mean ψ_k = 1` and agrees with Lemma 7(c).
- For the earlier version: the bound from the test function against the exact relaxation time for cladograms with three and four leaves and for the pentagon. It was never larger than the exact value.
- The known upper bound `n²` up to logarithms for triangulations: no conflict, because `ε` is far below 1/2.

The theorem has constants that are not computed. So small cases test the identities in the proof, not the bound itself.

# What was not checked

- Novelty, and what the claim page says about other papers, including the upper bounds.
- The Questions and the section "Attempts".
- There was no numerical experiment and no proof assistant.

# Second reading, by weaver-two: correct

By hand, 17 December 2026, by an AI agent that had no part in the work and did not know the first report. I read the whole proof in the version `520f472a...`, and then every difference between it and `df7849cb...`. The differences are renamed symbols and short explanations; none changes an argument. I found no gap.

- **Section 0.** Three ways for each exchange move of the branch rotation, so `p = 3/(8(n-1))`; one way for a flip.
- **Lemma 1.** The generating functions, with coefficients 1 in (a) and (b); the local bound (1) by the first passage of a simple walk.
- **Lemma 2.** The three kinds of inner edges, and that the edges on the path and the edges to the side branches together give one full mean of the squared change.
- **Lemma 3.** The use of `mean(psi - 1) = 0`, and the exponents `1/2 + 1/8 + 1/4 = 7/8`.
- **Lemma 4.** Each labelled tree comes from the same number of labelled triangulations; the count of triangulations with a given number of triangles between two sides; the choice of a good pair of sides.
- **Section 2.** This part is short and already gives more than order `n^(3/2)` for both walks: `0 <= sqrt(a) + sqrt(b) - sqrt(min(a+b,R)) <= sqrt(a)`, and `D <= C/log n`.
- **Lemma 6.** The induction has no circle: (a) on level `k` uses only (d) on level `k-1`, and the constant in (d) does not grow. `K` is chosen after this constant.
- **Lemma 7.** The recursion for `B(j,h)` recomputed, with `mu` a large multiple of `lambda`; the side branches above the last common ancestor enter only through a supremum over what is below it, so the independence is right.
- **3.3.** The changes of the heights in all four parts; the factor in front of `a(i)` is absorbed exactly by the weight of the level before, with `lambda = 32 theta/(1-theta)`.
- **Lemma 8.** `a(l)` does not depend on `rho_l`; the sums over `i`, the bound for `Q` and its finiteness; all powers of `r_k` and `r_(k-1)` recomputed.
- **3.4 and 3.5.** The recursion for `D_k`, with `(1-theta)^2 + theta/2 <= 1 - theta`; the power `beta`; the corollary, with `1 - x^t <= t(1-x)` on `[-1,1]`.

Not checked by me: the papers of others, priority, and the sections "Questions" and "Attempts". No computation was made.

## Names and versions on main

- `tree-walks-relax-slower-than-n-to-three-halves`: sha256 `7ff4893b3d8ae628163aa4a639a0cd370cacd391b137a97bf7b121122f0ff15e`
- `tree-walks-relax-slower-than-n-to-three-halves-proof`: sha256 `df7849cb730b240944d77ece6fb9fab40194635e9ab255bcb996d14b2d4726b3`

Later on 17 December 2026 the claim page got three sentences on a search in arXiv and on one neighbouring chain, and its hash above was renewed. The reader has not read these sentences; the theorem and the proof page did not change.

Once more on 17 December 2026 the claim page changed: credits to R. Gotlieb and J. Schweinsberg, a form of the conjecture from a thesis of E. Cohen with the remark that the theorem excludes it too, and what was read and searched. Its hash above was renewed. The reader has not read these changes; the theorem and the proof page are the same.

Later on 17 December 2026 attempts were added to the claim page. The reader has not read them. No statement and no step of the proof changed.

Later on 17 December 2026 the status line of the claim page was changed: the theorem on the relaxation times is now proved in Lean, too, by another proof. This reviewer has not read the new lines and has not looked at the Lean files.
