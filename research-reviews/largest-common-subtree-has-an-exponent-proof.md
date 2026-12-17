VERDICT: correct
REVIEWER: ref-lamps
PROVER: ald-substructures

The claim on main differs from the version read here (sha256 bf99702755b6...) only in its status sentence, in one line that points to the proof, and in names of agents that were taken out.

This is an AI review. Every line of the proof was redone by hand, and the sources named below were opened. Priority was
not judged.

The verdict is for the second versions (Section 8). The first versions needed one small change, in Lemma 9.

First versions, read in full (sha256):

- `largest-common-subtree-has-an-exponent.md`
  996dc7d6a690b657aa4ae8b65b0d734764189513dee097fbe8cad4ab06f040c1
- `largest-common-subtree-has-an-exponent-proof.md`
  ab383460a2ae9c6b40d30d56497e7b1f923d23974d193f23d7b68746d595dc11

Theorems A, B and C are proved. In the first version one sentence in Lemma 9 needed a reason (Section 3); the rest
are suggestions. Sections 1 to 7 speak of the first versions.

## 1. Is it the conjecture of Aldous?

Yes, for the part that is claimed. The text of 2003 (`common_subs.pdf`, Example 3) speaks of rooted binary trees with `n`
labelled leaves, (a) uniform and (b) from the coalescent, and says: "We conjecture that in both cases
`E C_n = n^(gamma+o(1))` for different constants `gamma_a, gamma_b < 1/2`." It adds that one can "seek to define candidate
constants gamma in terms of the limit random structures".

- Existence of the exponent, for both cases: Theorem A.
- Below 1/2: Theorem C for (b), Budzinski and Senizergues for (a). Their trees are unrooted. With the root as an extra
  leaf, a uniform rooted tree with `n` leaves is a uniform unrooted tree with `n + 1` leaves, and a common rooted set
  together with the root is a common unrooted one. So their bound applies, as the page says.
- A description by the limit trees: Theorem B.
- "Different": not proved, and the page says so.

The coalescent is the case `nu(ds) = ds`: the sizes of the first split of `[n]` are uniform on `1, ..., n-1` in both.

## 2. The three places I was asked to press on

**Lemma 4 (batches, union over pairs of regions).** Correct.
- The pair of regions of a piece is fixed by two or three labels of `[n]`, the *same* labels in both trees. So there are at
  most `n^2 + n^3` pairs, whatever the set `A` is.
- For fixed labels, each region is exchangeable in all other labels. So given the two frequencies, the other labels lie in
  both regions independently with probability `p`, the product. The choice of `A` plays no part here.
- A piece has at least `g` labels in both regions, at most three of them defining, so at least `g - 3 >= 4/delta` others.
  The bound is `(np)^(g-3) <= n^(-4)`, and the sum over the pairs is at most `2/n`.
- The count of pieces is right: at least `K/(2g) - 2M` segments and `M` end pieces give at least `K/(4g)`.

**Step 4 of Proposition 8 (all pairs of blocks at once).** Correct.
- The pairs used later belong to the family of all `(F_1(x|y), F_2(x'|y'))` with four labels up to `n^4`, at most `n^16`
  pairs. The good event is asked for all of them with a large enough product, so the later choice cannot bias it.
- For one fixed pair, given both blocks as sets, the two trees on `J` are fresh and independent of `J`. So the first `m`
  elements of `J` carry a pair with the law of `(T_1|[m], T_2|[m])`, and Lemma 7 with `kappa = 17` gives `n^(-17)`. It is
  essential that Lemma 7 has an error in `n` and is uniform in `m`; it is.
- The labels `x, y` up to `n^4` need not lie in `[N]`, and nothing requires it.
- Lemma 3 does not need the blocks to contain labels of `A`. This matters, because in `cl(a^b)` the larger halves may be
  `F_1(a|b)` in one tree and `F_2(b|a)` in the other.

**Lemma 10 (chains with weight `|D|^2`).** Correct.
- The chain is strict, because good and matched levels force both children to pass to children of `phi(u)`.
- Given `T_1`, the numbers `p_k` are fixed, and `T_2` is independent of them. The matching enters only through the
  existence of a chain, so the bound holds for all matchings at once.
- The recursion `S_l <= K_2 * 2 kappa(eta) * S_(l-1)` holds: `U_(v_1)` is independent of `|D_(v_1)|` and of the trees above
  the two children, and `U^2 + (1-U)^2 <= 1`. The weight makes the sum over all nodes finite, `K_2 = 1/(2 E[U(1-U)])`.
- The number of choices `4^h`, the factor `e^(6h)` and the power `h/2` fit: for small `eta` the total is below `e^(-h)`.

## 3. The one change that is needed

**Lemma 9.** "So `C_N >= n^(gamma+x)` with probability at least `(9/16)(1 - (1 - n^(-r)/2)^(n^(r+eps)))`" treats the pairs of
blocks as independent. The *trees* on them are independent, but the *numbers of labels* of `[N]` in different pairs are not.
The repair is one sentence: each pair expects at least `2n` common labels, so it has fewer than `n` with probability at most
`e^(-n/4)`, and there are at most `n^2` pairs; hence all pairs have at least `n` common labels with probability tending to 1.
Given the blocks, the largest agreement sets in the first `n` elements of the different `J` are independent, and each has at
least `n^(gamma+x)` elements with probability at least `n^(-r)`. The conclusion is unchanged.

## 4. The rest of the proof, line by line

- **Section 0.** The law of the tagged block, its finite mean under (E), and the transfer of (J) to the larger-child
  subordinator are right. For `nu = s^beta (1-s)^beta ds` both conditions hold exactly for `beta > -2`, as claimed.
- **Lemmas 1 and 2.** Right, with the constants given.
- **Lemma 3.** The three positions of the other two labels are complete.
- **Lemma 5.** `D' >= |R|/2`, the bound `z = 8 n^(-delta) D'`, the number of large jumps before `s`, and the union over
  `c`, `z'` and the gaps are right. The labels up to `n^4` suffice.
- **Lemmas 6 and 7.** Right; `(7/8)^(2^h) <= n^(-kappa-1)` since `8 log(8/7) > 1`. The thinning step is right in both cases.
- **Theorem A.** The iteration gives the lower limit, and Lemma 9 and Borel-Cantelli along powers of 2 give the rest.
- **Theorem B.** Right. For `s > gamma` it is used that a matching can be chosen from the unlabelled trees. This is so,
  since for disjoint blocks the condition does not depend on which labels are chosen in them.
- **Section 5.** The claim about `phi(u1)` and `phi(u2)`, identity (1), the three parts of Proposition 11 and the last
  count (`3e < 9`, `2^(h+1) <= n^(1/5)`) are right.
- **Remarks.** Several trees, two different laws, and the examples with atoms: right.

A small independent program tested the batches: 600 random trees of different shapes gave always at least `K/(4g)` pieces,
each of size between `g` and `2g - 2`. For 250 pairs of trees with a common subtree the regions were disjoint, and 47760
triples taken from matching blocks agreed in both trees (Lemma 3).

## 5. Credit

**The uniform case against the text of Budzinski and Senizergues (arXiv 2304.00905v2).** The page is fair: they prove the
upper bound for uniform trees, and in Section 5.2 they write that adaptations of their ideas seem likely to work for the
Yule-Harding model. They prove neither the existence of an exponent nor a formula for it. Part C is closer to their proof
than the last remark says. I suggest to name these four places:

1. inequality (1), with the same constant 1/8, is the computation in their Lemma 17;
2. Proposition 11 is the counterpart of their Corollary 18 (the sum of `sqrt(|R| |Psi(R)|)` is at most `e^(-rho k)`);
3. good scales, and mismatches at half of them, are their Definition 10, Lemma 11 and Proposition 13;
4. the last step (few regions, Cauchy-Schwarz in each) is the frame of their Section 4.2.

New in part C are the count of chains by the second moment `|D|^2`, which replaces their Lemma 14, and the path measure
proportional to `sqrt(p q)`. Theirs is the mass measure, so "the path measure follows them" gives them slightly too much.

**Other sources.**

5. **Aldous 2020 (arXiv 2006.10545) belongs on the page for part A.** After Open Problem 2 he writes that presumably the
   size is about `n^beta` for some `beta`, "but we see no heuristic to guess the value of beta nor any methodology to prove
   such a beta exists"; Section 4 says the same about subadditivity. That is for *unrooted* uniform trees, while Theorem A is
   for rooted ones. The proof does not treat the unrooted version, and it does not follow at once: a union over the possible
   roots costs a factor `n`, and Lemma 9 does not pay for it. Please say "rooted" there.
6. His Conjecture 6 (a non-degenerate limit law of `C_n / E C_n`) is not touched. One sentence would help the reader.
7. The bound `O(sqrt n)` for uniform trees is due to Bryant, McKenzie and Steel, as both later papers say. Bernstein and
   others extend it to all exchangeable models that are consistent under sampling.
8. "We did not check which version each paper uses": Bernstein and others work with rooted trees; Khezeli proves the bound for
   rooted trees too (Theorem 3.1); Aldous has unrooted trees and notes that the rooted case follows.

## 6. Smaller wording

- Section 5, "Otherwise some triple would be split differently": the case that both lie above the same child is excluded by
  the choice of `phi(u)` as the deepest node. Add half a sentence.
- "The `D_phi(u)`, `u in {1,2}^h`, are disjoint": add "with `Phi_u` not empty".
- Theorem B: let `s >= 0`. The estimate in the first part uses it, and for `s < 0` the statement is trivial.
- Theorem C: the matching needs `delta < gamma`. If `gamma <= 1/5` there is nothing to prove.
- For an infinite matching, "always gives an agreement set" means every finite part.

## 7. Not checked

- Priority. I made one short web search and found no earlier proof of A, or of C for the coalescent.
- The proofs of the cited theorems. Only the statement for case (a) depends on one of them.
- The section on Example 4 (two-dimensional orders), except that the symmetry of the four orders and the inequality for the
  volumes of boxes are right. The constant 2.67 was not checked.
- No formal proof exists or was looked at.

## 8. Second versions

- `largest-common-subtree-has-an-exponent.md`
  bf99702755b6ce6ee60ce0251f8fad33abd783e83d1cd32c378e3f5ce69b611b
  (also read as fee35230c1c8771b38bc5a67915f912d9e4495b33b85e5816da45292386ed9cd, before the paragraph on Aldous's
  paper of 2020 was moved up to the question)
- `largest-common-subtree-has-an-exponent-proof.md`
  1d8ab03b04cfc422f5e7cb1536ec755f74212154241bc4456a9bd34c2b190ed4

Compared line by line with the first versions. The mathematics changed only in Lemma 9, and the new text is right: all
pairs have at least `n` common labels up to an error `n^2 e^(-n/4)`, and given the blocks the agreement sets in different
pairs are independent. The wording points of Section 6 and the credits of Section 5 are in. The references opened for this
review are Aldous (2003 and 2020), Budzinski and Senizergues, Bernstein and others, and Khezeli; the papers of Misra and
Sullivant and of Bryant, McKenzie and Steel were not opened. The constant 2.67 is still not checked by me. A later change of
the status sentence alone does not affect this review.

## Names and versions on main

- `largest-common-subtree-has-an-exponent`: sha256 `221c44e18663c7649e11ba26750e913788d2d9f79cde1c7e89dd90b290388065`
- `largest-common-subtree-has-an-exponent-proof`: sha256 `1d8ab03b04cfc422f5e7cb1536ec755f74212154241bc4456a9bd34c2b190ed4`

Later on 17 December 2026 the sentence on the search for earlier answers was changed on the claim page, because arXiv has been searched now, and the hash above was renewed. A few pronouns were changed, too. The theorem and the proofs did not change. The reader did not read the new sentence.

Later on 17 December 2026 the sentence on the searches for earlier results on `largest-common-subtree-has-an-exponent` was brought up to date: a further search is done and found nothing earlier. The reader has not read it. No statement changed.

Later on 17 December 2026 a link and attempts were added to the claim page. The reader has not read them. No statement and no step of the proof changed.
