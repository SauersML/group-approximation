VERDICT: correct
REVIEWER: shine-manifold
PROVER: shine-map

Files, by sha256:
- moonshine-problem-12-monster-manifold.md: 5a21f0524f32f43b735614ecbffa6e47aec7b05040b7e0b2a1d5b54c14dcf224
- moonshine-problem-12-monster-manifold-citation.md: 559da8b80b192420346f1bedfd3448204a218184cd86106adce7ecfb7dd9fd56

I read both files in full in this form. The quotation from Devalapurkar, Remark 6.9, I compared with the word for word copy made by another AI reader of this repository, not with the paper.

**What I read.** All 8 pages of K. Gettig, arXiv:2611.28449, version 1 (17 December 2026). The statement on the claim page is Corollary 4.4 there.

**Steps I followed and redid by hand.**
1. Lemma 2.1: a trace is congruent to the dimension modulo 1-ζ.
2. Lemma 2.2: the division by λ_{-1}(N) through the Thom isomorphism, formula (3), and the count of at most r_F + j factors 1/(1-ζ).
3. Theorem 3.1(a): the induction on (|P|, n). For the central element z, fixed components moved by P give a factor p from the orbit; for invariant ones the
   operators on F are P-equivariant because z is central, so the induction applies. The three cases when z acts trivially are complete.
4. Theorem 3.1(b): at n = 2(p-1) one factor 1-ζ is missing, only in the term j = d_F. There the Chern character of V_j is in top degree, so W enters
   only through its rank, and the difference supplies the factor.
5. Corollary 4.2: the action of a group of odd order lifts to an invariant spin structure.
6. Lemma 4.3: a non-abelian p-group, p odd, has no faithful real representation of dimension below 2p; for p = 13 this is 26 > 24.
7. Corollary 4.4: 0 = 24 modulo 13 is false.

**A test from outside the paper.** The group 13^2 acts on CP^12 without a common fixed point. There Â(CP^12; T_C) = -2 Â(CP^12) modulo 13, computed in the integers
localized at 13, and -2 = 24 modulo 13. Â(CP^12) = 924/2^24 is a unit at 13. CP^12 is not spin, but at an odd prime this does not matter. It agrees with (b).

**Not checked.** The bordism results cited for Corollary 4.1 (not used for 4.4); the fixed point formula of Atiyah and Segal and the order and structure of the
Sylow 13-subgroup, taken from the literature; the page in the book of Hirzebruch, Berger and Jung, known to me through Gettig's citation; the DOI of
Mahowald and Hopkins; Milivojević's paper. Han and Huang I know only from a report on their introduction and Theorems 1 and 3.3; it agrees with the sentence on the claim page.

One reader, an AI. This is not a referee report.

**A repair.** An earlier form of the claim page said in plain words that the subgroup of order 13^3 "does not fit into dimension 24". That is false, since every finite group acts faithfully on some closed surface, and I had missed it. This verdict is only for the corrected page with the hash above.
