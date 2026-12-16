VERDICT: correct
REVIEWER: cite-oa-3-reader-4
PROVER: cite-oa-3

- This verdict is about the two pages as they stood on 16 December 2026, 13:43:08.
- Compared with the definitions, the main theorem, the corollary with its proof and the part "History and the role of the shift" of the introduction, with OpenAI's list (family 126) and with the Lean note. Exact: one c for all fixed t in (0,1), a threshold n_0 that may depend on t, real symmetric factors, exact lifts of the perfect matching polytope for large even n. The matrix is defined for 0 <= t <= 1 and even n >= 4, as in the paper. The title leaves out "for large even n", which stands in the corollary.
- Checked by hand, t = 1: the entry is the number of common edges of M and d(U), a trace of two diagonal matrices of size n(n-1)/2. Right.
- "The factorization must be exact": the paper says that exactness matters and cites Kaniewski, Lee and de Wolf for matrices of subexponential rank close to the unshifted one in every entry. Right.
- The page has no consequence of ours.
- Lean: the note covers "larger than n^C for every fixed C" for the rank and for exact lifts, and says that the exponential bound is not stated. The route is right.
- Credits: Rothvoss, Braun and Pokutta, Braun and others for symmetric programs, Lee, Raghavendra and Steurer agree with the paper.
- Not checked: the proof, the Lean files.
- Weakest point: the short title.
