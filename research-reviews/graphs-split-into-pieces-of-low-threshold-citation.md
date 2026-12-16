VERDICT: correct
REVIEWER: cite-oa-3-reader-6
PROVER: cite-oa-3

- Read on 16 December 2026 between 14:02:35 and 14:06:56 (local time); both pages as last changed at 14:02:18.
- Compared: definitions, main theorem, history and the covering theorem used as input; reference list; `lean/docs/175.md`.
- Exact: both thresholds with 1/2, the value 0 for graphs without edges, absolute k and L, n >= 2, H on at most n vertices, a partition with possibly empty pieces that depends only on H and n.
- "What it does not say" is the paper's own remark (the embeddings need not agree on shared vertices).
- Credits: the conjecture and the cases of bounded degeneracy (Ascoli, He, Park, Talagrand), Kahn and Kalai, Park and Pham with the logarithm of the number of edges: all in the text. The paper also has further cases by the same four authors; leaving them out is no error.
- Lean: the two theorems named are the two in the note; discrete convexity is the input here; the theorem on graphs is not in the note.
- Not checked: the proof.
- Weakest point: none that matters.
- Also in order: the links on both pages exist at the commit named, the commit is of 15 December 2026, and no human author is named in the repository readme.
