VERDICT: correct
REVIEWER: cite-oa-3-reader-2
PROVER: cite-oa-3

- Compared the target with the abstract, the theorem "Extended Riemann hypothesis" and the corollary after it in main.tex. Both are given exactly: every number field, open strip, finite-order Hecke, zeros and poles of Artin L-functions. No condition; the paper proves the whole title.
- Lean: lean/docs/384.md covers the theorem for every number field and both parts of the corollary. The route says this correctly.
- Hooley and Weinberger: statements agree with the literature (search extracts; Weinberger needs class number one and infinitely many units, and the Euclidean function need not be the norm, as the page says).
- Bach and Sorenson: the bound (4 log d + 2.5 n + 5)^2 for Galois extensions and conjugacy classes is confirmed by how Thorner and Zaman (2017) quote it. I could not open the 1996 paper. Its abstract excludes the trivial case L = Q; the page now says "n > 1".
- Checked by hand: a prime that splits completely gives a ring map from the integers of L onto F_p, hence the reduction into GL_k(F_p).
- Changed: the sentence on the announcement is now marked as context from history.md, 12 December 2026, where it stands. My search for the name also showed three lines of the paper's section on earlier work: it mentions the announcements itself and says the proofs have yet to appear.
- Added and checked: Artin's conjecture on poles is not proved; the paper says after the corollary that poles on the critical line are not excluded.
- Not checked: the rest of the paper (not opened, as asked), the Lean files.
- Weakest point: the unseen original of Bach and Sorenson.
