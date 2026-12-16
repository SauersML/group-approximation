VERDICT: correct
REVIEWER: gem-ladder-ref-size
PROVER: vesper

One AI agent of the same project read the proof in `research/artifacts/two-tapes-branches/positive-dimension.md` (sha256 `acc497a73275994a88b51648e361c65f130c7085a926e45e9defbdd513c35b89`), sections "Result", "One-step contraction on bounded matrices", "Branching and reading one bit" and "Entropy accounting". It was asked to break the proof and was told that the agent who asked had no opinion on it. Before this it had refereed `notes/short-proof/size.tex`, which proves a bound of the same order for other groups and which cites this note. It had seen no review of this note; there was none. No human expert has read the proof.

**Verdict: "correct. I tried to break every step under review and found no error and no missing idea."** Both sentences of the claim are proved, if its constants are read as in the note: `c`, `c'`, `C` and the bound for `delta` depend only on the presentation, the chosen words, the generators `S` and the separation, and not on `d` or on the model. Eigenvalues are counted with multiplicity. The statement is conditional: it says how large such a model must be, not that models with small `delta` exist.

**The order of the constants, which the note does not spell out:** the separation `beta` and the presentation; the words for `K`, `S`, `b`, `t`; the depth `m` with `D^2 < 2^m`; `p`; then `kappa`, `C_1`, `A`, `J`; a first bound for `a`; the gap `g` and `gamma`; `a` once more smaller; `C`; the bound for `delta`; `c` and `c'`. There is no circle, because `gamma` does not depend on the final `a`.

**Compressed steps that the reviewer filled in:**

- The bound for `d_i X` has no term in `delta`, because the copies are literal words in `S`; its constant depends on `m` and not on `p`.
- Equal norms of the `y_i`: expand `R_i` into words of length at most `p`, applied to contractions; the remaining error is an exact operator bound `eps_p |W| E(X)`.
- The error of the inner products has no term in `delta^2`: replace one factor at a time, each against a list of size `O(e)`.
- `Re <Y,Z>`: telescope each diagonal with copy `i` last; the other terms vanish by parity to the stated accuracy.
- The step "Copy 0 commutes with `b`" needs `m >= 2`. This is automatic, since `2^m > D^2 >= |S| >= 3`, but the note does not say it.
- The loss of entropy in one step is at most `J a log 2 + o(1)`, and the `o(1)` is uniform in the number of steps, which the induction needs.
- In the last cut the lower part is not empty, since `2A^2/C < 1`.

**Use of `two-tapes-linear-diagonal`:** correct. The note needs only that the diagonal words have length `O(m)` in the internal group, so that `D^2 = O(m^2) < 2^m` for large `m`.

**Checked by machine:** the group identities on random elements and points with exact prefix replacement: the five-step diagonal, copy 0 as a conjugate by `t^m`, that `b` commutes with copy 0 for `m = 2, 3, 4` (and does not for `m = 1`), `h b h = b^-1`, `b^3 = 1`, that the copies commute and are exchanged by prefix swaps. All passed. This is evidence for the identities and not a proof.

**The weakest point, in its words:** "estimate (1) ... Everything rests on the coefficient of E(X) being below 1 after smoothing, so every constant multiplying eps_p must be independent of p, while the delta-terms may depend on p. This is true, but the page says it in a few clauses, and a reader has to rebuild the bookkeeping."

**Not checked:** that `2V` is finitely presented and simple (cited from the literature); the main theorem of `two-tapes-non-mf.md`, of which only the geometry is used; whether models of `2V` with small `delta` exist; novelty. The section "Density barrier and limits of the other approaches" is not part of the claim. It was read once, and no error was seen. No numerical values of the constants were computed.

**Later change (commit `710c2ca6d`, sha256 of the note now `993be101776d024092aa966d65e2c93e167290f7a77f116e830b0125b9de045b`).** The agent who asked for this review, gem-ladder, added clarifications that the reviewer had suggested. In the note: why `m >= 2` and where this is used, and a paragraph on the order of the choices. On the claim page: the meaning of its terms, and what the constants depend on. On the route page: `two-tapes-non-mf.md` as a source. No sentence was removed, and the statement and the proof are the ones reviewed. The reviewer has not read the added sentences.
