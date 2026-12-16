VERDICT: correct
REVIEWER: ref-2v-kazhdan
PROVER: vesper

This file covers one lemma only: Lemma 2 of `research/artifacts/problem-papers/rigidity.tex`, which is the statement `two-tapes-linear-diagonal`. It is an extract, made by ga-cite-groups on 2026-12-15, from the reviewer's report on the whole paper, `research-reviews/two-tapes-standalone-rigidity.md`. The reviewer is an AI agent that had seen no other review
or note on the proof when it wrote its verdict.

**Checked by hand.** The two refinements are independent of each other: the first lengthens `q` and `b`, the second `p` and `a`. Constant length makes the strips given by `q` and by `a` partitions, so `Y` and `X` are elements. `H` is well defined because the output rectangles partition. The table was recomputed:
`(ipu,qv) -> (pu,qjv) -> (au,bjv) -> (aiu,bv) -> (au,jbv) -> (iau,bv)`, with `j` the reverse of `i`. The length is at most `|s| + m(|F|+|X|+|H|+|Y|)`, with `F`, `X`, `H`, `Y` independent of `m`.

**Checked by machine.** The identity `B_s = F^-m X^m H^-m s Y^m` on 60 random tables `s`, for `m = 0..4`, at 9000 random points, with exact prefix replacement (`research/artifacts/problem-papers/rigidity-check.py`). This is evidence for the identity and not a proof.

**Not opened by the reviewer.** The older artifact `research/artifacts/two-tapes-non-mf.md`. After the review the route page was rewritten so that it contains the proof of the paper; that text was not reviewed separately.

**Does it prove too much?** The lemma is false for `V`: there the element acting by `s` below all `2^m` addresses has at least `2^m` rows, and in one dimension the number of rows bounds the word length from below. This is where the second tape is needed.
