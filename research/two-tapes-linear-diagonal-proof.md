---
rg: 2
id: two-tapes-linear-diagonal-proof
kind: route
title: "Park the address on the second stream and rotate the output back"
target: two-tapes-linear-diagonal
requires: []
artifacts:
  - research/artifacts/problem-papers/rigidity.tex
  - research/artifacts/two-tapes-non-mf.md
---

This is Lemma 2 of `research/artifacts/problem-papers/rigidity.tex`. Section 1 of `two-tapes-non-mf.md` gives the same argument.

Write the element `s` as a table of rows `(pu, qv) -> (au, bv)`. Refine the rows until all `q` have the same length and all `a` have the same length. The two refinements are independent of each other: the first lengthens `q` and `b`, the second `p` and `a`.

Let `F(cu, v) = (u, cv)` move one bit from the first tape to the second. Let `Y`, `H` and `X` apply `F` to the tails inside the strips given by the prefixes `q`, inside the output rectangles `(a,b)`, and inside the strips given by the prefixes `a`. The strips and the output rectangles are partitions, so `F`, `Y`, `H`, `X` are four fixed
elements of `2V`. For an address `i` of length `m` let `j` be `i` read backwards. Then

    (ipu, qv)  -Y^m->  (pu, qjv)  -s->  (au, bjv)  -H^(-m)->  (aiu, bv)  -X^m->  (au, jbv)  -F^(-m)->  (iau, bv).

So `F^(-m) X^m H^(-m) s Y^m` acts by `s` below every address `i` of length `m`. Its word length is at most `|s| + m(|F| + |X| + |H| + |Y|)`, which is `O_s(m+1)`.
