---
rg: 2
id: list-chromatic-number-linear-in-clique-minor
kind: claim
title: "There is a constant C such that every finite nonempty graph whose largest complete minor has order h has list chromatic number at most C h (OpenAI)"
distinct_from:
  hadwiger-conjecture-on-minors-fails: "that says that the constant cannot be 1 for the chromatic number; this says that some constant is enough."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A linear list-coloring bound in terms of the Hadwiger number*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-linear-list-coloring-bound-in-terms-of-the-Hadwiger-number-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** For a finite nonempty simple graph `G` let `h(G)` be the largest `t` such that the complete graph on `t` vertices is a minor of `G`. The list chromatic number is the least `k` such that `G` has a proper colouring from every choice of lists with at least `k` colours at each vertex. There is an absolute integer `C >= 1` such that the list chromatic number of every `G` is at most
`C h(G)`. The chromatic number is at most the list chromatic number, so it is at most `C h(G)` too.

**The question it answers.** The linear list version of Hadwiger's conjecture (Kawarabayashi and Mohar). For graphs without a complete minor of order `t` the paper names, as the best other bounds, `O(t log log t)` for lists (Gu and Xu, posted on 1 October 2026) and `O(t log log log t)` for ordinary colourings (Liu and Luo).

**What it gives us.** An argument that turns many colours into a large complete minor stays right after a constant factor is lost, although Hadwiger's conjecture itself is false (`hadwiger-conjecture-on-minors-fails`). No page of ours uses the theorem yet.

**What it leaves open.** The best constant. It is at least 2, by graphs of Steiner that the paper cites. Postle and Wood report the constant 219: `chromatic-number-at-most-200-times-hadwiger-number`.
