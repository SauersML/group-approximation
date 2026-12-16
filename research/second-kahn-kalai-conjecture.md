---
rg: 2
id: second-kahn-kalai-conjecture
kind: claim
title: "A random graph contains a given graph as soon as all its parts are expected, up to one logarithm (OpenAI)"
---
**ESTABLISHED (literature import)** by `second-kahn-kalai-conjecture-via-openai`. The theorem is due to
OpenAI, [*The second Kahn–Kalai conjecture*](https://github.com/openai/math/tree/main/preprints/The-second-Kahn-Kalai-conjecture-September-24-2026), 24 September 2026.

**In plain words.** How many random connections does a network need until it contains a given pattern? Surely so many that each part of the pattern is expected to occur at
least about once. This trivial condition is almost enough: a logarithmic factor more, and the whole pattern is there.

**Statement.** Let `H` be a graph with `h >= 1` edges and at most `n` vertices, `n >= 2`. Let `p_c` be the probability at which the random graph `G(n, p)` contains a copy of `H` with probability
one half, and `p_E` the least `p` for which every subgraph of `H` has at least `1/2` expected copies in `G(n, p)`. Then

```text
p_E  <=  p_c  <=  2048 e^50 p_E (1 + log_2 h).
```

(If the right side is larger than one, the second inequality says nothing.) The graph `H` may depend on `n`.

**History, as told in the paper.** This is the second conjecture of Kahn and Kalai. The first, more abstract one was proved by Park and Pham, after a fractional form by Frankston, Kahn, Narayanan and Park; it does
not give this one, because it uses a different and larger threshold than `p_E`. With another graph threshold Mossel, Niles-Weed, Sun and Zadik had one logarithm. For `p_E` itself Dubroff, Kahn
and Park had three logarithms, and one if `p_E < 1/(3n)`. Tran came down to two, and to one for trees and some other classes. The proof uses Tran's way of choosing subgraphs and a resampling argument of Mossel, Niles-Weed, Sun and Zadik. A logarithm is needed in general: for a perfect matching
`p_E` is of order `1/n` and `p_c` of order `(log n)/n`.

**What it gives us.** No page here depends on it yet.

**Not said.** The constant is explicit but not meant to be good.
