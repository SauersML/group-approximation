---
rg: 2
id: clique-free-graphs-have-large-independent-sets
kind: claim
title: "For fixed r, a graph on n vertices with average degree d >= 2 and without a clique of size r has an independent set of order n log(d)/d (OpenAI)"
---
**ESTABLISHED (literature import)** by `clique-free-graphs-large-independent-sets-via-openai`. The theorem is due to
OpenAI, [*A logarithmic independence bound for clique-free graphs*](https://github.com/openai/math/tree/main/preprints/A-Logarithmic-Independence-Bound-for-Clique-Free-Graphs-September-25-2026), 25 September 2026.

**In plain words.** People at a party know on average `d` others. One wants a large group in which nobody knows anybody. In general a group of about `n/d` people is the best that one can promise. If there are no `r` people who all know each other, one can promise more, by a factor of about `log d`.

**Statement.** For every integer `r >= 4` there is a constant `c > 0` such that every finite simple graph with `n` vertices and average degree `d >= 2` that contains no clique of size `r` has an independent set of at least `c n log(d)/d` vertices.

**History, as told in the paper.** This is a conjecture of Ajtai, Erdos, Komlos and Szemeredi. For graphs without triangles it is a theorem of Ajtai, Komlos and Szemeredi, and Shearer improved the constant to `1 - o(1)` for large `d`. For `r >= 4` Ajtai, Erdos, Komlos and Szemeredi had the bound with `log log d` in place of `log d`, and Shearer with `log(d)/log log d`. Later refinements (Davies, Kang, Pirot and Sereni; Dhawan) still lose a factor of this kind for a fixed clique. Under stronger hypotheses the bound was known
(Alon; Davies; Dhawan, Janzer and Methuku).

**What it gives us.** No page here depends on it yet.

**Not said.** The order of the bound cannot be improved, already for graphs without triangles; that was known. The constant is not optimized. By OpenAI's list, a later paper of 5 October 2026 has a theorem on colourings of such graphs; we have not read it for this page.
