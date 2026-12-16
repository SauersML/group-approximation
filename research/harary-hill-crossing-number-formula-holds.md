---
rg: 2
id: harary-hill-crossing-number-formula-holds
kind: claim
title: "The crossing number of the complete graph K_n is (1/4) floor(n/2) floor((n-1)/2) floor((n-2)/2) floor((n-3)/2) (OpenAI)"
distinct_from:
  zarankiewicz-crossing-number-formula-holds: "that is the formula for the complete bipartite graphs."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The crossing number of complete graphs*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-crossing-number-of-complete-graphs-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** With the crossing number as in `zarankiewicz-crossing-number-formula-holds`, the complete graph on `n >= 3` vertices has crossing number `(1/4) ⌊n/2⌋ ⌊(n-1)/2⌋ ⌊(n-2)/2⌋ ⌊(n-3)/2⌋`. For `n = 1` and `n = 2` both sides are 0.

**The question it answers.** The conjecture of Harary and Hill that a known drawing is best possible. The paper names computer-assisted proofs for `n = 11`, and so for 12 (Pan and Richter), and for `n = 13`, and so for 14 (Aichholzer), proofs for several special classes of drawings, and a bound that is right in the limit up to a factor greater than `0.98559895` (Balogh, Lidický and Salazar). It also notes that Hebbar and Mangam claimed the formula by counting crossings in constructed drawings, and remarks that such counts give upper bounds only.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Nothing in this form.
