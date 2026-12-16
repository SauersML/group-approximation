---
rg: 2
id: random-k-sat-has-a-threshold-for-every-k
kind: claim
title: "For every clause size random formulas change from solvable to unsolvable at one fixed density (Carenini)"
---
**ESTABLISHED (literature import)** by `random-k-sat-threshold-for-every-k-via-openai`. The theorem is due to
Gaia Carenini, *A polynomial scaling window for random k-SAT and a proof of the satisfiability conjecture*, Electronic Colloquium on Computational Complexity, Report TR26-229, 5 October 2026.
An alternative proof is in OpenAI, [*A Limiting Satisfiability Threshold for Every Fixed Clause Size*](https://github.com/openai/math/tree/main/preprints/A-Limiting-Satisfiability-Threshold-for-Every-Fixed-Clause-Size-September-25-2026), 25 September 2026;
this is the paper that we read. It gives Carenini the priority, although the date on it is earlier; OpenAI's list calls the two works concurrent.

**In plain words.** Write down random conditions on `n` yes-or-no variables, each condition about `k` of them. With few conditions one can almost surely satisfy all, with many almost surely not. The change happens at a certain number of conditions per variable. It was not clear that this
number settles down as `n` grows. It does.

**Statement.** Let `k >= 3`. A random `k`-clause has `k` different variables out of `n`, chosen uniformly, each negated or not with probability one half; clauses are chosen independently, with repetition allowed. There is a number `t_k` with `0 < t_k < infinity` such that a
formula of `floor(c n)` random clauses can be satisfied with probability tending to `1` if `c < t_k`, and with probability tending to `0` if `c > t_k`.

**History, as told in the paper.** Chvatal and Reed stated the conjecture and proved the case `k = 2`, for which they also credit independent proofs by Goerdt and by Fernandez de la Vega. Friedgut (with an appendix by Bourgain) showed that the change is sharp around some sequence of densities, which might depend on `n`. Coja-Oghlan and Panagiotou found the place of the
threshold up to an error that tends to zero for large `k`; Ding, Sly and Sun proved the conjecture and the predicted value for all large `k`. The case of every `k` is due to Carenini.

**What it gives us.** No page here depends on it yet.

**Not said.** The paper does not find the value of `t_k`, and it says nothing about `c = t_k`. By OpenAI's list, a later paper of 27 September 2026 shows that `t_3` is a computable number; we have not read it.
