---
rg: 2
id: off-diagonal-ramsey-numbers-up-to-log-exponent
kind: claim
title: "For every fixed s >= 5 the Ramsey number r(s, t) is t^(s-1) divided by (log t)^(s-2+o(1)) (OpenAI)"
---
**ESTABLISHED (literature import)** by `off-diagonal-ramsey-numbers-log-exponent-via-openai`. The theorem is due to
OpenAI, [*Sharp logarithmic exponents for fixed off-diagonal Ramsey numbers*](https://github.com/openai/math/tree/main/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026), 24 September 2026.

The case `s = 5` is in OpenAI, [*The sharp logarithmic exponent of r(5,t)*](https://github.com/openai/math/tree/main/preprints/The-Sharp-Logarithmic-Exponent-of-r-5-t-September-24-2026), 24 September 2026.

**In plain words.** How many people must one invite so that there are always `s` who all know each other or `t` among whom nobody knows anybody? For fixed `s >= 5` and large `t` the answer is now known up to a factor that grows more slowly than every fixed power of `log t`.

**Statement.** Let `r(s, t)` be the smallest `N` such that every graph on `N` vertices contains a clique of size `s` or an independent set of size `t`. For every fixed `s >= 5` there is a constant `C`, and for every `e > 0` and all large `t`

```text
t^(s-1)/(log t)^(s-2+e) <= r(s, t) <= C t^(s-1)/(log t)^(s-2).
```

**History, as told in the papers.** The upper bound is due to Ajtai, Komlos and Szemeredi; Li, Rousseau and Zang made the constant `1 + o(1)`. For `s = 3` Kim found the order `t^2/log t`. For `s = 4` Mattheus and Verstraete had `t^3/(log t)^4` as a lower bound. For `s >= 5` Spencer, and then Bohman and Keevash, had lower bounds with the power `t^((s+1)/2)`. Mubayi and Verstraete showed that certain pseudorandom graphs, if they exist, would give `t^(s-1)/(log t)^(2s-4)`. Bradac proved this lower bound for every `s`, up to a constant factor, which settled the power of `t`; the new
proofs start from the same graphs.

**What it gives us.** No page here depends on it yet.

**Not said.** Whether `r(s, t)` is at least a constant times `t^(s-1)/(log t)^(s-2)` is left open. The case `s = 4` is not treated; by the bounds above the exponent of `log t` lies there between `2` and `4`.
