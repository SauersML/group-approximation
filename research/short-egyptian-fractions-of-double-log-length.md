---
rg: 2
id: short-egyptian-fractions-of-double-log-length
kind: claim
title: "For large b every fraction a/b between 0 and 1 is a sum of at most C log log b different unit fractions (OpenAI)"
---
**ESTABLISHED (literature import)** by `short-egyptian-fractions-of-double-log-length-via-openai`. The theorem is due to
OpenAI, [*Short Egyptian fractions*](https://github.com/openai/math/tree/main/preprints/Short-Egyptian-fractions-September-25-2026), 25 September 2026.

**In plain words.** The Egyptians wrote a fraction as a sum of different fractions with numerator one, for example `5/6 = 1/2 + 1/3`. How many are needed if the denominator is `b`? Very few: at most a fixed multiple of the logarithm of the logarithm of `b`. For each large `b` some numerator, for example `b - 1`, needs at least a smaller fixed multiple of it.

**Statement.** For integers `1 <= a < b` let `N(a, b)` be the smallest `k` such that `a/b` is the sum of `1/n_1, ..., 1/n_k` with different integers `n_i >= 2`, and let `N(b)` be the largest of the `N(a, b)` for `1 <= a < b`. There are constants `c, C > 0` with `c log log b <= N(b) <= C log log b` for all large `b`.

Two consequences, for large `k`: let `F(k)` be the number of ways to write `1` as the sum of the reciprocals of `k` different positive integers, and `v(k)` the smallest integer `>= 2` that never occurs as one of these `k` integers. Then `log log F(k)` and `log log v(k)` both lie between two positive constants times `k`.

**History, as told in the paper.** The upper bound is a conjecture of Erdos from 1950, who proved the lower bound and an upper bound `C log b/log log b`, better than an earlier one of de Bruijn; it is number 304 in the list of Erdos problems. Vose had `C sqrt(log b)`. Tenenbaum and Yokota have short sums whose denominators are also bounded. The two consequences go back to questions in the book of Erdos and Graham; in both of them the upper bound was known or is elementary, and the lower bound is new. For `F(k)` Elsholtz and Planitzer had the upper bound, and Konyagin a lower bound with `k/log k` in place of `k`; Elsholtz proved the latter also with denominators in certain residue classes only. For `v(k)`, number 293 in the list, van Doorn and Tang had the lower bound `exp(c k^2)`, and they expected that short sums as in the theorem would lead to a bound of the new form.

**What it gives us.** No page here depends on it yet.

**Not said.** The size of the integers `n_i` is not bounded in the theorem. No values of `c` and `C` are stated in it.
