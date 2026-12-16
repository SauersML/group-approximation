---
rg: 2
id: largest-primes-of-neighbours-are-independent
kind: claim
title: "The sizes of the largest prime factors of n and n + 1, measured as powers of n, are independent in the limit (OpenAI)"
---
**ESTABLISHED (literature import)** by `largest-primes-of-neighbours-independent-via-openai`. The theorem is due to
OpenAI, [*The joint Dickman law for consecutive integers*](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026), 24 September 2026.

**In plain words.** Take a large random number and look at its largest prime factor, and at that of the next number. Does the size of the first tell us anything about the size of the second? If the sizes are measured as powers of the numbers, it does not in the limit. In particular, in half of all cases the first is the larger one, and in half of all cases the second.

**Statement.** Let `P(n)` be the largest prime factor of `n`, and `rho` the Dickman function: it is continuous, equal to `1` on `[0, 1]`, and `u rho'(u) = -rho(u - 1)` for `u > 1`. For all fixed `a, b` in `(0, 1)` the share of the integers `2 <= n <= X` with `P(n) <= n^a` and `P(n + 1) <= n^b` tends to `rho(1/a) rho(1/b)` for `X` to infinity.

So the `n` with `P(n) < P(n + 1)` have density `1/2`.

**History, as told in the paper.** Erdos and Pomerance formulated the independence and proved that each of the two orders occurs with positive lower density. The question on the density `1/2` is usually attributed to Erdos and Turan. Teravainen proved the law for logarithmic averages, Tao and Teravainen for ordinary averages outside a small set of scales, and Wang under a hypothesis of
Elliott-Halberstam type. Later Tao and Teravainen had a version with an error term, again outside a small set of scales, and Jiang, Lue and Wang versions that are averaged over the distance of the two numbers. Better lower densities are due to de la Breteche, Pomerance and Tenenbaum, Fouvry, Wang, Lue and Wang, and Yang, whose preprint of July 2026 has `0.280` for both orders.

**What it gives us.** No page here depends on it yet.

**Not said.** There is no rate of convergence. The theorem treats only the neighbours `n` and `n + 1`.
