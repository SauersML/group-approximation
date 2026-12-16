---
rg: 2
id: randomized-k-server-costs-log-squared
kind: claim
title: "On every metric space k servers can serve requests fixed in advance, online and with random choices, at an expected cost of at most a constant times log(k+1)^2 times the optimum, plus a number that does not depend on the requests (OpenAI)"
---
**ESTABLISHED (literature import)** by `randomized-k-server-costs-log-squared-via-openai`. The theorem is due to
OpenAI, [*Squared-logarithmic randomized k-server on arbitrary metrics*](https://github.com/openai/math/tree/main/preprints/Squared-logarithmic-randomized-k-server-on-arbitrary-metrics-September-24-2026), 24 September 2026.

The second part is in OpenAI, [*Uniform computation of the squared-logarithmic k-server bound*](https://github.com/openai/math/tree/main/preprints/Uniform-computation-of-the-squared-logarithmic-k-server-bound-September-24-2026), 24 September 2026.

**In plain words.** `k` repair vans stand in a city. Calls come in one after the other, and each time one van has to drive there before the next call is known. How much farther do the vans drive than somebody who knew all calls in advance? If one may throw dice, and the calls do not depend on how they fall, a factor of about the square of the logarithm of `k` is enough in every city, and in some cities
one cannot do better.

**Statement.** The sequence of requests does not depend on the random choices.
1. There is an absolute constant `C` such that for every `k >= 2`, every metric space with at least `k + 1` points and every start there are a randomized online strategy and a number `B` with

```text
expected cost <= C (log(k + 1))^2 (optimal cost) + B   for every finite sequence of requests.
```

   If the servers start at different points, one can take `B = 0`.
2. For finite metric spaces with rational distances one algorithm does this with polynomial preparation; for each request it needs polynomial time in the length of the input and the number of binary digits of the number of requests so far. Here `B` can be very large, and the second paper does not say that it is `0` when the servers start at different points.

That a factor of order `(log k)^2` is needed for some metric spaces with `k + 1` points, for randomized strategies and also if a number `B` is allowed, is an earlier theorem of Bubeck, Coester and Rabani. For every metric space with more than `k` points they proved that order `log k` is needed. If all distances are equal, order `log k` is enough.

**History, as told in the papers.** The problem is from Manasse, McGeoch and Sleator. Without random choices the best factor is at least `k` (Manasse, McGeoch and Sleator) and at most `2k - 1` (Koutsoupias and Papadimitriou); a recent preprint of Coester, Koutsoupias and Zbysinski announces `k`. It was expected that random choices give `log k`; Bubeck, Coester and Rabani refuted that. Upper bounds before depended on the number of points or
on the distances (Bansal, Buchbinder, Madry and Naor; Bubeck, Cohen, Lee, Lee and Madry). For hierarchically separated trees Bubeck, Cohen, Lee, Lee and Madry already had the order `(log k)^2`. Coester and Cosson made that bound, and the one for `n` points with an extra factor `log n`, computable in polynomial time. A general bound announced by Lee was withdrawn because of a gap; the paper names Lee's method as a forerunner of its own.

**What it gives us.** No page here depends on it yet.
