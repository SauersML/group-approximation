---
rg: 2
id: shifted-primes-factor-like-random-integers
kind: claim
title: "On the logarithmic scale the prime factors of p - 1, for a random prime p, have the same limiting distribution as those of a random integer, the Poisson-Dirichlet law (OpenAI)"
---
**ESTABLISHED (literature import)** by `shifted-primes-factor-like-random-integers-via-openai`. The theorem is due to
OpenAI, [*The Poisson-Dirichlet law for prime predecessors*](https://github.com/openai/math/tree/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026), 24 September 2026.

**In plain words.** How do the prime factors of `p - 1` look if `p` is a large random prime? On the logarithmic scale exactly like those of an ordinary large random number: one breaks a stick at a random place, then the rest again, and so on, and sorts the pieces.

**Statement.** For a prime `p >= 3` let `q_1 >= q_2 >= ...` be the prime factors of `p - 1`, with multiplicity, followed by ones, and let `V_j(p) = log q_j / log(p - 1)`. Let `L_1 >= L_2 >= ...` have the Poisson-Dirichlet distribution with parameter one: the pieces `(1 - U_1)`, `U_1 (1 - U_2)`, `U_1 U_2 (1 - U_3)`, ... for independent uniform `U_i` in `(0, 1)`, in decreasing order. Then
for every `k` the vector `(V_1(p), ..., V_k(p))`, for `p` uniform among the primes `3 <= p <= x`, converges in distribution to `(L_1, ..., L_k)` as `x` tends to infinity.

It follows that for every fixed `u >= 1` the share of the primes `p <= x` for which all prime factors of `p - 1` are at most `x^(1/u)` tends to `rho(u)`, with the Dickman function `rho`.

**History, as told in the paper.** This is a conjecture of Ford, Konyagin and Luca. For ordinary integers the law is due to Dickman for the largest factor and to Billingsley for all. For shifted primes Bharadwaj and Rodgers had it under the Elliott-Halberstam conjecture, and without a hypothesis the part on prime factors whose sizes on the logarithmic scale have a sum below one half. The statement with `rho` is a conjecture that is stated by Granville. Baker and Harman had at least `x/(log x)^C` primes up to `x` for which all prime factors of `p - 1` are at most `x^0.2961`, and Lichtman the same between `x` and `2x` with `x^0.2844`.

**What it gives us.** No page here depends on it yet.

**Not said.** There is no rate of convergence, and `k` and `u` are fixed.
