---
rg: 2
id: jacobsthal-function-is-at-most-quadratic
kind: claim
title: "Among any C (k/log log(3k))^2 consecutive integers there is one that is coprime to a given number with at most k different prime factors, with an absolute constant C (OpenAI)"
---
**ESTABLISHED (literature import)** by `jacobsthal-function-is-at-most-quadratic-via-openai`. The theorem is due to
OpenAI, [*A quadratic bound for Jacobsthal's function*](https://github.com/openai/math/tree/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026), 25 September 2026.

**In plain words.** Take a number `n` with `k` different prime factors. How long can a run of consecutive integers be in which each one shares a prime factor with `n`? Jacobsthal asked whether it is at most a constant times `k^2`. It is, and even a little less.

**Statement.** For a positive integer `n` let `j(n)` be the least `m` such that every interval of `m` consecutive integers contains an integer coprime to `n`. Let `h(k)` be the largest `j(n)` over all `n` with at most `k` different prime factors. There is an absolute constant `C > 0` with `h(k) <= C k^2/(log log(3k))^2` for all `k >= 1`.

In terms of sieves: there are constants `c > 0` and `z_0` such that for all `z >= z_0` and every choice of one residue class for each prime `p <= z`, at least `c z^2 (log log z)/(log z)^4` of the integers from `1` to `(z/log z)^2` avoid all the chosen classes. This is Theorem 1.2 of the paper, with (1.4) put in.

**History, as told in the paper.** Erdos wrote down Jacobsthal's question and noted that Brun's sieve gives some power of `k`. Up to constants, Iwaniec had `k^2 (log k)^2` for the first `k` primes, then Vaughan `k^2 (log 2k)^4` and later Iwaniec `k^2 (log k)^2` for all sets of primes. The last of these is the bound that is improved here. From below, the work of Ford, Green, Konyagin, Maynard and Tao on long gaps between primes gives, for large `k`, at least a constant times `k (log k)^2 (log log log k)/(log log k)`, which is a little less than `k (log k)^2`. Vaughan suggested that `k^(1 + e)` might be true for every `e > 0`. Hajdu and Saradha showed that the first `k` primes do
not always give the largest `j(n)`.

**What it gives us.** No page here depends on it yet.

**Not said.** The constant is not given, and the paper says that the constants in its proof need not be effective, that is, computable from the proof. The true order of `h(k)` lies between bounds that are far apart.
