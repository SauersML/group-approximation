---
rg: 2
id: some-totient-values-have-nearly-n-preimages
kind: claim
title: "For every e > 0 there are infinitely many n that are values of Euler's function at more than n^(1-e) integers (OpenAI)"
---
**ESTABLISHED (literature import)** by `some-totient-values-nearly-n-preimages-via-openai`. The theorem is due to
OpenAI, [*Weighted dilation graphs, smooth shifted primes and totient fibers*](https://github.com/openai/math/tree/main/preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026), 24 September 2026.

**In plain words.** Euler's function `phi(m)` counts the numbers up to `m` that have no common factor with `m`. Different `m` can give the same value. How often can one value `n` occur? For every exponent below 1, for example `0.999`, there are infinitely many `n` that occur more than `n^0.999` times. For an exponent above 1 this is not so.

**Statement.**
1. For every `e > 0` there are infinitely many `n` for which `phi(m) = n` has more than `n^(1 - e)` solutions `m`.
2. For every `0 < d < 1/4` there are at least `x^(1 - o(1))` primes `p` with `2x < p <= 5x` for which all prime factors of `p - 1` are at most `x^d`, as `x` tends to infinity.

The exponent in part 1 is best possible, because `phi(m) = n` has at most `C n^(1 + e)` solutions, with `C` depending on `e`.

**History, as told in the paper.** Part 1 is a conjecture of Erdos. Erdos also expected that `p - 1` can have only prime factors below any fixed power of `p`; part 2 is a quantitative form of this. How part 2 leads to part 1 is a method of Erdos and Pomerance. Before, Baker and Harman had many primes as in part 2 for `d = 0.2961`, and Lichtman for every `d` above `0.2844`, after work of Pomerance, Balog, Fouvry and Grupp, and Friedlander. This gave part 1 with the exponents `0.7039` (Baker and Harman) and `0.7156` (Lichtman) in place of `1 - e`. Smooth values of `p - 1` are also used in the proof of Alford, Granville and Pomerance that there are infinitely many Carmichael numbers.

**What it gives us.** No page here depends on it yet. The companion result on all prime factors of `p - 1` is [[shifted-primes-factor-like-random-integers]].

**Not said.** Part 2 alone does not say that a positive share of the primes has this property; that is in the companion result. So the companion result contains part 2 in a stronger form; its proof uses theorems from this paper.
