---
rg: 2
id: primes-are-not-a-sum-of-two-sets
kind: claim
title: "The primes are not the set of all sums a + b with a and b from two sets of at least two numbers each, even after changing finitely many of them (OpenAI)"
---
**ESTABLISHED (literature import)** by `primes-are-not-a-sum-of-two-sets-via-openai`. The theorem is due to
OpenAI, [*The additive indecomposability of the primes*](https://github.com/openai/math/tree/main/preprints/the-additive-indecomposability-of-the-primes-September-24-2026), 24 September 2026.

**In plain words.** Goldbach expected that every even number from four on is a sum of two primes. The opposite question: are the primes themselves all the sums of a number from a first list and a number from a second list? No, if both lists have at least two entries, and also not if one may
add and remove finitely many numbers.

**Statement.** Let `A` and `B` be sets of integers `>= 0` with at least two elements each. Then `A + B` and the set of primes differ in infinitely many elements. In particular, if `A + B` contains all large primes, it contains infinitely many composite numbers.

**History, as told in the paper.** This is Ostmann's conjecture of 1956, also called the inverse Goldbach problem. Laffer and Mann showed that `A` and `B` must be infinite in a counterexample. Further restrictions are due to Hornfeck, to Pomerance, Sarkozy and Stewart, and to Hofmann and Wolke. Elsholtz excluded sums of three sets and showed that both sets would have
about `x^(1/2)` elements up to `x`; the bounds were sharpened by Elsholtz and Harper. Green and Harper derived the conjecture from a conjecture on the large sieve, which this proof does not use. Croot, Mao, Pohoata and Yip had a further necessary
condition.

**What it gives us.** No page here depends on it yet.
