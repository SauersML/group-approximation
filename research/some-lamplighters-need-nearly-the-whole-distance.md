---
rg: 2
id: some-lamplighters-need-nearly-the-whole-distance
kind: claim
title: "In suitable lamplighter groups every painting with two colours needs nearly log_2 |B(n)| places in view to tell any two places at distance at most n apart, which is nearly twice the number log_2 |B(n/2)| that is nearly enough in hyperbolic groups"
---

**The question.** Paint the places of an infinite group `G` with two colours. `β(R)` is the number of places in the ball `B(R)`, and `R_c(n)` is the smallest radius `R` such that any two different places at distance at most `n` have different views of radius `R` in the painting `c`. Every painting needs at least `log_2 β(⌊n/2⌋)` places in view, and slightly more than `log_2 β(n)` are enough for a suitable painting ([two-colours-tell-all-places-apart](two-colours-tell-all-places-apart.md)). In hyperbolic groups the first number is right. Here is the other end.

**Theorem.** For every `η > 0` there are a finite group `K` and a finite generating set of the lamplighter group `K ≀ Z` such that for all large `n` and every painting `c` with two colours

`β(R_c(n)) ≥ (2-η) log_2 β(⌊n/2⌋)`   and   `β(R_c(n)) ≥ (1-η) log_2 β(n)`.

So no bound `(1-δ) log_2 β(n)` with a fixed `δ > 0` is enough for all groups.

**Why.** A lamplighter group has sets of diameter `n` that are much larger than a ball of radius `n/2`: all settings of the lamps in one long street. Any two of them are at most `n` apart, because one walk along the street and back is enough to change one into the other; so all of them must look different. In a tree a set of diameter `n` is never much larger than a ball of radius `n/2`.

**The usual lamplighter group.** For `Z/2 ≀ Z` with the generators "one step" and "switch the lamp", every painting needs at least `2n/5 - log_2 n` places in view, which is about 1.15 times `log_2 β(⌊n/2⌋)`.

**What is the right number?** For these groups the logarithm of the chromatic number of the `n`-th power of the Cayley graph is nearly enough, for each `n` with its own painting and for lamps with a prime power number of settings: see [chromatic-number-nearly-enough-in-two-families](chromatic-number-nearly-enough-in-two-families.md).

The idea and the main estimates came from the reader of [half-the-distance-suffices-in-hyperbolic-groups](half-the-distance-suffices-in-hyperbolic-groups.md). We found no earlier statement (search of 2026-12-16; MathSciNet was not used).
