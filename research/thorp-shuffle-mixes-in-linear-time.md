---
rg: 2
id: thorp-shuffle-mixes-in-linear-time
kind: claim
title: "The Thorp shuffle of 2^d cards is well mixed after a number of rounds proportional to d (OpenAI)"
---
**ESTABLISHED (literature import)** by `thorp-shuffle-mixes-in-linear-time-via-openai`. The theorem is due to
OpenAI, [*Optimal-order mixing of the Thorp shuffle*](https://github.com/openai/math/tree/main/preprints/Optimal-order-mixing-of-the-Thorp-shuffle-September-26-2026), 26 September 2026.

**In plain words.** Cut a deck of `2^d` cards into two halves and let the halves fall together pair by pair, a fair coin deciding
each time which card of the pair comes first. After about a constant times `d` rounds the order of the whole deck is
close to random. With fewer than about `2d` rounds it cannot be, since there have not been enough coins.

**Statement.** Let `n = 2^d`, `q` the law of one round as a random permutation in `S_n`, and `U` the uniform law. In total variation:
1. the law of `1600 d` rounds tends to `U` as `d` grows;
2. for every `t` the law of `t` rounds has distance at least `1 - 2^(t n/2) / n!` from `U`.

So the mixing time is of the exact order `d`; it is at least `2d - O(1)`.

**History, as told in the paper.** Thorp introduced the shuffle in 1973. Morris gave the first bound polynomial in `d`, of order `d^44`;
Montenegro and Tetali improved it to `d^29`, and Morris to `d^3`. For every even number `n` of cards Morris has the bound
`O((log n)^4)`. Czumaj and Voecking proved that `O((log n)^2)` rounds mix any fixed share of the cards below the whole deck.

**What it gives us.** For `n = 2^d`, an example of a random walk on `S_n` with only `n/2` random bits per step that mixes in `O(log n)`
steps, so with `O(n log n)` bits in total. No walk can do with fewer than about `n log_2 n` bits, since there are `n!` orders.
No page here depends on it yet.

**Not said.** The constant `1600` is not claimed to be optimal, and no cutoff is claimed. Decks whose size is not a power of two are not treated.
