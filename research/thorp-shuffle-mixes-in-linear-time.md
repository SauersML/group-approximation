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

**Stronger forms,** from companion papers of OpenAI of the same day. All but the last are for `n = 2^d` cards; a sweep is `d` rounds.
- *Fewer rounds.* Already the law of `512 d` rounds tends to `U`: [*Random coordinate frames and partial permutation laws*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Random-coordinate-frames-and-partial-permutation-laws-September-26-2026/main.pdf), Corollary 11.4.
- *An explicit error.* After a fixed number of sweeps, the same for all `d`, the distance from `U` is at most `n^(-5)/2`: [*Random-subspace tests and trace smoothing for coordinate sweeps*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Random-subspace-tests-and-trace-smoothing-for-coordinate-sweeps-September-26-2026/paper.pdf), Theorem 1.1. After a fixed number of sweeps the density with respect to `U` also tends to 1 in mean square: [*Signed tensor densities and diagram budgets for the Thorp shuffle*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Signed-tensor-densities-and-diagram-budgets-for-coordinate-sweeps-September-26-2026/paper.pdf), Corollary 1.2.
- *Half of the deck, given the other half.* Fix `n/2` cards and reveal their complete paths. After a fixed number of sweeps the permutation of the other `n/2` cards, given these paths, has a distance from uniform whose mean over the paths tends to 0 as `d` grows: [*Conditional permutations in a revealed switching environment*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Conditional-permutations-in-a-revealed-switching-environment-September-26-2026/paper.pdf), Theorem 1.1.
- *Representations.* There is an absolute `c > 0` such that for every `d` one sweep acts, on average, on every irreducible representation of `S_n` of dimension `D` with norm at most `D^(-c)`: [*Row–column symmetry and contraction of coordinate sweeps*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Row-column-symmetry-and-contraction-of-coordinate-sweeps-September-26-2026/paper.pdf), Theorem 1.1. By another method, for all large `d`: [*Conditional coordinate sweeps and analytic transfer*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Conditional-coordinate-sweeps-and-analytic-transfer-September-26-2026/main.pdf), Theorem 1.1.
- *From most of the cards to all.* Let `n` run through multiples of 8, and let a random permutation of `n` labels be such that the images of `7n/8` labels, chosen at random, are close to uniform in mean distance, and that its sign has mean close to zero. Then the product of two independent copies is close to uniform on `S_n`: [*From partial permutation information to Fourier bounds*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/From-partial-permutation-information-to-Fourier-bounds-September-26-2026/main.pdf), Corollary 3.6.

OpenAI's list names Lean proofs of the theorem and, among these forms, of the explicit error, of the half deck and of the bound for representations. Outside are the limit for two independent copies, the limit in mean square and the paper with `512 d` rounds ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/238.md)); we did not run them.

**What it gives us.** For `n = 2^d`, an example of a random walk on `S_n` with only `n/2` random bits per step that mixes in `O(log n)`
steps, so with `O(n log n)` bits in total. No walk can do with fewer than about `n log_2 n` bits, since there are `n!` orders.
No page here depends on it yet.

**Not said.** The constant `1600` is not claimed to be optimal, and no cutoff is claimed. Decks whose size is not a power of two are not treated.
