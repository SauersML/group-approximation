---
rg: 2
id: van-der-waerden-numbers-grow-superexponentially
kind: claim
title: "Van der Waerden numbers grow faster than every exponential: W_r(k) > k^(c k floor(log_2 r)) for all r >= 2 and all large k, with one constant c > 0 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Quantitative Superexponential Bounds for van der Waerden Numbers*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `W_r(k)` be the least `N` such that every colouring of `{1, ..., N}` with `r` colours has a `k`-term arithmetic progression in one colour. There is an absolute `K_0` such that `W_r(k) > k^{c k ⌊log_2 r⌋}` for all `k >= K_0` and `r >= 2`, with `c = 10^{-5}`. In particular `W_r(k)^{1/k}` tends to infinity for each `r >= 2`.

**The question it answers.** Erdős asked whether `W_2(k)^{1/k}` tends to infinity. For two colours the paper cites `W_2(k) >= 2^k / k^ε` for every `ε > 0` and large `k` (Szabó), `W_2(p + 1) > p 2^p` for primes `p` (Berlekamp), and recently `W_2(k) >= (1 - o(1)) k 2^{k-1}` (Campos, Fox and Schildkraut). For three colours, and so for more, the limit was already known to be infinite: `W_3(k) > 2^{(k log* k)/4}` for large `k` (Fox and Hunter), where `log*` is the iterated logarithm.

**What it gives us.** The same for orbits: let `k >= K_0` and `r >= 2`, let `N` be the integer part of `k^{c k ⌊log_2 r⌋}`, and let `g` be an element of a group whose order is infinite or at least `N`. Then `{g, g^2, ..., g^N}` can be divided into `r` pieces so that no piece contains
`g^a, g^{a+d}, ..., g^{a+(k-1)d}` with `a, d >= 1` and `a + (k-1)d <= N`. Proof: `W_r(k) > N`, so `{1, ..., N}` has such a colouring; give `g^i` the colour of `i`.

**What it leaves open.** The true growth. For density instead of colours see `dense-sets-have-progressions-of-every-length`.
