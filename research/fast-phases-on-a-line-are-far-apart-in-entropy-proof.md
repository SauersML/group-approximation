---
rg: 2
id: fast-phases-on-a-line-are-far-apart-in-entropy-proof
kind: route
title: The chance of a later event, computed from the present, tells two fast phases apart with exponentially small error
target: fast-phases-on-a-line-are-far-apart-in-entropy
requires: []
---

**Part 1.** Let `mu` be fast and `nu ≠ mu` stationary. Choose an interval `J` and an event `A` on it with `e = nu(A) - mu(A) > 0` (take the complement if needed). Let `n > |J|` and `T` be the integer part of `(n - |J|)/(2r)`. The event `A_T`, `A` at time `T`, depends on the start only through an interval `I` of length `n`. Let `f(x)` be the probability of `A_T` given the pattern `x` on `I` at time 0. By stationarity `f` has mean `mu(A)` under `mu` and `nu(A)` under `nu`.

*A small mean.* Let `B` be the event `f > mu(A)`. The integral of `f - mu(A)` over `B` is half of the mean of `|f - mu(A)|` under `mu`, and it equals `mu(B and A_T) - mu(B) mu(A)`. Since `mu` is fast, the mean of `|f - mu(A)|` is at most `2 C n^C exp(-gT)`.

*A test.* Let `E` be the event `f > mu(A) + e/2`. By Markov's inequality `mu(E) <= delta := (4C/e) n^C exp(-gT)`. Under `nu` the mean of `f - mu(A)` is `e`, and `f <= 1`, so `nu(E) >= e/2`. If `nu` is fast with the same constants, then `f` is also close to `nu(A)` under `nu`, and `nu(E) >= 1 - delta`.

*Data processing.* For the two-valued variable "`E` or not"
`D_n(nu | mu) >= nu(E) log(1/mu(E)) - log 2`.
With `nu(E) >= e/2` this is at least `(e/2) g n/(2r) - O(log n)`. If both are fast it is at least `(1 - delta) log(1/delta) - log 2 = g n/(2r) - O(log n)`. []

**Part 2.** Let `nu` be translation invariant and stationary. By Proposition 2.2 of Dai Pra, Louis and Roelly (positive rates, finite range, translation invariant rule, absolutely summable translation invariant potential) `nu` is a Gibbs measure for the same potential as `mu`. By the variational principle the relative entropy density of `nu` with respect to `mu` is 0, that is `D_n(nu | mu) = o(n)`. If `nu ≠ mu`, this contradicts part 1. []

**Remark on cubes.** In `Z^d` the event `A_T` depends on a cube of side `n`, and the same proof gives `D >= c n` for this cube. There a value `o(n^d)` is no contradiction for `d >= 2`.
