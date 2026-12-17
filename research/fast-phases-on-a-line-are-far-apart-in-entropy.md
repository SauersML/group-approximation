---
rg: 2
id: fast-phases-on-a-line-are-far-apart-in-entropy
kind: claim
title: "On a line two stationary measures that forget exponentially fast differ by relative entropy proportional to the length; so a fast Gibbs phase is the only translation invariant one"
---

**Setting.** A probabilistic cellular automaton on `Z` with finite alphabet and range `r`; given the time before, the new letters are independent. A stationary measure `mu` is called *fast* if there are `C, g > 0` such that for every interval of length `L >= 1`, every event `B` on it at time 0, every `t >= 0` and every event `A_t` on a fixed interval `J` (anywhere) at time `t`

`|mu(B and A_t) - mu(B) mu(A_t)| <= C L^C exp(-g t)`, where `C` may depend on the length of `J`.

`D_n(nu | mu)` is the relative entropy of the marginals on an interval of length `n`.

**Theorem.**
1. If `mu` is fast and `nu` is another stationary measure, then `D_n(nu | mu) >= c n - O(log n)` with some `c > 0`, on suitable intervals of every length `n`. If both are fast with the same constants, `c = g/(2r)`, the same for all pairs.
2. Let the rule be translation invariant with positive rates, and let `mu` be fast, translation invariant and a Gibbs measure for a translation invariant, absolutely summable potential. Then `mu` is the only translation invariant stationary measure.

So if an automaton with positive rates on a line has two translation invariant stationary measures and one of them is fast, then none of them is a Gibbs measure for such a potential.

**Line and plane.** In `Z^d` the proof of part 1 gives `c` times the side of a cube, not the volume. On a line this is the full order, and part 2 needs that.

**Credit. Part 2 is close to a known theorem and is not claimed as new.** J.-R. Chazottes, F. Redig and E. Ugalde, *Gaussian concentration bounds for probabilistic cellular automata* (https://arxiv.org/abs/2507.05431, 2025), Theorem 4.2, prove the same conclusion in every dimension with a Gaussian concentration bound for `mu` in place of fast forgetting; they get positive relative entropy density from that bound (their Theorem 2.1, going back to Chazottes, Moles, Redig, Ugalde 2020 and Chazottes, Redig 2022). The other half, that one stationary Gibbs measure makes all translation invariant stationary measures Gibbs for the same potential, is Proposition 2.2 of P. Dai Pra, P.-Y. Louis, S. Roelly (https://arxiv.org/abs/1604.07970, 2002); they name Holley 1971, Künsch 1984, Kozlov and Vasilyev 1980 and Dai Pra's thesis of 1992 before them. What may be of use here is only the condition: exponential forgetting in time, on a line.
