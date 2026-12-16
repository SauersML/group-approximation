---
rg: 2
id: some-lamplighters-need-nearly-the-whole-distance
kind: claim
title: "In suitable lamplighter groups every painting with two colours needs nearly log_2 |B(n)| places in view to tell any two places at distance at most n apart, which is nearly twice the number log_2 |B(n/2)| that is enough in hyperbolic groups"
---

**Status.** The proof below was written and checked by its author only. The idea and the main estimates came from the reader of [half-the-distance-suffices-in-hyperbolic-groups](half-the-distance-suffices-in-hyperbolic-groups.md). No second person has read this text yet, so there is no route and no verdict.

**The question.** Paint the places of an infinite group `G` with two colours. `β(R)` is the number of places in the ball `B(R)`, and `R_c(n)` is the smallest radius `R` such that any two different places at distance at most `n` have different views of radius `R` in the painting `c`. Every painting needs at least `log_2 β(⌊n/2⌋)` places in view, and slightly more than `log_2 β(n)` are enough for a suitable painting ([two-colours-tell-all-places-apart](two-colours-tell-all-places-apart.md)). In hyperbolic groups the first number is right. Here is the other end.

**Theorem.** For every `η > 0` there are a finite group `K` and a finite generating set of the lamplighter group `K ≀ Z` such that for all large `n` and every painting `c` with two colours

`β(R_c(n)) ≥ (2-η) log_2 β(⌊n/2⌋)`   and   `β(R_c(n)) ≥ (1-η) log_2 β(n)`.

So for general groups the bound with `log_2 β(n)` cannot be improved by a constant factor.

**Why.** A lamplighter group has sets of diameter `n` that are much larger than a ball of radius `n/2`: all settings of the lamps in one long street. Any two of them are at most `n` apart, because one walk along the street and back is enough to change one into the other; so all of them must look different. In a tree a set of diameter `n` is never much larger than a ball of radius `n/2`.

**The usual lamplighter group.** For `Z/2 ≀ Z` with the generators "one step" and "switch the lamp", every painting needs at least `2n/5 - log_2 n` places in view, which is about 1.15 times `log_2 β(⌊n/2⌋)`.

## Proof (not yet read by a second person)

Logarithms have base 2.

If all places at distance at most `n` have different views of radius `R`, then `2^{β(R)} ≥ |A|` for every set `A` of diameter at most `n`.

Let `L` be a finite group, `s = log|L|`, and let `M ≤ s` be a positive integer. Let `K = L^M` and `G = K ≀ Z`, with the generators `t^{±1}` (one step) and all nontrivial elements of each single one of the `M` factors of `K` (change one of the `M` lamps at the place where you are). We write the elements as `(f,z)`: `f` is the setting of the lamps, `z` the position.

*A large set.* Let `k ≥ 1`, and let `A` be the set of all `(f,0)` such that `f` is trivial outside of the places `0,...,k-1`. Then `log|A| = Mks`. To get from one element of `A` to another one, walk from 0 to `k-1` and back, and change on the way each of the `Mk` lamps at most once. So the diameter of `A` is at most `2(k-1) + Mk`. For given `n` let `k` be the largest integer with `(M+2)k - 2 ≤ n`. Then

`β(R_c(n)) ≥ Mks ≥ (Ms/(M+2))·n - O(1)` for every painting `c`.

*Balls.* Let `(f,z)` have length at most `m`. A shortest way visits an interval of `r` places, which contains 0 and `z`. Let `w` be the number of lamps in it that `f` changes. Then `r - 1 + w ≤ m` and `w ≤ Mr`. For given interval, `z` and `w` the number of possible `f` is at most `C(Mr,w)·2^{sw} ≤ 2^{Mr+sw}`. Let `α = M(1+s)/(M+1)` and `γ = (s-M)/(M+1) ≥ 0`. Then `Mr + sw = α(r+w) - γ(Mr-w) ≤ α(m+1)`. There are only polynomially many choices of the interval, `z` and `w`, so

`log β(m) ≤ αm + O(log m)`.

With `m = ⌊n/2⌋` we get

`β(R_c(n)) / log β(⌊n/2⌋) ≥ 2·(M+1)/(M+2)·s/(1+s) - o(1)`,

and with `m = n` half of this for `log β(n)`. For large `M` and `s ≥ M` this is as close to 2, respectively to 1, as we like. ∎

*The usual lamplighter group.* Let `G = Z/2 ≀ Z` with the generators `t^{±1}` and `a` (switch the lamp where you are). Let `s = ⌊2n/5⌋`, and consider the `2^s` places `(f,0)` with `f` supported in `{0,...,s-1}`. The distance of `(f,0)` and `(f',0)` is at most `2(s-1)` plus the number of places where `f` and `f'` differ. So if all places at distance at most `n` have different views, then the `f` with a given view differ pairwise at `d = n - 2s + 3` places at least. Since `2d - s = 2n - 5s + 6 ≥ 6`, the bound of Plotkin says that there are at most `2d/(2d-s) ≤ n` of them. So `2^s ≤ n·2^{β(R_c(n))}`, and `β(R_c(n)) ≥ ⌊2n/5⌋ - log n`. The growth rate of `G` is the golden ratio, so `log β(⌊n/2⌋) = (0.347... + o(1))n`, and `0.4/0.347... = 1.15...`.
