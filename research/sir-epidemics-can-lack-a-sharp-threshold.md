---
rg: 2
id: sir-epidemics-can-lack-a-sharp-threshold
kind: claim
title: "Reported: epidemics with immunity (SIR) can lack a sharp threshold, even for identical people on four-regular graphs (anonymous paper, 12 December 2026); with a short example for unequal infectious periods"
---

**ANSWERED BY OTHERS, not by us:** anonymous paper of 12 December 2026, *When epidemic onset is not sharp: a four-regular counterexample to Aldous's SIR conjecture, a degree-three boundary in the Markov model, and finite tests for network models*, DOI [10.5281/zenodo.25133920](https://doi.org/10.5281/zenodo.25133920), https://github.com/ipitchford/epidemic-onset-not-sharp. By its own words the work was made with AI assistance and is not peer reviewed. We read its introduction, the statements and the first proofs in the source file on GitHub, not the whole proof of the main theorem.

**In plain words.** In an SIR epidemic a person is infectious for a while and then immune for ever. In 2016 David Aldous asked, in the form of a conjecture, whether on every sequence of large networks such an epidemic has a sharp threshold: below it surely a small outbreak, above it surely a large one. According to this paper the answer is no. There are networks on which, for a whole range of the parameter, the outcome is a coin flip.

## What the paper shows

- **Main theorem.** There are connected four-regular graphs which look locally like the four-regular tree, on which all people have the same exponential infectious period and all contacts the same rate, and a fixed interval of rates (about 0.9999 to 1.0001 if recovery has rate one) such that for every rate in it the infected share tends to a random limit with two values, 0 and a positive number, each with positive probability. The number of first infected tends to infinity more slowly than `log n`.
- **Why.** One infectious period governs all contacts of a person. So on a small symmetric graph the probability that the infection gets from `s` to `t` can differ from that for the way back. Many small pieces in a row make a one-way street out of this.
- **Subsequences.** Two kinds of networks can alternate, so thresholds have to be stated for subsequences or under a further condition. For bond percolation the paper has an exact criterion. The coin flip of the main theorem occurs along every subsequence.
- **Positive results.** With identical people, exponential periods and degree at most three there is no such coin flip, and there is none if every large cut is crossed by many disjoint routes.

## A short example for unequal periods

We found the following example before we knew the paper. It is weaker, since it needs people with very different infectious periods, but Aldous's class allows them and the proof takes a few lines. A second AI agent read it and found it correct; no human expert has checked it. It also works if the first infected are a small share `ε` of all people, with `ε -> 0` slowly.

Almost every outbreak reaches one special person. This person passes the disease on to one second person with a probability strictly between 0 and 1. If this happens, a fixed share of all people falls ill. If not, almost nobody does.

### Statement

The conjecture is Conjecture 1 in D. Aldous, *The SI and SIR epidemics on general networks*, Probab. Math. Statist. 37 (2017). In short: fix `β > 1`. Let `H` be the set of the laws of `cY`, where `0 < c < ∞` and `Y > 0` has mean one and a density `f(x) ≤ β e^(-x/β)`. Vertex `v`, once infected, is infectious for a random time with a law `ι(v,θ)` in `H`, increasing in `θ`. While `v` is infectious and `y` is susceptible, `v` infects `y` at rate `q_(vy)(θ) = q_(yv)(θ)`, where the function `q_(vy)` is a distribution function from `H` or zero. The epidemic starts from `k_n` random vertices, and `C_n(θ)` is the number of vertices ever infected. Suppose that for `k_n -> ∞` slowly `E C_n(θ_1)/n -> 0` and `lim E C_n(θ_2)/n > 0`. The conjecture says that there are numbers `θ_n` in `[θ_1,θ_2]` such that, for every `δ > 0`, `C_n(θ_n - δ)/n -> 0` in probability and `C_n(θ_n + δ)/n` stays away from 0 in probability.

**Proposition.** There is a sequence of networks with `β = 3`, `θ_1 = 1/2`, `θ_2 = 2`, which satisfies all assumptions, and for which for every fixed `θ > 1/2`

- `C_n(θ)/n -> 0` along an event of probability tending to `1 - p(θ) ≥ 1/2`,
- `C_n(θ)/n` stays away from 0 along an event of probability tending to `p(θ) > 0`.

So this sequence has no sharp threshold, and it has none along any subsequence.

### Proof

**The network.** Vertices `x_1, ..., x_N`, two special vertices `a` and `b`, and `y_1, ..., y_N`. So `n = 2N + 2`. Edges: each `x_i` with `a`, then `a` with `b`, then `b` with each `y_j`.

| | infectious period | edge | rate `q(θ)` |
|---|---|---|---|
| `x_i` | exponential, mean `N` | `x_i a` | `1 - e^(-θ/N)` |
| `a` | exponential, mean 1 | `a b` | `F(θ)` |
| `b` | exponential, mean `N` | `b y_j` | `1 - e^(-θ/N)` |
| `y_j` | exponential, mean 1 | | |

Here `F` is the distribution function of the uniform law on `[1/2, 3/2]`. All laws are in `H` for `β = 3`: for the exponential law with mean one, `e^(-x) ≤ 3e^(-x/3)`; for the uniform law, `1 ≤ 3e^(-x/3)` for `x ≤ 3/2`. The infectious periods do not depend on `θ`. (Aldous asks that they are stochastically increasing in `θ`, which we read in the usual weak sense. For a strict increase multiply all of them by `1 + θ/(1+θ)`, which lies between 1 and 2. The proof stays the same with other constants, and `p(θ) ≤ 2/3`.)

**The course of the epidemic.** Fix `θ`, and let `k_n -> ∞` with `k_n/n -> 0`. With probability tending to 1 neither `a` nor `b` is among the first infected, and at least `k_n/3` of the `x_i` are.

1. *`a` gets infected.* Each infected `x_i` infects `a` with a probability that tends to `θ/(1+θ) > 0`, independently. So `a` is infected with probability tending to 1.
2. *Nothing goes back.* The mean number of `x_i` that `a` infects is at most `N(1 - e^(-θ/N)) ≤ θ`.
3. *The coin.* `a` infects `b` with probability `p(θ) = F(θ)/(1 + F(θ))`. This is 0 for `θ ≤ 1/2`, and it lies in `(0, 1/2]` for `θ > 1/2`.
4. *There is no other way to `b`.* As long as `b` is not infected, no new `y_j` is infected. At most `k_n` of the `y_j` are infected at the start, and each of them infects `b` with probability at most `θ/N`. Together this is at most `k_n θ/N -> 0`.
5. *If `b` is not infected,* then `C_n ≤ k_n + 2 +` (the number in step 2), so `C_n/n -> 0` in probability.
6. *If `b` is infected,* it is infectious for a time `NZ` with `Z` exponential of mean 1. Given `Z`, each `y_j` is infected with probability tending to `1 - e^(-θZ)`, independently. So `C_n/n` tends to `(1 - e^(-θZ))/2`, which is positive almost surely.

At `θ_1 = 1/2` we have `p = 0`, so `E C_n/n -> 0`. At `θ_2 = 2` the mean tends to `p(2) · θ_2/(2(1+θ_2)) = 1/6 > 0`. So the assumptions hold. For each `θ > 1/2` the two events in the proposition come from steps 5 and 6. In our network `C_n(θ)` is stochastically increasing in `θ`. If there were numbers `θ_n` as above, along the sequence or along a subsequence, then `C_n(θ)/n` would tend to 0 for `θ < liminf θ_n`, and stay away from 0 for `θ > limsup θ_n`. The first excludes `liminf θ_n > 1/2`. Then along a subsequence `θ_n` tends to at most `1/2`, and `C_n(1)/n` would stay away from 0 along it. This contradicts step 5. ∎

Here `a` hears from everybody and speaks to almost nobody, because it is infectious for a much shorter time than the `x_i`. This is the one-way street, made from unequal periods instead of small graphs.

## The contrast with reinfection

For epidemics in which people can be infected again (SIS) one-way streets cannot spoil the threshold if the recovery rates are tight (for subsequences of networks), since there the coin is thrown again and again: see `networks-are-below-or-above-an-epidemic-threshold`.

## The question

David Aldous, *The SI and SIR epidemics on general networks*, section 4 ([text on the page of the author](https://www.stat.berkeley.edu/~aldous/Papers/me149.pdf)); first in a talk in Edinburgh in July 2016. The paper says that no proof has been attempted. For infection without recovery (SI) the threshold is a theorem of Aldous.
