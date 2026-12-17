---
rg: 2
id: posterior-network-gap-concentrates-at-small-resistance
kind: claim
title: "Reported by Zixuan He: the spectral gap of a posterior network is close to the gap of the mean network once every edge has small effective resistance (Aldous's question on Bayesian graph Laplacians)"
---

**REPORTED, not refereed.** The result is Zixuan He's, not ours: *Resistance-sensitive concentration for posterior graph Laplacians*, preprint, 7 December 2026, [doi:10.5281/zenodo.24913028](https://doi.org/10.5281/zenodo.24913028). We read only the abstract in the public DataCite record, not the paper, and we know of nobody independent who has checked the proof. So this page has no route. The section "All pairs" is a short consequence that we drew from the reported inequality; a second reader checked this deduction, but not the inequality itself.

**In plain words.** A network has links of unknown strength. We watch it for a time `t` and count how often each link is used. From the counts, Bayes' rule gives a random guess of the whole network. How well connected is the guessed network, compared with the true one? The measure of connection is the spectral gap: the smallest nonzero eigenvalue of the graph Laplacian. He's theorem says that the gap of the guess is predictable as soon as no single link is important for the connection, and it says how long one has to watch.

## The question

Asked by David Aldous on his list of open problems, [*Spectral gap of Bayesian graph Laplacian*](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html) (no date on the page; it cites Aldous and Li, *A framework for imperfectly observed networks*, J. Stat. Phys., as a paper of 2018, so its present text is from 2018 or later). On 16 December 2026 the page did not mention an answer. A notice of December 2026 on the front page of the list says that the list is no longer systematically kept up to date.

The graph is finite and connected, and edge `e` has true rate `a_e > 0`. Its count `N_e` is Poisson with mean `t a_e`, independently for all edges. Given the counts, the weights `W_e` of the random network `G(t)` are independent, and `W_e` has the Gamma law with shape `1 + N_e` and rate `s`. The flat prior gives `s = t`. The prior Exponential(1) gives `s = t + 1`, and then `G(0)` has Exponential(1) weights, as the page says. (The density printed on the page needs one of these two corrections to have integral one. He's abstract also separates these two readings.) Let `gap` be the smallest eigenvalue of the Laplacian on the vectors with sum zero, and `λ = gap(G(∞))` the true gap.

1. Is `gap(G(t))` concentrated near its expectation, for large graphs and under weak assumptions?
2. How large must `t` be for `gap(G(t))` to be close to `λ`?

## He's theorem, as the abstract states it

Let `n` be the number of vertices, `μ_e = (1 + t a_e)/s` the mean of `W_e`, and `R_e` the effective resistance between the ends of `e` in the network with weights `μ_e`. Put `c = max_e R_e / s`.

1. If `c log n -> 0`, then `gap(G(t)) / E gap(G(t)) -> 1` in probability. The abstract has an explicit bound for every `n`.
2. Let `R*` be the largest effective resistance of an edge in the true network, and let `H`, `B` be the norms of the sums over `e` of `L(a)^(-1/2) A_e L(a)^(-1/2)` and of the same terms times `1 - b a_e`, where `A_e` is the Laplacian of the single edge `e`, and `b = 0` or `1` for the two priors. If `t >= max( H, 3B/ε, (54 R*/ε²) log(2(n-1)/δ) )`, then `|gap(G(t)) - λ| <= ελ` with probability at least `1 - δ`.
3. Size alone is not enough: hang one vertex on a large complete graph by a single edge, all rates one. At a fixed time the gap tends to the random weight of that edge.

By the abstract the concentration bound can also be used for given counts, around the conditional mean. Then `1 + N_e` takes the place of `1 + t a_e` in the mean and of `1 + 2t a_e` in the variance of `W_e`.

## All pairs (our consequence, if the inequality holds)

If the set of possible links is unknown, every pair of vertices has a weight, and pairs with `a_e = 0` are allowed. This fits the page, which says that `G(0)` is independent of `G(∞)`. The abstract asks for positive rates; rates 0 follow by letting them tend to 0 on the complete graph, since both sides of the inequality are continuous in the rates. Then no further assumption is needed.

**Corollary.** *For all rates `a_ij >= 0` on the pairs of `n` vertices and all `t`,*

    gap(G(t)) = (1 + O(sqrt(log n / (n + tλ)))) · (tλ + n)/s

*with probability `1 - O(1/n)`; the constant is absolute.*

*Proof.* The mean Laplacian is `D = (t L(a) + nI)/s` on the vectors with sum zero, so `D >= (tλ + n)/s`. The vector of an edge has squared length 2, hence `R_e <= 2s/(tλ + n)` and `c <= 2/(tλ + n)`. In He's inequality `V <= 2c`, so its error term is at most `2 sqrt(cu) + cu`; take `u = 2 log(2n)`. `gap(D) = (tλ + n)/s`. ∎

So for large `n` the random process `t -> gap(G(t))` is at each time close to a fixed curve. For the flat prior the curve is `λ + n/t`. Therefore:

- **The time needed is `n/λ`.** For the flat prior, `gap(G(t))/λ -> 1` if and only if `tλ/n -> ∞`.
- **Comparison with counting.** The plain estimate `gap(N/t)` needs only `tλ/log n -> ∞` (same proof, without the term `n`). The flat prior is worse by the factor `n/log n`, because it adds one invented count to each of the `n(n-1)/2` pairs. With the prior density `w^(α-1)` in place of the flat one the curve is `λ + αn/t`, and for `α <= 1/n` a time of larger order than `log n/λ` is enough again.

## The next question

Aldous and Li ask more in their paper (Sections 1 and 4.1): at times of order one the observed network is not connected, but most vertices lie in one large component. Can one infer from a good restricted gap there that the true network is well connected on most vertices, with minimal assumptions on the rates? He's theorem says nothing about this. The page `observed-connectivity-certifies-true-connectivity` answers it with yes, up to constant factors.

The exact condition for concentration in question 1, for the gap and for many other network quantities, is on the page `network-minimum-predictable-iff-no-rare-edge-matters`.
