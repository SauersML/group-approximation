---
rg: 2
id: martingale-for-practical-purposes
kind: claim
title: "A price can pass any finite list of fair-game tests and still be known completely from the first instant; and if one day of past data gives no advantage, then the game is exactly fair"
---

**In plain words.** A martingale is a fair game: whenever you decide to stop, your average gain is zero. David Aldous asks what it should mean that a real price is a martingale "for practical purposes": some stopping rule may beat it, but nobody can practically find one. Here "find" is read as **find from past data**. This page proposes a definition and proves four theorems about it. No finite list of tests comes near to fairness. One day of past data, if it is of no use at all, already forces exact fairness. In between there is an exact example: a price that looks like Brownian motion, that is worth `√(2/π)` a day to somebody who knows its law, and worth almost nothing to somebody who has seen fewer than very many days.

**Asked by** David Aldous, [Martingale, for practical purposes](https://www.stat.berkeley.edu/~aldous/Research/OP/fields.html), on a public list of open problems, where it has the number 0.5: the most open in words of all. The page asks for a definition that makes sense, and, as a second approach, what remains if only few of the exponentially many martingale conditions are imposed.

**Status.** Proved in `martingale-for-practical-purposes-proof`; Theorems 1 to 4 were read by one AI reader. Theorem 2' was found by that reader and checked by the author. The reader also pointed out the first two papers under "Related work". The proofs are short and use standard tools. This is one reading of the question, by data and not by computing time. The idea that efficiency depends on what a trader can do is older, see "Related work". We did not find the theorems below in six web searches by the author and two by the reader; arXiv was not searched separately. A text found afterwards, by A. Kriebel (3 October 2026), is earlier and overlaps with two of them: with the count in Theorem 2 and with the last part of Theorem 4. The credit is given there.

## The definition

Paths are `X = (X_t)`, `0 ≤ t ≤ 1` or `t = 0, ..., n`, with fixed start `x_0`. A **market** is a random law `μ` on paths. Given `μ`, the days `ω_1, ω_2, ...` are independent, **all with the same law** `μ`. Traders do not know `μ`.

A **rule with `N` days of data** picks, from `ω_1, ..., ω_N`, a stopping time `T` for the next day. Its value is `E X_T(ω_(N+1)) - x_0`. Let `v_N` be the largest absolute value of all such rules, and `v_∞` the same when the rule may also depend on `μ`.

* The market is a martingale (for almost every `μ`) exactly if `v_∞ = 0`. This is "there exists".
* **The market is a martingale for practical purposes, at `N` days and tolerance `ε`, if `v_N ≤ ε`.** This is "it is practical to find".

**This is a property of a random law, not of one process.** Aldous asks for a property of a process `X`. If `μ` is one fixed law, then `v_N = v_∞` for every `N`, and the definition says "martingale" again. Everything lies in the uncertainty about `μ`, and another distribution of `μ` gives another answer. We think that this is a fair reading: in cryptography, one of the fields that Aldous names for the distinction, hardness also belongs to a family with a random key and not to one fixed object.

Stopping times are taken for the right-continuous filtration of the path.

## Theorem 1: a finite list never helps in continuous time

Let `T_1, ..., T_m` be any stopping times on `[0,1]`, and let `A` be any set of paths that Brownian motion `B` is in with probability 1. There is a process `Y` with these properties:

* `Y` takes at most `m + 2` different paths, all in `A`. So each path can have quadratic variation `t` along dyadic times, the right modulus of continuity, and any other almost sure property of Brownian paths.
* `E Y_(T_i) = 0` for every `i`.
* Any two of the paths differ at arbitrarily small times. So the whole future of `Y` is known immediately after time 0, and some stopping time `T` has `E Y_T = E max B = √(2/π)`.

A *countable* list can be enough: for continuous paths with integrable maximum there is a fixed countable list of stopping times that forces the martingale property. So the border lies exactly between finite and countable.

## Theorem 2: in discrete time, `m` tests buy `log_2(m+1)` coin flips

Let `X` be a walk with `n` steps `±1`. It is a martingale only if all `n` steps are fair coin flips. For any `m` stopping times there is such a walk with `E X_(T_i) = 0` for all `i` and

* entropy at most `log_2(m+1)`,
* martingale part (in Doob's decomposition) of variance at most `log_2(m+1)`, instead of `n`,
* a betting strategy with stakes `±1` that wins at least `n - log_2(m+1)` on average, out of at most `n`.

For `m = 2^k - 1` with `k ≤ n` all three bounds are sharp: there are `m` stopping times that force the first `k` steps to be fair.

**Credit.** The count at the border is earlier. A. Kriebel ([pull request 514](https://github.com/AlecKriebel/Math/pull/514), 3 October 2026, Theorem 3) fixes `n` fair coin flips and lets the price vary: fewer than `2^n - 1` stopping times, fixed in advance, always miss some price that is not a martingale. Here it is the other way round: the steps of the price are fixed and the law varies. Theorem 2 gives the same count, since a law on at most `m + 1 < 2^n` paths is not the fair one. Kriebel's missed process is explicit and has a short description, but its advantage may be exponentially small. What Theorem 2 adds is how far from fair the missed law can be, for every `m`.

The third point is about betting, where the stake may change its sign at every step. The definition above is about stopping once. For stopping there is this version, with small errors instead of exact zeros.

**Theorem 2'.** Let `0 < ε ≤ 1` and `k < n` with `2^k > (2n^2/ε^2) log(2(m+1))`. For any `m` stopping times there is a `±1` walk whose first `k` steps are fair coin flips and determine all the others, with `|E X_(T_i)| ≤ ε` for all `i`, and with a stopping time `T` such that `E X_T ≥ E max_(j ≤ n-k) S_j - ε`, where `S` is the fair walk.

If `m` is polynomial in `n` and `ε = 1/n`, then `k = O(log n)` is enough, and the gain is about `√(2n/π)`. This is as much as somebody would win on the fair walk who knows its whole path in advance.

So a polynomial number of conditions controls only `O(log n)` steps out of `n`. Such classes still obey the classical laws that they test. For example, the `n` rules "stop at the first visit to `a`, or at time `n`" give Doob's bound `a P(max X ≥ a) ≤ E max(-X_n, 0)` for all `a`. A walk can obey them all and have only `log_2(n+1)` bits of chance in it. This is the negative half of an answer to Aldous's second approach. Whether some natural list of polynomial length gives a tractable class stays open here, apart from this one bound. Under extra assumptions Kriebel has such lists (Theorems 1 and 4 there): for an observer with a small finite filtration, and for explicit Markov models with few states, all observed.

## Theorem 3: one useless day of data means exact fairness

Let `X` be square integrable, with right-continuous paths if time is continuous. **If `v_1 = 0`, then `v_∞ = 0`.** If no rule that looks at one past day has any advantage, then almost every `μ` is exactly a martingale law.

With zero days this is false. Let each day have one single move, and let one coin toss, made once and for all, decide whether it is up on all days or down on all days. Then `v_0 = 0`, but the law is not fair. The market of Theorem 4 is another example.

There is a bound behind it. Let prices lie in `[0,1]`, let `s < t`, and let `A` be an event known at time `s`. Let `d(μ)` be the mean gain, under `μ`, of holding from `s` to `t` on `A`. Then `v_1 ≥ E[d(μ)^2] / 6`. The rule is simple: repeat yesterday's trade if it made more than `u` yesterday, for a good `u`.

So "practical" can only be a matter of quantity. In this model, with independent days of the same law, there is no market with a real edge in which one past day is worth exactly nothing.

## Theorem 4: the exact price of not knowing the law

Let `W_1, ..., W_M` be independent Brownian paths on `[0,1]`, drawn once and for all, and let every day be one of them, chosen uniformly. Then

`v_∞ = √(2/π)` and `v_N = (1 - (1 - 1/M)^N) √(2/π) ≤ (N/M) √(2/π)`.

A single day is exactly Brownian motion. Somebody who knows the law knows the whole day at its first instant. Somebody with `N` days of data has almost nothing until `N` is of the order of `M`. So this market is a martingale for practical purposes, and is not close to a martingale.

**The other side.** Let prices lie in `[0,1]`. Suppose there is a list of `m` stopping times such that, for almost every `μ`, at least one of them has mean gain at least `δ`. Then `v_N ≥ δ/4` as soon as `N ≥ (32/δ^2) log(8m/δ)`: follow the rule that did best so far. (The first step, that after about `log(m)/δ^2` days all `m` averages are close to their means, is Hoeffding's inequality with a union bound. Kriebel's Theorem 5A uses it in the same way, to search a fixed list of stopping rules with sample paths.) Hence a market can hide a real edge from `N` days of data only if every list that catches the edge is exponentially long in `N`. In other words, `N` days of data are enough to search a list whose length is exponential in `N`.

## What this does not say

* "Practical" is read here as "from past data". A reading by computing time is a different question and is not treated.
* The market in Theorem 4 is built for the purpose. Whether real prices have small `v_N` is a question for data.

## Related work

* **An earlier attempt at the same question:** A. Kriebel, 3 October 2026, [pull request 514](https://github.com/AlecKriebel/Math/pull/514) (AI-assisted, not refereed; we read the five proof files, not the programs). Besides the count and the two kinds of polynomial lists named above, its fifth part takes "practical" as access to sample paths, as we do, for a fixed list of rules and a tolerance. It shows that no bounded number of samples can decide whether one given law is exactly fair. This does not conflict with Theorem 3, which is about the advantage of rules on average over the random law and not about such a decision. The text calls Aldous's question unresolved. We did not find Theorem 1, Theorem 2', Theorem 3 or the exact formula of Theorem 4 there.
* **Efficiency relative to resources:** J. Hasanhodzic, A. Lo and E. Viola, [A computational view of market efficiency](https://arxiv.org/abs/0908.4580), Quantitative Finance 11 (2011), 1043–1050. They take the idea from computer science and call a market efficient with respect to resources, such as time or memory, if no strategy within these resources makes a profit. This is Aldous's distinction in the reading that we leave out. They then study strategies that see only the last `m` returns, and how such strategies change the market.
* **The law known or estimated:** R. Da, S. Nagel and D. Xiu, [The statistical limit of arbitrage](https://www.nber.org/papers/w33070), NBER working paper 33070 (2024). By its abstract (we read no more), traders who learn from past data can stay far below the best performance possible with the law known, when the true pricing errors are weak and rare. This is the same gap as between `v_N` and `v_∞`, in a model of many assets.

* **Finitely many conditions, finitely many paths:** the idea is Tchakaloff's theorem. On Wiener space it is used by T. Lyons and N. Victoir, *Cubature on Wiener space*, Proc. R. Soc. Lond. A 460 (2004), 169–198, to match iterated integrals. Theorem 1 uses it for stopping times and adds that the paths separate at once.
* **Another finite set of conditions:** H. Föllmer, C.-T. Wu and M. Yor, [On weak Brownian motions of arbitrary order](https://www.numdam.org/item/AIHPB_2000__36_4_447_0), Ann. Inst. H. Poincaré Probab. Statist. 36 (2000), 447–487: for every `k` there are processes that are not Brownian motion and have the same `k`-dimensional laws.
* **Efficiency when investors must learn:** I. Martin and S. Nagel, [Market efficiency in the age of big data](https://www.nber.org/papers/w26586), J. Financial Economics 145 (2022), 154–177. They separate what a later observer sees in the data from what an investor could have used in time.
