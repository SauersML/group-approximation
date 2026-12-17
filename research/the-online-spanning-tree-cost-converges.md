---
rg: 2
id: the-online-spanning-tree-cost-converges
kind: claim
title: "Buying a spanning tree of the complete graph one offer at a time, without going back, costs c + o(1) on average, where 1.8939 <= c <= 1.8959 (proofs of convergence by Matthias Irlbeck, Zhangsong Li and Zixuan He, decimals by Yitzchak Shmalo, 2026)"
---

**In plain words.** Every link between `n` places gets a random price between 0 and 1. You want to join all places as cheaply as possible. If you see all prices first, the cheapest network costs about `ζ(3) = 1.202...`, however large `n` is; this is a famous theorem of Alan Frieze from 1985. Now suppose the links are shown to you one after the other in random order, and you must take or refuse each one at once. How much does the best strategy pay on average? The answer also settles down to a constant `c`, and `c` is close to 1.895. So not being able to go back costs a little less than 60 percent extra.

## Whose result this is

* **The question** was asked by David Aldous on a public [list of open problems](https://www.stat.berkeley.edu/~aldous/Research/OP/online_zeta3.html), on line since 2018 and passed around since 2008: prove that the mean cost of the optimal strategy converges, "and determine that constant". Behind it is an [unfinished draft of 2008](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf) by D. Aldous, O. Angel and N. Berestycki.
* **Convergence, and a way to compute the constant:** Zixuan He, *The online minimum spanning-tree limit through finite controlled coalescence*, Zenodo, 7 December 2026, [doi:10.5281/zenodo.24912202](https://doi.org/10.5281/zenodo.24912202). Proofs were also made public earlier, by [Matthias Irlbeck](https://github.com/MatthiasIrlbeck/online-mst-lean) (first public version 14 August 2026, for random order, with an unfinished formal proof in Lean) and by [Zhangsong Li](https://github.com/Zhangsong-Li/Zhangsong-Li.github.io/tree/HEAD/Vibe%20Mathing) (4 December 2026, for random order and Poisson offers, with an error bound for the cut-off). Both texts say that AI systems wrote them. We found them only on 17 December 2026 and did not check them.
* **The two decimals:** Yitzchak Shmalo, *The limiting cost of an online spanning tree lies in [1.8939, 1.8959], and random order is strictly cheaper than Poisson offers at every n*, Zenodo, 9 December 2026, [doi:10.5281/zenodo.25015683](https://doi.org/10.5281/zenodo.25015683), with [source and programs](https://github.com/yspennstate/online-spanning-tree-cost-enclosure).

Nothing on this page is claimed as ours. We only wrote out a check of the convergence.

## Statement

Two ways to make offers on the edges of the complete graph `K_n`:

* **random order:** each edge is offered once, in uniformly random order, at an independent price that is uniform on `[0,1]`;
* **Poisson:** each edge has its own Poisson process of offers (time, price) of intensity `dt dw` on `[0,1] × [0,∞)`.

The buyer decides at once and for ever, and must almost surely end with a connected graph on all `n` places. Let `C_n^R` and `C_n^P` be the smallest possible expected total prices.

1. **(Irlbeck for random order; Li; He)** Both sequences converge, and to the same number `c`.
2. **(He)** `c` is a limit of finite problems. Let `x_i` be the number of components of size `i`, divided by `n`, for `i ≤ K`, and put all larger components into one pool. Let `J(K,L,A)` be the minimum of (price paid) + `A` · (what is left of the `x_i` at time 1) for the resulting ordinary differential equation, where the controls are the price limits, between 0 and `L`, for each pair of sizes. Then `J_j = J(j^3, j^3, 4j)` satisfies `|c - J_j| ≤ 8/j`.
3. **(Shmalo)** `1.8939125 ≤ c ≤ 1.89585091`, and `C_n^R < C_n^P` for every `n ≥ 2`.

DERIVATION
the-online-spanning-tree-cost-converges-proof

The derivation covers items 1 and 2. Item 3 rests on Shmalo's paper, which uses computer calculations with exact error bounds.

## Why it works

A price of order `1/n` is what matters, and the only thing the buyer must remember is how large the pieces of the network are. So the problem is about pieces that merge, where the buyer controls the speed of merging. For a fixed list of sizes this becomes, for large `n`, a control problem for a differential equation, by the classical law of large numbers of T. Kurtz. Two simple remarks make the cut-off harmless.

* **From below:** let a second buyer copy the first one but refuse everything dearer than `L/n`. Each refusal saves at least `L/n` and leaves one more piece. If a missing link is charged `A/n` with `A ≤ L`, the copy is not dearer.
* **From above:** the draft of 2008 has a rule that joins `k` pieces in the remaining time `h` for at most `4(k-1)/(nh)`. There are at most `n/(K+1)` pieces of more than `K` places, so finishing them costs at most `4/(h(K+1))`.

The two bounds meet when first `K` and then `1/h` grow.

## What was known before

* Lower bound 1.368 and upper bound 4, numerical guess 1.9: the draft of 2008. A. Frieze and W. Pegden, *Online purchasing under uncertainty* (Random Structures and Algorithms 53, 2018, arXiv:1605.06072), have a strategy below 2.31.
* J. Remy, A. Souza and A. Steger (Combinatorics, Probability and Computing 16, 2007) study the version in which an opponent chooses the order.

## What is still open

1. **A formula for `c`.** Proved is only that it is a limit of finite calculations, and its value up to 0.002. There is a conjectured exact series, `c = 2 - 1/12 - 1/72 - ... ≈ 1.8957779`, see [its page](online-spanning-tree-cost-has-an-explicit-series.md).
2. **The equation of Aldous, Angel and Berestycki.** They conjecture that the limit cost, as a function of the starting pieces, is the only solution of a certain partial differential equation in infinitely many variables. He's proof goes around this equation, and Shmalo lists it as open. With a further term for a giant component we have a proof, see [the page on the equation](online-spanning-tree-equation-has-one-solution.md).
3. **The true speed of convergence.** A bound of order `n^(-1/13)` is [proved](online-spanning-tree-cost-has-a-polynomial-rate.md). The exact values computed by Shmalo for `n ≤ 86` look like an error of order `1/n`.

**Status (2026-12-16).** Item 1 was proved by the three authors named above, item 2 is He's in this form (Irlbeck and Li have similar finite problems), and item 3 is Shmalo's. All are preprints of this year, and we know of no referee report. *He's paper:* we could read only its long abstract, which states all constants, since Zenodo did not answer us. The derivation was written by an AI agent from these statements and is not a copy of He's proof; a second AI agent read it line by line on 16 December 2026 and found it correct. *Shmalo's paper:* we read the source once, checked only its Lemmas 5.1 and 5.2 in detail, and did not run the programs, so the two decimals are quoted, not checked. By its own declaration its results were produced with AI systems. Searched on 16 December 2026: this repository and four web searches. That search missed the proofs of Irlbeck and Li, which another AI agent found on GitHub on 17 December 2026. arXiv was searched by title and abstract on 17 December 2026, with the same result; a second round with other words is still open.
