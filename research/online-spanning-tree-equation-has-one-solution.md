---
rg: 2
id: online-spanning-tree-equation-has-one-solution
kind: claim
title: "The limit cost of an online spanning tree, for every starting forest, is the only solution of the equation of Aldous, Angel and Berestycki with a further term for a giant component"
distinct_from:
  the-online-spanning-tree-cost-converges: "that page is about the number c, the cost when one starts with single vertices; here the cost for every starting forest is described by an equation in infinitely many variables"
---

**In plain words.** Links between `n` places are offered one after the other at random prices, and you must take or refuse each one at once until all places are joined. How much does the best strategy pay on average, if some places are joined already? Only the sizes of the pieces matter. In an unfinished draft of 2008 David Aldous, Omer Angel and Nathanael Berestycki wrote down an equation that the answer should satisfy for large `n`. It has infinitely many variables, one for each size. They conjectured that it has exactly one solution and that this solution is the answer. We prove this for the equation with a further term. The term is for a *giant*, a piece that contains a fixed share of all places. Such a piece has no size in the list, but small pieces can join it. For starting forests without a giant the further term is zero. But our uniqueness statement is about the equation for all starting forests together, not only for these.

## Statement

A forest on `n` vertices is described by `y = (y_1, y_2, ...)`, where `y_i` is the fraction of the vertices in pieces of size `i`. Let `S` be the set of all `y` with `y_i ≥ 0` and `Σ y_i ≤ 1`, with coordinatewise convergence. The number `g(y) = 1 - Σ y_i` is the share of the giant. Each edge is offered at the times and prices of a Poisson process of intensity 1 on `[0,1] × [0,∞)`. Let `F_n(y)` be the smallest expected price of a spanning tree if a forest on `n` vertices with the vector `y` is given for free. Such a vector has `Σ y_i = 1`. The points of `S` with a giant, `Σ y_i < 1`, appear only in the limit, when the largest pieces grow with `n`. For a function `G` on `S` let `G_i` be its partial derivatives and

`D_ij = i G_i + j G_j - (i+j) G_(i+j)`, `D_i = i G_i`.

These say how much is gained when two pieces of sizes `i` and `j` are joined, or a piece of size `i` and the giant. The equation is

`G(y) = (1/4) Σ_(i,j) y_i y_j D_ij^2 + (1/2) g(y) Σ_i y_i D_i^2`, `G(0) = 0`, `G > 0` elsewhere.   (E)

The 2008 draft has (E) without the second sum, on the same set `S` and with `G(0) = 0`, as its equation (9). Where `Σ y_i = 1` the two equations agree. (The printed formula has a further factor `ij` and explains `D_ij` only as a partial derivative. The factor is right if one counts pieces, `y_i/i`, instead of vertices. We read the formula as the limit of the exact recursion that stands above it in the draft, as Shmalo does.)

1. **Limit.** There is a continuous function `G` on `S` such that `F_n(y^n) -> G(y)` whenever `y^n` is the vector of a forest on `n` vertices and `y^n -> y`.
2. **Only solution.** `G` is a viscosity solution of (E), and the only one. If (E) has a continuous solution that is differentiable along all possible mergers, with all `D_ij, D_i ≥ 0`, then it is `G`.
3. **Certificates.** `√G(y)` is the supremum of `w(y)` over the polynomials `w` in finitely many `y_i` with `w(0) = 0` for which the right side of (E), with `w` in place of `G` and with `[D]_+` in place of `D`, is at most `1/4` everywhere on `S`.
4. **Finite `n`.** The recursion of the draft for `F_n` (its Theorem 3) has only one solution with `F(π) > F(π+e)`, the condition (2) of the draft. Without this condition there can be more: for three single vertices the equation is `(3/2)(r-1)^2 = r`, with the roots 2.215... and 0.451...

The number `c = G(1, 0, 0, ...)` is the limit cost from single vertices for Poisson offers. The original problem offers each edge once, in random order. By a theorem of Zixuan He the limit is the same; see [the page on the constant](the-online-spanning-tree-cost-converges.md).

**Example.** For `w = √2 arcsinh √y_1` the right side in item 3 is exactly `1/4`. This `w` is not a polynomial, but `G ≥ w^2` holds for it too. So `c ≥ 2 arcsinh(1)^2 = 1.5536...`, a bound in closed form. (Li has the same bound, in the text of 4 December 2026 named below; our referee found it independently. Shmalo's bound is better.)

DERIVATION
online-spanning-tree-equation-has-one-solution-proof

## The question

D. Aldous, O. Angel, N. Berestycki, [*Online random weight minimal spanning trees and a stochastic coalescent*](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf), draft of 16 June 2008, section 2.3. The conjecture there: equation (9) with `G(0) = 0` and `D_ij > 0` has a unique solution, `F_n -> G`, and so the cost from single vertices tends to `G(1, 0, 0, ...)`. Aldous mentions it on this [problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/online_zeta3.html). A note in the draft, signed "david", also says that an argument for uniqueness in the finite recursion is missing; item 4 is one.

A *viscosity solution* is the usual weak notion for equations of this kind. One asks for the inequality only where a smooth function of finitely many variables touches `G`, from above for one direction and from below for the other. We use a weak notion because we do not know whether `G` is differentiable.

## Why it works

* **A distance.** For `u = √G` the equation says that the right side of (E), with `u` in place of `G`, is constant, equal to `1/4`. This is an equation for a distance: `√c` is, up to a fixed scale, the length of the shortest way from "all single" to "all joined", when the only moves are mergers.
* **The giant closes the system.** With the second sum, a function of the first `K` variables sees all larger pieces only through their total share, `1 - y_1 - ... - y_K`. So the right side of (E) is continuous on `S`.
* **A game with a cut-off stands between any two solutions.** Pieces with more than `K` places count as the giant, and one may stop at any time and pay `A/n` for each piece that is left. The value `e_n` of this game changes by at most `A/n` when one piece is removed. This bound is what the comparison needs, and it is not clear for `G` itself. The proof shows `e_n ≤ u ≤ e_n + 1/A + A/(K+1)`, up to an error that tends to 0 with `n`, for *every* solution `u^2`. So there is only one.

## What was known, and what this adds

* That `F_n` converges for single vertices, and that the limit can be computed by finite control problems, is a theorem of Zixuan He ([December 2026](https://doi.org/10.5281/zenodo.24912202)). Proofs were also made public earlier, by [Matthias Irlbeck](https://github.com/MatthiasIrlbeck/online-mst-lean) (first public version 14 August 2026, for random order, with an unfinished formal proof in Lean) and by [Zhangsong Li](https://github.com/Zhangsong-Li/Zhangsong-Li.github.io/tree/HEAD/Vibe%20Mathing) (4 December 2026, for random order and Poisson offers, with an error bound for the cut-off). Both texts say that AI systems wrote them. We found them only on 17 December 2026 and did not check them. The abstract of He also states the estimate `|√F_n(y) - √F_n(z)| ≤ 2√ρ(y,z)`, `ρ(y,z) = Σ |y_i - z_i|/i`, which we use, and it has the cut-off at size `K` with a pool. **The further term is there in finite form:** in He's control problems small pieces join the pool, whose share is `g = 1 - Σ_(i ≤ K) i x_i` with `x_i = y_i/i`, at the rate `i x_i g`. In the equation that belongs to such a problem this gives the second sum of (E), cut at `K`. The abstract does not write down this equation and does not discuss a term for the giant. It says that the equation of the draft is "not required or asserted". For single vertices and Poisson offers our proof of item 1 is a second one. For other starting forests the abstract has only a comparison at the same `n`, and we found no earlier proof that they have a limit. The estimate answers a question of the draft (the "Claim" at the end of section 2.3), and our proof of item 1 rests on it.
* Yitzchak Shmalo ([December 2026](https://doi.org/10.5281/zenodo.25015683)) proved `1.8939 ≤ c ≤ 1.8959`. That paper lists as open whether equation (9) has a unique solution with `G(1,0,0,...) = c`, and whether lower bounds by potentials, which are the source of the bound 1.8939, can come arbitrarily close to `c`. Item 2 answers the first question for the equation (E), with the further term. Item 3 answers the second one for polynomials in the `y_i`. Shmalo asks for potentials that are homogeneous in the sizes; for these the answer is [yes too](homogeneous-potentials-reach-spanning-tree-cost.md).
* **A term of this kind is known from coagulation without a buyer.** In Flory's equation for merging pieces a giant takes up small pieces. For this equation and the random process behind it see N. Fournier, P. Laurençot, *Marcus-Lushnikov processes, Smoluchowski's and Flory's models* (Stochastic Processes and their Applications 119, 2009, arXiv:0706.2057), and earlier J. Norris, *Cluster coagulation* (Communications in Mathematical Physics 209, 2000). The second sum of (E) is Flory's term for the problem with a buyer.
* Item 4: Shmalo proves uniqueness for a version of the finite recursion with time and a penalty, by the same induction from coarse to fine partitions.
* The method is standard for finitely many variables: viscosity solutions (M. Crandall, P.-L. Lions), convergence of monotone schemes (G. Barles, P. Souganidis), and for many players with finitely many states A. Cecchin, *Finite state N-agent and mean field control problems* (ESAIM: COCV 27, 2021). For distances in metric spaces see Y. Giga, N. Hamamuki, A. Nakayasu, *Eikonal equations in metric spaces* (Trans. AMS 367, 2015). What we add is the equation with infinitely many variables and the further term, the game in between, and with it the uniqueness.

## What is still open

1. Is `G` differentiable, so that (E) holds in the ordinary sense?
2. A formula for `c`. The equation has a formal solution as a power series, with `c = 2 - 1/12 - 1/72 - ... ≈ 1.8957779`. That it converges to `G` is a [conjecture](online-spanning-tree-cost-has-an-explicit-series.md).
3. How fast do the polynomials of item 3 of a given degree approach `c`? They can be searched for by computer, and each one is a proof of a lower bound.

**Status (2026-12-17).** Written proof by an AI agent. A second AI agent refereed it line by line on 16 December 2026 and found no gap. They asked for a condition in item 4, a reference for `c` and changes of wording. These were made afterwards. No human expert and no proof assistant has checked it. Searched on 16 December 2026: six web searches on this equation, on controlled coalescence, and on both authors named above. Another AI agent searched independently on the same evening: DataCite, GitHub, the web, and several lists. Neither search found an earlier proof of uniqueness. arXiv was searched by title and abstract on 17 December 2026, with the same result; a second round with other words is still open. Of He's paper we could read only the abstract; if its text goes further, the credit has to grow.
