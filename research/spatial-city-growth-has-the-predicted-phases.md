---
rg: 2
id: spatial-city-growth-has-the-predicted-phases
kind: claim
title: "In the Aldous-Huang model of growing cities the predicted phase transition is real: above the line many cities of equal order with the predicted growth exponents, below it finitely many cities take everything (a problem of David Aldous)"
---

**In plain words.** People arrive one by one at random places in a square. A city attracts the newcomer the more, the bigger it is and the closer it is; if no city attracts enough, the newcomer founds a new one. Will there be more and more cities of similar size, or will a few giants swallow everything? In 2012 David Aldous and Bowen Huang predicted a sharp border between the two behaviours, with exact growth rates, by a heuristic argument and simulations. This page proves the prediction on both sides of the border, and on the critical line it finds the growth rate of the number of cities. Below the border the winner need not be alone: for some exponents two cities can share the population for ever. This last fact was found by Alper Ferudun in October 2026, before this page; we came to the same example independently.

## The question

Asked by David Aldous on the page [A Spatial Model of City Growth and Formation](https://www.stat.berkeley.edu/~aldous/Research/OP/cities.html) (rated 2.8 in the list there; read on 2026-12-16). Two texts belong to it:

* D. J. Aldous, B. Huang, *A spatial model of city growth and formation* (2012), https://arxiv.org/abs/1209.5120: the model, the heuristics, simulations;
* the [technical notes](https://www.stat.berkeley.edu/~aldous/Research/OP/cities-notes.pdf) of April 2007, marked as rough, with partial results and precise conjectures (Conjectures 1, 22, 32).

## Earlier answers to parts of the question

* A. Ferudun, *On Conjecture 1 of Aldous for a Spatial Model of City Growth: A Proof of Part (a), and Counterexamples to Parts (b) and (c) for 2α/√3 < β < 2α* (preprint, 14 October 2026), https://doi.org/10.5281/zenodo.23367463, full text at https://eulersolve.org/papers/amr-096-0023/. It proves
  * that only finitely many cities are founded if `α > 1`, for every `β > 0` (Conjecture 1(a), our part 4);
  * that for `2α/√3 < β < 2α` two cities share the population for ever with positive probability, which answers Conjecture 1(b), and for `α > 1` Conjecture 1(c), in the negative (our part 5, with the same constant);
  * that the number of cities is `O(t^(2/(β+2)))` for all parameters;
  * in its section 8, a negative answer to Conjecture 32(a) for `2α/√3 < β < 2α`, and for `β = 2α` with `α > 1`. For `β > 2α` with `α > 1` there is a sketch, and the remark that the two halves of Conjecture 32 exclude each other there, since the equation depends only on `α/β`.
* A. Kriebel, *Quantitative persistence in a fixed-city area equation* (preprint, 15 October 2026), https://doi.org/10.5281/zenodo.23393138; the [first version](https://github.com/AlecKriebel/Math/pull/880) of 6 October already has the theorem. For any finite number of fixed cities and `β > 2α` every share stays above an explicit positive bound for all times. For `α > 1` this answers Conjecture 32(a) in the negative, before Ferudun, who treats other exponents. Kriebel states that convergence, the dependence on the starting values and the random model are not settled there.

So parts 4 and 5 below, and the answer to Conjecture 32(a) in part 6, are not ours. We keep them because our proofs were found independently and use the same lemmas as the other parts. We read both texts in full; we did not check their proofs line by line. Both are unrefereed, and so is this page.

## The model

Parameters `c0, α, β > 0`. We work in the cube `Q = [0,1]^d`; Aldous has `d = 2`. At time `t` there are cities at `x_i` with populations `N_i(t) ≥ 1`, `Σ N_i(t) = t`. The influence at `y` is `I(y,t) = c0 max_i N_i(t)^α |y - x_i|^(-β)`, and the *sphere* of city `i` is the set of `y` where `i` attains the maximum. At time 1 there is one city, of size 1, at a uniform point. The arrival at time `t+1` has a uniform position `U`. With probability `1/(1+I(U,t))` it founds a city of size 1 at `U`, otherwise it joins the city whose sphere contains `U`.

`M(t)` is the number of cities, `N_(1)(t)` the largest population. Put

`κ = 1/(1 - α + β/d)`, `θ = (1-α)κ`, so that for `d = 2`: `θ = (1-α)/(1-α+β/2)` and `1-θ = β/(2-2α+β)`, the exponents of the paper.

"Almost surely, for large `t`" means: from a random time on. `C, c > 0` depend only on `d, α, β, c0`.

## Theorem

**1. Balanced growth (`0 < α < 1`, `β > dα`).** Almost surely, for large `t`:

* `c t^θ ≤ M(t) ≤ t^θ (log t)^C`;
* `I(y,t) ≥ t^(1-θ) (log t)^(-C)` at *every* point `y`, and `I(y,t) ≤ t^(1-θ) (log t)^C` outside a set of volume `1/log t`;
* *every* city has at most `t^(1-θ) (log t)^C` inhabitants, and all but the fraction `1/log t` of the people live in cities with at least `t^(1-θ) (log t)^(-C)`;
* outside a set of volume `2/log t` the nearest city is at a distance between `t^(-θ/d) (log t)^(-C)` and `t^(-θ/d) (log t)^C`.

These are the predictions (5)-(7) of the paper. In the language of section 3 of the notes: all six exponents `ζ` have the conjectured values.

**2. The critical line (`α = 1`, `β > d`).** Almost surely, for large `t`:

* `c (log t)^(d/β) ≤ M(t) ≤ (log t)^(d/β) (log log t)^C`;
* `N_(1)(t)/t ≤ (log t)^(-c)`, in particular `N_(1)(t)/t -> 0`;
* for each `ε > 0` there is a set of times of logarithmic density 1 along which the fraction of the people who live in cities of size between `t (log t)^(-d/β-ε)` and `t (log t)^(-d/β+ε)` tends to 1.

**3. Unbalanced growth (`β < dα`, any `α > 0`).** Almost surely `N_i(t)/t` converges to a limit `X_i` for every city `i`, only finitely many `X_i` are not 0, and `Σ X_i = 1`. The limit is an equilibrium: `X_i` is the volume of the sphere of city `i` when the populations are proportional to `X`. All cities together, except finitely many, have `O(t^(1-α))` inhabitants if `α < 1` and `O(log t)` if `α = 1`; and `M(t)` is of the exact order `t^(1-α)`, or `log t` (the upper constant is random).

In particular `N_(1)(t)/t` stays above a positive (random) bound. This answers the question in Remark (ii) after Theorem 2 of the notes, whether `N_(1)(t)/t^(1-ε) -> ∞` almost surely; for `α ≤ 1`, `β < 2α` it is listed as open in Ferudun's text.

**4. Strong attraction (`α > 1`, any `β > 0`; Ferudun for `d = 2`).** Almost surely only finitely many cities are ever founded.

**5. The winner need not be alone (Ferudun).** Let `d = 2` and `(2/√3) α < β < 2α`, `2/√3 = 1.1547...`. With positive probability there are two cities whose shares `N_i(t)/t` stay in `[0.49, 0.51]` for all large `t`. The example shows that for these exponents two cities can share the population for ever; this answers Conjecture 1(b) of the notes (`N_(1)(t)/t -> 1` almost surely for `β < 2α`) in the negative there, and for `α > 1` also Conjecture 1(c) (a bounded population outside the largest city). It agrees with the paper of 2012, which speaks of "a few cities" for `β < 2α`.

**6. The deterministic companion.** Fix `n` cities and let `dz_i/dt = |sphere of i| - z_i` on `Σ z_i = 1`, all `z_i(0) > 0`. If `β ≠ dα`, each solution converges to an equilibrium. For `d = 2`:

* (Kriebel for `β > 2α`, `α > 1`; Ferudun for the following exponents) For `(2/√3)α < β < 2α` there are two cities, in an open set of positions, and an open set of starting values, for which no `z_i` tends to 1. This answers Conjecture 32(a) in the negative there.
* For each `β > 2α` there are two cities, in an open set of positions, for which the limit depends on the starting values. Conjecture 32(b), stated there for `0 < α < 1`, has three parts for `β > 2α`: the shares converge (true, by the first sentence), the limits are positive (true, by Kriebel's bound), and they do not depend on the starting values (answered in the negative here). The last point follows at once from the slope formula in Ferudun's Lemma 4.1(iii), which holds for all `β/α`; we did not find it stated there.

On the border `β = dα` with `α < 1` the proof gives `M(t) = t^(1-α+o(1))` and `I(y,t) ≥ t^(α-o(1))` everywhere. So the exponents of `M` and `I` are continuous across the border, and only the exponent of the city sizes jumps, from `α` to 1.

## Why it is true, in four steps

1. *Many cities are forced.* The set where the influence is at least `b` has volume at most `C b^(-d/β) Σ N_i^(dα/β)`, and by Hölder this is at most `C b^(-d/β) t^(dα/β) M^(1-dα/β)`. So the influence is small at half of the points unless `M` is large, and new cities are founded. This gives the lower bound for `M`, with the right order and no logarithm.
2. *Weak influence cures itself.* Suppose there is at least one city within `r` of `y`, there are at most `K` within `3r`, and the influence at `y` stays small. Then the cities near `y` have the ground around them for themselves. The function `Σ N_i^(1-dα/β)` over these cities grows at a rate that does not depend on how they compete with each other. The idea is that of Proposition 19 of the notes; what is added is that `K` costs only a power of `K` and that the probability of error is exponentially small.
3. *A sum instead of a moment.* Look at `Ψ(y,t) = Σ_(s<t) 1/(1+I(y,s))`, the expected density of cities founded at `y`. If its supremum over `y` is `P`, take `r^d = K/P` with `K` of order `log P`. Then steps 1 and 2 apply at each point and give `P ≤ P/2 + (power of K) t^(1-α) P^(-(β/d-α))`. This closes the circle: `P ≤ t^θ (log t)^C`.
4. *Below the border there is an energy.* `∫ log I(y,t) dy - α log t` is bounded above (Lemma 8 of the notes) and grows on average by `(α/t) Σ (a_i - z_i)^2/z_i`, where `z_i` is the share and `a_i` the sphere of city `i`. (That `∫ log I` grows at least like `α log t` is Lemma 7 of the notes.) So it converges, a city of positive share exists, small cities starve (the idea of Lemma 4 of the notes), and the finitely many big ones follow a gradient flow to an equilibrium. Potential functions are also used for the equilibria in related models of shopping centres (the Harris-Wilson model; M. Osawa, T. Akamatsu, Y. Kogure, https://arxiv.org/abs/2011.06778); we know these only from an abstract and search excerpts.

The two cities of part 5: put them at `(1/2 ± D/2, 1/2)`. If one gets a share `1/2 + η`, its sphere grows to `1/2 + (α/β)(D + 1/(3D)) η`. For `D = 1/√3` the factor is `(2/√3)(α/β)`. If it is less than 1, the advantage is lost again. The border `β = 2α` decides whether a *tiny* city inside a big sphere can grow; the fight between two big ones has another border.

## Remarks on the sources

* In (9) of the paper the typical influence for `β < 2α` is given as `t^(1-o(1))`. With the definition used here it is `t^(α+o(1))`. We read the distance `t^(-o(1))` there as the distance to the *ruling* city; the nearest city is a tiny one.
* Conjecture 22 of the notes reads `N_(1)(t) = t (log t)^(1-2/β±o(1))`. That is the order which the heuristics give for the influence; for the populations `N = t/M` they give `t (log t)^(-2/β)`. Part 2 proves this for typical cities at typical times, and a weaker bound for the largest city at all times.
* We do not use Lemma 6 of the notes, because we could not follow the step from `Σ a_i^2` to `Σ a_i` in its proof. What we need of it holds in the time average: a city receives at most `K` people while its size is at most `K`. Part 3 contains Theorem 2(b) of the notes, almost surely.

## Attempts

* *A counterexample to the prediction for `M` by clusters.* Many cities at one spot would weaken each other. They cost only a power of their number, and Poisson-like bounds make that number logarithmic. No counterexample there.
* *Largest city on the critical line.* The bound `N_(1)(t) ≤ t (log t)^(-d/β+o(1))` for *all* times is open here. An unstable equilibrium of a few big cities could survive for a time of order `log t` on the logarithmic scale; we could not exclude such holes completely, only show that their total volume is at most `(log t)^(-c)`.

## What is still open

1. The exact order of `M(t)` without logarithms for `β > dα`, and whether `M(t)/t^θ` converges.
2. The bound for the largest city on the critical line at all times (above).
3. For which ratios `β/α` between `1/2` and `1.154` can two or more cities coexist for `d = 2`? (Ferudun left the question open up to `2/√3`.) For `β ≤ α/2` a single city wins, and for `1.154 α ≤ β < 2α` two cities can share the population for ever; see `one-city-wins-when-size-beats-distance`. In between, the first question is one on plane geometry: is there an equilibrium of two or more cities that is not unstable? If there is none, a single city wins, by part 3 of this page and part 1 there.

**Status (2026-12-17).** Proved by an AI agent in `spatial-city-growth-has-the-predicted-phases-proof`. Read once by a second AI agent, by hand, who found it correct and asked for small additions and changes of wording; these are in the text now and were read again by the same agent. Another AI agent then read the whole text by hand, line by line, and found it correct (both reports in `research-reviews/`). We ran no simulation; Ferudun reports some for part 5. Our own searches (this repository, the titles of OpenAI's manuscripts, four web searches) did not show the two preprints above. They were found by a third agent, who searched DataCite, GitHub, several lists of recent manuscripts and the web. We found no earlier answer to parts 1, 2, 3 and to the convergence in part 6. arXiv was searched by title and abstract in two rounds with different words on 17 December 2026 and showed none either. Not searched: the citation indexes.
