---
rg: 2
id: efficient-couplings-in-every-triangle-from-all-points
kind: claim
root: true
title: "In every triangle and from any two starting points, two reflected Brownian motions that cannot see the future can be made to meet at the rate of the spectral gap"
---

**Proved** (17 December 2026): `efficient-couplings-in-every-triangle-proof`. It answers Problem 4 on K. Burdzy's page of open problems, https://sites.math.washington.edu/~burdzy/open_mathjax.php, for all starting points and with the exact rate, in the reading where the two motions must not use each other's future. **For triangles with an angle of at least 90 degrees and for isosceles triangles, Yitzchak Shmalo proved it before for every rate below `m`, also from all starting points** (8 December 2026, see below). What this page adds are acute triangles with three different angles, and the exact rate `m` from all starting points. In triangles with an angle of at least 90 degrees Shmalo has the exact rate too for points that are already in order. From all starting points Shmalo's proofs lose only a power of `t`: they give `C (1+t)² exp(-mt)` in isosceles triangles (said there in the proof on nearly isosceles ones) and `C (1+t) exp(-mt)` in triangles with an angle of at least 90 degrees (if one combines two lemmas; this line is not written there). A second reader went through the proof line by line, by hand, and found no error. The special case of *some* starting points in acute triangles is `efficient-coupling-in-acute-scalene-triangles`. On 16 and 17 December 2026 an AI agent searched arXiv (15 queries), the web (6 searches), DataCite and GitHub, looked through the titles of 100 papers citing Burdzy and Kendall, and found no earlier answer for acute triangles with three different angles, from some or from all starting points. This cannot exclude one. There is no computer check.

## In plain words

Two particles move at random in a triangular room and bounce off the walls. We may let one react to the other in any way, as long as each of them, seen alone, still moves at random. How fast can we make them meet? In general they cannot meet faster, on the exponential scale, than heat evens out in the room. The answer is that they can always meet just as fast, whatever the triangle and wherever they start.

## Precise statement

Let `D` be a closed triangle and `m > 0` the smallest positive eigenvalue of `-Δ/2` on `D` with Neumann boundary conditions. A *co-adapted coupling* is a pair `(X, Y)` of processes adapted to one filtration, each of them a normally reflected Brownian motion in `D` with respect to that filtration. Let `τ` be the first time with `X = Y`. **Theorem.** *There is a constant `C`, depending only on `D`, such that for all `x, y ∈ D` there is a co-adapted coupling started at `(x, y)` with `P(τ > t) ≤ C exp(-mt)` for all `t ≥ 0`.*

The printed question is about acute triangles and asks only for the rate `m - ε` for every `ε > 0`. Here `m` is the eigenvalue of `-Δ/2`, half of that of the Laplacian. If the second eigenfunction takes different values at `x` and `y`, no coupling has a better rate.

**What is not claimed.** The pair `(X, Y)` alone need not be a Markov process. The coupling uses a hidden third point and remembers which of three rules it is following. Burdzy and Kendall speak of Markovian couplings; a pair that is itself Markov and reaches the exact rate from all starting points is on `efficient-markov-couplings-in-every-triangle`. For every rate below `m`, Shmalo had such pairs before, in right, obtuse and isosceles triangles.

## The idea

1. **A set that is never left.** Let `R` be the corner with a largest angle and `N`, `P` the two others. There is an explicit closed set `K` of ordered pairs which a suitable coupling never leaves before the meeting. On `K` the first point is at least as close to `P` as the second one, and the second at least as close to `N` as the first. So the function `|x-N| - |x-P|` keeps the two points in order, its mean difference decays like `exp(-mt)`, and this controls the probability of not having met.
2. **A third point.** The corner `N` is so extreme that `(x, N)` is in `K` for every `x`. So let a third motion `Z` start at `N`, and couple `X` with `Z` and `Y` with `Z`, both by the noise that drives `Z`. When both have met `Z`, they have met each other. `X` and `Y` themselves may lose their order on the way; this does no harm.

The second step uses only that one point can be coupled well with every other point. So it works for reflected Brownian motion in any domain where such a point exists. To start from an extreme state is a familiar idea, for example in the monotone "coupling from the past" of Propp and Wilson (1996), which Burdzy and Kendall discuss.

## What is known for co-adapted couplings

- **Right, obtuse and isosceles triangles, all starting pairs: yes, for every rate below `m`.** Yitzchak Shmalo, *Efficient Markovian couplings of reflected Brownian motion in right and isosceles triangles*, 8 December 2026, https://doi.org/10.5281/zenodo.24958425. In right and obtuse triangles the two points move independently until they are ordered, and then the mirror coupling keeps the order; an isosceles triangle is folded along its axis. There the pair is itself a Markov process. The paper names acute triangles with three different angles as open. It states that its proofs were produced by AI systems. We read it, but have not refereed it. The proof here does not use it.
- **Obtuse triangles, some starting pairs, done before that.** Mirror and synchronous couplings reach the rate if the line through the two starting points has a direction strictly between those of the two short sides (Burdzy and Kendall, *Efficient Markovian couplings: examples and counterexamples*, Ann. Appl. Probab. 10 (2000), 362-409, proofs of Theorems 3.4 and 3.7(i)). They define efficiency by some pairs, not all, and say that the stronger condition seems very hard to verify except in trivial examples.
- **Acute, three different angles: the mirror coupling fails** (the same paper of Burdzy and Kendall, Theorem 3.7(ii)). They ask there whether every Markovian coupling fails.
- **Couplings that look into the future** reach the rate in every triangle, by maximal couplings (Griffeath 1975, Pitman 1976, Sverchkov and Smirnov 1990). So the question is only interesting for co-adapted ones.

*How this was checked:* Burdzy's page; the preprint version of Burdzy and Kendall (Warwick report 331), not the journal version; the source of Shmalo's paper in the author's GitHub repository; the searches named at the top.

## Attempts

Roads to all starting pairs. The roads to the set `K` are on `efficient-coupling-in-acute-scalene-triangles`.

1. **Steer every pair into `K` with the mirror coupling.** Outside `K` the mirror line cuts off the corner `R`, or lies in one other kind of position. From there the mirror coupling leads into `K`, or into `K` with the two points exchanged, or to a meeting. *Where it stopped:* the time this takes has an exponential tail, but we could not show that its rate is at least `m`. The two exits have opposite order, so the order argument says nothing about it.
2. **No, by a pair with equal values of the second eigenfunction.** *Where it broke:* such a pair may lose its order, but each of its points keeps its order with the third point.
3. **Yes, by the third point.** This is the proof named at the top.
