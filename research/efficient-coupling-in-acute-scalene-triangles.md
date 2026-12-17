---
rg: 2
id: efficient-coupling-in-acute-scalene-triangles
kind: claim
root: true
title: "In every acute triangle with three different angles, two reflected Brownian motions that cannot see the future can be made to meet at the rate of the spectral gap"
---

**OPEN, as far as we could find.** This is Problem 4 on K. Burdzy's page of open problems, https://sites.math.washington.edu/~burdzy/open_mathjax.php, in the reading of Burdzy and Kendall (2000), where the two motions must not use each other's future. For some of these triangles the answer is yes: `acute-scalene-triangles-can-have-efficient-couplings` proves it for an open set of angles that contains 50, 60 and 70 degrees (17 December 2026). For all acute triangles we do not know whether the title is true or false.

## In plain words

Two particles move at random in a triangular room and bounce off the walls. We may let the second one react to the first in any way, as long as each of them, seen alone, still moves at random. How fast can we make them meet? They cannot meet faster, on the exponential scale, than heat evens out in the room. The question is whether they can meet just as fast.

## Precise statement

Let `D` be a closed triangle and `m > 0` the smallest positive eigenvalue of `-Δ/2` on `D` with Neumann boundary conditions. A *co-adapted coupling* is a pair `(X, Y)` of processes adapted to one filtration, each of them a normally reflected Brownian motion in `D` with respect to that filtration. Let `τ` be the first time with `X = Y`. **Question.** *If `D` is acute with three different angles, are there two different starting points and a co-adapted coupling with `P(τ > t) ≤ exp(-(m - ε)t)` for every `ε > 0` and all large `t`?*

## Why the words "co-adapted" are there

Burdzy's page does not say them. Without them the answer is yes in every triangle: for a maximal coupling (Griffeath 1975, Pitman 1976, Sverchkov and Smirnov 1990) `P(τ > t)` is at most the total variation distance of the two laws at time `t`, and that decays like `exp(-mt)`. Such a coupling looks into the future. Burdzy and Kendall already remark in their abstract that with this kind of cheating the rate can always be reached, and Shmalo (below) says the same about Problem 4.

## What is known for co-adapted couplings

- **Obtuse triangles: yes.** Mirror and synchronous couplings are efficient (Burdzy and Kendall, *Efficient Markovian couplings: examples and counterexamples*, Ann. Appl. Probab. 10 (2000), 362-409, Theorems 3.4 and 3.7(i)).
- **Acute, three different angles: the mirror coupling fails** (the same paper, Theorem 3.7(ii)). They ask there whether every Markovian coupling fails.
- **Right triangles and all isosceles triangles: yes, from all starting points.** Yitzchak Shmalo, *Efficient Markovian couplings of reflected Brownian motion in right and isosceles triangles*, 8 December 2026, https://doi.org/10.5281/zenodo.24958425. An isosceles triangle is folded along its axis onto a right triangle; after the folded motions have met, the two points are equal or mirror images. The paper also shows that the best co-adapted rate tends to `m` when a triangle approaches an isosceles one, and it names acute scalene triangles as open. The paper states that its proofs were produced by AI systems. We read it, but have not refereed it.

*How this was checked:* Burdzy's page; the preprint version of Burdzy and Kendall (Warwick report 331) through a reading helper, not the journal version; the source of Shmalo's paper in the author's GitHub repository; two web searches. arXiv could not be searched that evening.

## A way to look at it

Let `φ` be an eigenfunction for `m`. For every co-adapted coupling, `exp(mt)(φ(X_t) - φ(Y_t))` is a martingale, whatever the dependence between the two motions. So `exp(mt)|φ(X_t) - φ(Y_t)|` can only grow in the mean, and it grows exactly when the sign of `φ(X) - φ(Y)` changes before the meeting. This suggests: a coupling is efficient if and only if, in the long run, the sign never changes before the meeting. In other words one looks for a set `K` of ordered pairs, with `φ(x) > φ(y)` on it, which a suitable coupling never leaves before the two points meet. We have not written out a proof of this equivalence.

## Attempts

1. **No, by a blow-up near the critical point of `φ` on a short side** (16 December). In an isosceles triangle the pair ends in mirror position with positive probability, and there `φ(x) = φ(y)`. The idea was that a small asymmetry then forces a change of sign. *Where it broke:* the first point can stay on the side of the shorter leg and the pair can keep a fixed small shift from the mirror position, so the zero of `φ(x) - φ(y)` need not be reached.
2. **Yes, by a set `K` bounded by explicit surfaces** (16 and 17 December). A smooth boundary piece `{f = 0}` of such a set must satisfy `|∇_x f| = |∇_y f|`. Pieces that do: `|x - c| = |y - c|` for a point `c`; `v·(x - y) = 0`; "the midpoint of `x` and `y` lies on a given line". *What came out:* with the feet of two altitudes as points `c` and with the two altitudes as lines this works for an open set of triangles, see `acute-scalene-triangles-can-have-efficient-couplings`. *Where it is stuck:* when the two largest angles are nearly equal, a pair with one point on the longest side can leave the set, because the midpoint is then already beyond one of the altitudes.
3. **No, when the two largest angles are nearly equal but different** (17 December, only an idea). Under the mirror coupling, contacts of one point with the longest side and of the other point with a second side can alternate. They seem to turn the mirror line a little further each time, until the order of the two points is lost. *What is missing:* an argument that no other co-adapted coupling can avoid this.
