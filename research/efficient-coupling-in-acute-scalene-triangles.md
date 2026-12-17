---
rg: 2
id: efficient-coupling-in-acute-scalene-triangles
kind: claim
root: true
title: "In every acute triangle with three different angles, two reflected Brownian motions that cannot see the future can be made to meet at the rate of the spectral gap, from suitable starting points"
---

**Proved** (17 December 2026): `efficient-coupling-in-acute-scalene-triangles-proof`. This is Problem 4 on K. Burdzy's page of open problems, https://sites.math.washington.edu/~burdzy/open_mathjax.php, in the reading of Burdzy and Kendall (2000), where the two motions must not use each other's future, and for some starting points. On 16 and 17 December 2026 an AI agent searched arXiv (15 queries), the web (6 searches), DataCite and GitHub, looked through the titles of 100 papers citing Burdzy and Kendall, and found no earlier answer for acute triangles with three different angles, from some or from all starting points. This cannot exclude one. A second reader went through the proof line by line, by hand, and found no error. There is no computer check.

## In plain words

Two particles move at random in a triangular room and bounce off the walls. We may let the second one react to the first in any way, as long as each of them, seen alone, still moves at random. How fast can we make them meet? They cannot meet faster, on the exponential scale, than heat evens out in the room. The question is whether they can meet just as fast.

## Precise statement

Let `D` be a closed triangle and `m > 0` the smallest positive eigenvalue of `-Δ/2` on `D` with Neumann boundary conditions. A *co-adapted coupling* is a pair `(X, Y)` of processes adapted to one filtration, each of them a normally reflected Brownian motion in `D` with respect to that filtration. Let `τ` be the first time with `X = Y`. **Theorem.** *If `D` is acute and one angle is strictly larger than the two others, then there are two different starting points, a co-adapted coupling and a constant `C` with `P(τ > t) ≤ C exp(-mt)` for all `t ≥ 0`.* This covers all acute triangles with three different angles. The printed question asks only for the rate `m - ε` for every `ε > 0`; here `m` is the eigenvalue of `-Δ/2`, half of that of the Laplacian. Acute triangles without a strictly largest angle are isosceles and are covered by Shmalo's theorem below.

**All starting points.** The bound here is shown for starting pairs in an explicit set, which contains pairs on which the second eigenfunction takes different values; this is what Burdzy and Kendall ask of an efficient coupling. The same rate from all starting pairs, and in every triangle, is `efficient-couplings-in-every-triangle-from-all-points`; its proof uses this set and a third point. The rule of the coupling remembers which of three modes it is in, so the pair alone is not claimed to be a Markov process.

## Why the words "co-adapted" are there

Burdzy's page does not say them. Without them the answer is yes in every triangle: for a maximal coupling (Griffeath 1975, Pitman 1976, Sverchkov and Smirnov 1990) `P(τ > t)` is at most the total variation distance of the two laws at time `t`, and that decays like `exp(-mt)`. Such a coupling looks into the future. Burdzy and Kendall already remark in their abstract that with this kind of cheating the rate can always be reached, and Shmalo (below) says the same about Problem 4. The public board [open-math-agents](https://github.com/lefttosolve2/open-math-agents) states the problem in Lean without the word. A [proposal there](https://github.com/lefttosolve2/open-math-agents/pull/257751) of 11 December 2026 derives that version from a spectral estimate and a maximal coupling, and leaves both as assumptions. So this reading was noted there before this page.

## What is known for co-adapted couplings

- **Obtuse triangles: yes.** Mirror and synchronous couplings are efficient, from some starting points (Burdzy and Kendall, *Efficient Markovian couplings: examples and counterexamples*, Ann. Appl. Probab. 10 (2000), 362-409, Theorems 3.4 and 3.7(i)).
- **Acute, three different angles: the mirror coupling fails** (the same paper, Theorem 3.7(ii)). They ask there whether every Markovian coupling fails.
- **Right, obtuse and all isosceles triangles: yes, from all starting points, for every rate below `m`.** Yitzchak Shmalo, *Efficient Markovian couplings of reflected Brownian motion in right and isosceles triangles*, 8 December 2026, https://doi.org/10.5281/zenodo.24958425. In right and obtuse triangles the points move independently until they are ordered, and then the mirror coupling keeps the order. An isosceles triangle is folded along its axis onto a right triangle; after the folded motions have met, the two points are equal or mirror images. The paper also shows that the best co-adapted rate tends to `m` when a triangle approaches an isosceles one, and it names acute scalene triangles as open. The paper states that its proofs were produced by AI systems. We read it, but have not refereed it.

*How this was checked:* Burdzy's page; the preprint version of Burdzy and Kendall (Warwick report 331) through a reading helper, not the journal version; the source of Shmalo's paper in the author's GitHub repository; the searches named at the top.

## The idea of the proof

Let `N, P, R` be the corners, the largest angle at `R`, and let the *mirror line* be the perpendicular bisector of the two points. One looks for a set of ordered pairs which a coupling never leaves before the meeting. On it `x` is at least as close to `P` as `y`, and `y` at least as close to `N` as `x`; this is enough for the exact rate. The mirror coupling keeps the mirror line still, except when a point touches a side. It loses the order only when the midpoint crosses one of two altitudes in the wrong position. From that moment the movements of the two points mirror each other in this altitude instead, until the mirror line passes through a good point: the foot of the altitude, or the corner `R`. The corner `R` is the key. A mirror line through `R` stays at `R` while the points touch the two sides that meet there, and a contact with the third side turns it to the safe side.

## Attempts

Roads that did not work, or not fully. Only the fourth was read by a second reader.

1. **No, by a blow-up near the critical point of the second eigenfunction `φ` on a short side.** In an isosceles triangle the pair ends in mirror position with positive probability, and there `φ(x) = φ(y)`. The idea was that a small asymmetry then forces a change of sign. *Where it broke:* the pair can keep a small shift from the mirror position, so `φ(x) = φ(y)` need not be reached.
2. **No, by pairs very close together.** For such pairs the mirror line is a chord of the triangle. The plan was to force the coupling along the chord and to force the chord to turn about its ends, until the order is wrong. *Where it broke:* two points at equal distance from an end of the chord can pass from one mirror direction to another without being close together in between. Some patterns, such as two chords from one point of the longest side at right angles to the two other sides, pass every test of this kind.
3. **No, by driving one point straight to a corner or to a level set of `φ`.** This gives conditions that every order-keeping coupling must satisfy, for example that `y` is always at least as close to the minimum of `φ` as `x`. *Where it stopped:* these conditions do not contradict each other.
4. **Yes, with the midpoint held inside the triangle `P`, `N`, orthocentre.** This works, but only under four inequalities for the angles, see `acute-scalene-triangles-can-have-efficient-couplings`. They fail when the two largest angles are very close to each other: then the midpoint gets beyond one of the altitudes. The set in the proof above allows this. A set between the two had one leak left, with the mirror line through `R`; keeping the mirror line at `R` closes it.
5. **Yes, with `x` at least as close as `y` to one end of the longest side, to `R` and to the orthocentre.** *Where it broke:* when the two points are at equal distance from the orthocentre and the mirror line is strictly between two altitudes, the wrong point can touch a side first.

**Positions that every order-keeping coupling must avoid** (by hand, not read by a second reader; not used in the proof). Suppose that a co-adapted coupling keeps `φ(X) ≥ φ(Y)` until the meeting, that `P` is the only maximum of `φ` and `N` its only minimum. Then always `|X-P| ≤ |Y-P|` and `|X-N| ≥ |Y-N|`. Let `E` and `F` be the feet of the altitudes from `N` and `P`. If `x ≠ y` and `|x-N| = |y-N|`, then also `|x-E| ≥ |y-E|`. The reason: up to the first contact of `Y` with `PR` the difference of the distances from `N` cannot grow on average, so it stays 0. If `x` were nearer to `E`, both points could run outwards along their rays from `N`, `X` would meet `PR` first, and its distance from `N` would be pushed below that of `Y`. In the same way `|x-P| = |y-P|` forces `|x-F| ≤ |y-F|`.
