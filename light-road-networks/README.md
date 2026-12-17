# Light Steiner spanners in dimension three and higher (in work)

This package has not been compiled as a whole yet. Until this paragraph is gone, the theorem does not count as
proved in Lean.

## The question

S. Bhore and C. D. Tóth, [*Light Euclidean Steiner spanners in the plane*](https://arxiv.org/abs/2012.02216v2) (2020, SoCG 2021),
Question 1, page 3:

> Do there exist Euclidean Steiner (1 + ε)-spanners for a finite set of points in ℝ^d, of lightness O(ε^(-d/2)), for any d ≥ 2?

Finitely many towns are to be joined by roads. The shortest way to connect them by direct links is a shortest spanning tree, but on
a tree the way between two neighbours can be very long. Suppose that no way may be more than a fraction ε longer than the straight
line. Roads may have junctions anywhere; these are called Steiner points, and such a network is a *Steiner (1 + ε)-spanner*. How much
longer than the tree must it be? The *lightness* is this factor.

## The answer

Yes, for every d ≥ 3. For d = 2 Bhore and Tóth proved it in the same paper. That some bound depends only on ε and the dimension
was known since 1995; the question is the right power of ε. It is ε^(-d/2): Bhore and Tóth had shown in
[2020](https://arxiv.org/abs/2010.02908) that no smaller power is enough.

## Why it is interesting

If every road must run straight from town to town, without junctions, the right power is ε^(-d), up to a logarithm (H. Le and
S. Solomon, [*Truly optimal Euclidean spanners*](https://arxiv.org/abs/1904.12042), 2019). So junctions bring the factor down to about
its square root, in every dimension d ≥ 2. And the proof answers a question on networks with a theorem of analysis, on how far a
connected set can be from a line at all its places and at all sizes.

## The theorem

For every d ≥ 3 there is a constant C such that for every finite set P of points in ℝ^d and every 0 < ε ≤ 1/2 there is a finite set
S of segments with these two properties:

* from each point of P to each other one there is a walk along segments of S of length at most (1 + ε) times their distance;
* the total length of S is at most C · ε^(-d/2) times the length of a shortest spanning tree of P.

The segments may end anywhere, also outside P. A walk changes from one segment to another only at a common end point, not where two
segments cross.

## The idea

A road of length D may leave the straight line by about √ε · D, since this makes it longer by about ε · D only. So all pairs of points in
one tube of length D and width √ε · D can share a road, and short branches lead from the points to it. The branches get steeper in
stages, the closer they come to the points.

This also shows where the power comes from. From a box of width √ε · D about ε^(-(d-1)/2) roads of length D can go out whose
directions differ by more than √ε, while the tree has length at least about √ε · D near the box. The quotient of the two lengths is
about ε^(-d/2). But if one built such roads in every ball of every size, the cost would grow with the number of sizes. Two things
prevent it.

1. **Flat places need no roads.** Where the points lie almost on a line, one can travel on roads of smaller size. The theorem of Jones
   and Okikiolu says that a connected set of given length can be far from a line only at few places and sizes; its length pays for the
   roads there, and also where many small bends have added up.
2. **Crowded places pay once.** Where many points lie close together, a road is needed only if its tube has points near both
   ends. So a ball needs all its roads only if its points are spread as evenly as on a surface of dimension d - 1. A ball inside it
   that is b times smaller then has only about the share b^(-(d-1)) of them, but would need the share 1/b to need all its own roads. For
   d ≥ 3 that is far too little, so the smaller ball has to pay with other points, and each piece of the connecting set pays at
   boundedly many sizes only. In the plane the two shares are equal, and this argument says nothing. In a crowded ball the
   connecting set can be made much shorter if it only has to reach a coarser net, and these savings add up to at most its length.

The sum over all places and all stages of the branches is then a convergent series.

## What this builds on

* **The question.** S. B. Rao and W. D. Smith ([1998, full version, Section 6](http://graphics.stanford.edu/courses/cs468-06-winter/Papers/rs-tsp.pdf))
  studied how much junctions can save. They sketched a proof that random points need roads of order ε^(-(d-1/d)/2) times the shortest
  connecting tree even with junctions, and asked for the constants in the exponents. Bhore and Tóth asked the question above in 2020, and Tóth
  posed it again in 2025 ([Dagstuhl Reports 15(5), Section 5.13](https://doi.org/10.4230/DagRep.15.5.134)).
* **Bounds before.** That some constant is enough for every ε, even without junctions, was shown by G. Das, P. Heffernan and
  G. Narasimhan (1993) for d = 3 and by G. Das, G. Narasimhan and J. S. Salowe (1995) in every dimension;
  [Das and Narasimhan (1995)](https://www.cccg.ca/proceedings/1995/Paper18.pdf) extended it to all points of a given network. For
  some constant stretch, short cuts were added in the plane to connected sets by P. Jones (1990) and to curves by C. Kenyon and
  R. Kenyon (1992), and to curves in higher dimensions by J. Garnett, P. Jones and D. Marshall (1992).
  For d ≥ 3 H. Le and S. Solomon proved ε^(-(d+1)/2), up to logarithms, in 2020: [first](https://arxiv.org/abs/2007.11636) with a second
  term that grows with the quotient of the largest and the smallest distance in P, [then](https://arxiv.org/abs/2008.10582) without it.
* **Flat places.** P. Jones (1990, plane) and K. Okikiolu (1992, all dimensions). The Lean proof follows
  C. J. Bishop, *The traveling salesman theorem for Jordan curves* (2022), Section 3. The plan to build where a set is not flat and
  where small bends have added up is due to [J. Azzam and R. Schul (2012)](https://arxiv.org/abs/0912.1356), for a constant stretch.
* **Roads at one place.** Trees with junctions that are both short and nearly straight were studied by M. Elkin and S. Solomon (2015) and
  by S. Solomon (2015); the theorem in the plane rests on them, and our branches are similar.
* **Crowded places.** The weights go back to O. Frostman (1935), the choice of the balls to A. S. Besicovitch's covering theorem.
* **Lean 4 and Mathlib,** with the work of all their contributors.

Added here is the upper bound with this power for every d ≥ 3; we found no earlier proof. The Lean proof assumes none of these
theorems. We did not open the papers of Das, Heffernan and Narasimhan, of Jones (1990), of Garnett, Jones and Marshall, of Frostman
and of Besicovitch; of Okikiolu's we saw only the first page. We claim no approval by anybody cited here.

## What can be reused

* `jonesOkikiolu`: for each d and A there is a constant C such that, for all finitely many segments in ℝ^d with a connected union Γ and
  every finite set of places (j, q) in which places of the same scale 2^j are at least 2^j apart, the sum of β² · 2^j is at most C
  times the sum of the lengths of the segments. Here β measures, in units of 2^j, how far Γ is from a line in the ball of radius
  A · 2^j around q.
* `exists_shorter`: if a compact connected set G of finite length is very long in certain balls, there is a compact connected set that
  still contains given points of G far from each other, and is shorter by a fixed fraction of the length of G in these balls.
* `sum_integral_le`: functions with values in [0, 1] on a set of finite measure, sorted into classes, have integrals with a bounded
  sum if they overlap boundedly often in each class and, for each of them, the much higher classes take away at most half. This is
  the step "each piece pays at boundedly many sizes".
* `le_length_inter_ball`: in every metric space, a connected set that contains x and a point at distance at least r from x has length
  at least r in the ball of radius r around x.

## Scope

The case d = 2 is not part of the Lean theorem, and neither is the lower bound. The constant depends on d, and no value is given.
The theorem is about the length only. It says nothing about the number of junctions or segments, and it gives no algorithm. For the
number alone a bound was known before: Le and Solomon (2019, Theorem 1.3) showed that ε^(-(d-1)/2) segments for each point of P are
enough in every fixed dimension, up to logarithms of 1/ε.

## How it was made

AI agents, directed by Sauers, found and formalized the proof and wrote all text. The AI systems used are not named here.
No human expert has reviewed this work. Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
