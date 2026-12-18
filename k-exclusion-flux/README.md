# The flux of K-exclusion with jumps in one direction has no corners and no line segments

Particles sit at the places of the line `ℤ`, at most `K` at a place. At rate one, independently for every place `i`, a jump from `i` to
`i + 1` is attempted. It happens if there is a particle at `i` and there are fewer than `K` at `i + 1`. This is the totally asymmetric
`K`-exclusion process: all jumps go in one direction. Its *flux* `f(ρ)` is the number of particles that cross a bond in a unit of time, in
the long run, if there are `ρ` particles at a place on average.

T. Seppäläinen left open how regular `f` is (*Second class particles as microscopic characteristics in totally asymmetric nearest-neighbor
K-exclusion processes*, Trans. Amer. Math. Soc. 353 (2001), 4801-4829, [arXiv:math/0009040](https://arxiv.org/abs/math/0009040)):

> Currently we have no information about the regularity of `f` for `1 < K < ∞`. As suggested by `f_1` and `f_∞`, we would expect `f` to be
> `C^1` and strictly concave, in other words, for its graph to have no corners or line segments. (After (2.6).)

> At present we cannot ascertain strict concavity or differentiability of `f` for `2 ≤ K < ∞`. (Section 2.3.4.)

**It is so, for every whole number `K ≥ 1`:** the flux is strictly concave on `[0, K]`, and it has a continuous derivative there, at the two
ends from one side.

**Why it is interesting.** For `2 ≤ K < ∞` we know of no formula, neither for the flux nor for an equilibrium of the particles. Known were
bounds for `f`, the symmetry `f(ρ) = f(K - ρ)`, and that `f` is concave and continuous. So the shape of `f` cannot be read off from a
formula; it has to come from the way the particles move. It decides how a crowd of particles spreads and where jams
form: a line segment would give a whole interval of densities one common speed, and a corner would give one density a whole interval of
speeds.

**Why it is true.** Noise forbids both. Over a line segment all randomness that reaches a place would come from a narrow strip of space and
time, and a narrow strip makes more noise than there is. At a corner a route could be laid in two ways that do not meet, both at nearly the
least price. Two independent prices that nearly agree hardly fluctuate, but at a corner prices would have to fluctuate nearly as much as a
random walk.

## What is proved

No result from the literature is assumed.

**`flux_no_corners_no_segments`.** Let `K ≥ 1` be a whole number.

1. Almost surely there is exactly one process `ξ^k` for every whole number `k`.
2. There is a function `f` that is the flux as Seppäläinen's paper defines it.
3. Every such `f` is strictly concave on `[0, K]`, and it has a continuous derivative on `[0, K]`, at the ends from one side.

The definition of `f` is that of the paper, copied in three steps. The processes `ξ^k` are driven by the same attempts to jump (Section 4.1
there). Their almost sure limit on large scales defines a function `g` (formula (5.2)). And `f` is the conjugate of `g` (after (5.3)): `f(ρ)`
is the infimum of `g(x) + x ρ` over all real `x`. Only the values of `f` on `[0, K]` matter.

Parts 1 and 2 are Seppäläinen's. They are in the statement so that part 3 speaks about something that exists, and they are proved in Lean, too.

That this `f` is the mean number of particles that cross a bond in a unit of time, in the limit of long times and for every evenly spread
start (at most `K` particles at a place, and `ρ k` in every `k` neighbouring places, up to a bounded error), is proved in the same library
(`IsFlux.mean_crossings` in `ModelTests`). It is not part of the compared theorem.

## What is not stated

* **`K = 1` was known.** There `f(ρ) = ρ(1 - ρ)` (H. Rost, Z. Wahrsch. Verw. Gebiete 58 (1981), 41-53).
* **Jumps in both directions** are not treated, and neither are jumps over more than one place.
* **`K = ∞`,** no bound on the number of particles at a place, is not treated. There a formula is known, `f(ρ) = ρ/(1 + ρ)`.
* **How strongly the flux bends** is not said. The derivative is continuous and strictly decreasing, but nothing is claimed about a second
  derivative or about any rate.
* **The equation for the density on large scales** is not part of the statement. That the density is a weak solution of the conservation law
  with the flux `f` is Seppäläinen's theorem about the same `f`.

## The proof

1. *Heights.* Give every bond a height: the steps between neighbouring bonds are the numbers of particles, and a height changes by one when
   a particle crosses its bond. An attempt to jump replaces a height by the smallest of three numbers. So the mean height is subadditive in
   the time and concave in the density, and the flux exists and is concave. A height is also the least price of a way through space and
   time, where the steps of a way and the clocks along it have prices. That the flux exists and is concave, and that heights are least
   prices, is due to Seppäläinen (1999).
2. *The two definitions agree.* The mean number of crossings from any evenly spread start and the conjugate of the limit `g` are the same
   function on `[0, K]`.
3. *No line segments.* If `f` were straight on an interval, the clocks that matter for the height at one place would lie in a narrow strip.
   Two far places would then depend on different clocks. Their heights would be nearly uncorrelated, although the difference of the two heights
   varies little, and so each height would fluctuate little. But all clocks together always keep a fixed influence. If only the few in a
   narrow strip share it, the height fluctuates much. This is a contradiction.
4. *No corners.* Suppose that `f` has a corner at a density `p` between `0` and `K`. Then there is a cone of directions in which ways have
   the same mean price for each unit of time, in the limit of long times. Take the best ways from two places to a late time. They meet
   early, because the flux is bent by step 3. In a direction inside the cone small savings are cheap, so the two families of ways come close
   to each other only a few times, and so they meet at a typical place. There a few fresh clocks make the variance of the difference of the
   two prices grow with the distance of the two places. So prices fluctuate nearly like a random walk. But then there are two separate ways
   around a parallelogram, one along each pair of its sides, whose prices are both nearly the least. They use different clocks and are
   independent, so the least price hardly fluctuates at that scale. This is a contradiction.
5. *The ends.* `f` is zero at `0` and at `K`, and at most the distance to each of them. So its slopes there are bounded. A concave function
   with a derivative at every point inside and bounded slopes at the ends has a continuous derivative, the ends included.

## What this builds on

* **The question,** the definition of `f`, its existence, its concavity and the description of heights by least prices are T. Seppäläinen's:
  the paper above and *Existence of hydrodynamics for the totally asymmetric simple K-exclusion process*, Ann. Probab. 27 (1999), 361-415.
* **The same question for queues.** J. B. Martin (*Large tandem queueing networks with blocking*, Queueing Syst. 41 (2002), 45-72) asked for
  queues in a row with room for `c` customers each: "(i) When is gamma strictly concave?" and "(ii) Is gamma always continuously
  differentiable?" For exponential service times these queues are the particles here, with `c = K`, and `gamma` is dual to the flux: (i)
  asks for a flux without corners, (ii) for one without line segments. This package does not state the theorem for queues.
* **First passage percolation came before, and the step without corners follows it.** The limit shape there is the counterpart of `g`, the
  conjugate of the flux, so the two properties change their names: a strictly convex shape belongs to a flux without corners, a
  differentiable one to a flux without line segments. OpenAI (*Strict convexity and differentiability of the planar exponential
  first-passage limit shape*, 24 September 2026, repository `openai/math`) proved both properties of the limit shape for exponential
  weights. S. Armstrong and A. Bou-Rabee (*Geodesics and the limit shape in planar first-passage percolation*, draft of 28 November 2026,
  repository `nitromannitol/FPP-Geodesics`, Part V; with a Lean proof registered at Palomar on 5 December 2026) did so for much more general
  weights, and J. Shunia ([hexagon:2612.00567](https://hexagonmath.org/abs/2612.00567)) proved strict convexity for weights with a density
  and an exponential moment. Most of the last part of step 4 has a counterpart in that Part V, which by its own words follows OpenAI's
  proof: the very long way along an end of the cone that has to keep to its row, the comparison of its pieces with independent ones, and the
  use of two separate ways. What is different here is that prices are known to fluctuate nearly like a random walk, so that one
  parallelogram at one scale is enough. For first passage percolation more is known by now: by a Lean proof registered at Palomar on 18
  December 2026 (S. Armstrong, *Fluctuations of order n^(1/3) and curvature of the limit shape in planar first-passage percolation*), the
  boundary of the limit shape has positive curvature for a large class of independent weights. Nothing like that is claimed here for the
  flux.
* **The plan for the noise** in step 4, two families of ways with a handicap, fresh randomness between them and a small saving that is
  cheap, is that of S. Armstrong (*Fluctuations and curvature in planar first-passage percolation*,
  [hexagon:2612.02098](https://hexagonmath.org/abs/2612.02098), 14 December 2026), for first passage percolation. That text also has the
  picture of step 3, a strip that is too narrow for the noise, in the section "The upper bound rules out corners", and in its Section 13 the
  step that a straight piece of the shape takes its fluctuations from its two ends. H.-G. Kwak and Y. Zong (*Strong KPZ universality for
  directed polymers and last-passage percolation*, 14 December 2026, public on GitHub) have a similar plan for directed paths.
* **One sum over the rings of the clocks** follows the proof of Lemma 3.1 in *Strong KPZ universality for last-passage percolation* (version of
  16 December 2026, repository `nitromannitol/KPZ-universality`), a text produced with AI agents run by A. Bou-Rabee, Z. Yang and L. Zhang.
* **Last passage percolation.** C. Janjigian, F. Rassoul-Agha and T. Seppäläinen (*Differentiability of the shape function in the planar
  corner growth model*, [arXiv:2611.33433](https://arxiv.org/abs/2611.33433), 24 November 2026) proved the counterpart of "no line segments"
  for general independent weights in the plane, and announce the counterpart of "no corners". `K`-exclusion is not mentioned there.
* **Ballistic deposition.** *KPZ Universality for Ballistic Deposition and Convergence to the Directed Landscape* (working draft of December
  2026 without a named author, repository `szaninovich-hub/Ballistic_Deposition_KPZ`, made by AI by its own words) claims for one rule of
  ballistic deposition that the limit shape is strictly concave and, between its two ends, twice continuously differentiable. Its
  description does not mention `K`-exclusion.
* **Older ideas.** That noise forbids flat pieces of a limit shape, which belong to corners of the flux, is in S. Lalley (Electron. Commun.
  Probab. 8 (2003), 135-141), under two hypotheses. The comparison of a strip with its noise goes back to C. M. Newman and M. S. T. Piza
  (Ann. Probab. 23 (1995), 977-1005).
* **Tools proved here again in Lean** are due to J. van den Berg and H. Kesten (events that happen at disjoint places, 1985), J. Mecke (sums
  over the points of a Poisson process, 1967), T. E. Harris (silent places cut the line into finite pieces, 1972), H. P. Rosenthal (moments
  of sums, 1970), W. Hoeffding (sums of bounded variables, 1963), S. Watanabe (Poisson processes with new numbers, 1964), G. Vitali and M. B.
  Porter (limits of analytic functions, 1903 and 1904), and P. Diaconis and L. Saloff-Coste (comparison of energies along chains, 1993).
  Disjoint events for Poisson processes were treated by C. Bezuidenhout and G. Grimmett (1991), R. Roy and A. Sarkar (1992) and J. van den
  Berg (1996).

We did not check the proofs in the works of 2026 named above, and nothing from them is assumed. Seppäläinen's paper of 1999 was read only in
excerpts. The older papers named under *Tools*, and that of Newman and Piza, are cited for credit; this text does not rest on a reading of
them.

Added here are, for `2 ≤ K < ∞`, that the flux has no line segments and that it has no corners. Two searches by different AI agents on 17
and 18 December 2026, the first one for line segments only, found no earlier proof; OpenAlex and MathOverflow have not been searched yet.
This is not a priority claim, and we claim no approval by anybody cited here.

The proof written for people is
[*The flux of K-exclusion has no corners and no line segments*](https://github.com/SauersML/group-approximation/blob/main/papers/k-exclusion-flux/k-exclusion-flux.pdf).

## What others can use

* `KExclusion.Whole.sameFlux` (in `KExclusion/Whole/SameFlux`): the flux defined by the processes `ξ^k` and the one defined by counting
  crossings agree on `[0, K]`.
* `KExclusion.Price.heightsArePrices` (in `KExclusion/Price/Starts`): for every start whose steps lie between `0` and `K`, the height at one
  place after a whole number of units of time has the law of a least price of ways, as a limit over larger and larger boxes.
* `measure_apart_le` (in `KExclusion/Apart/Finite`): the inequality of van den Berg and Kesten for two events that prefer small values, with
  finitely many independent coordinates whose values lie in a countable ordered set. `infinitePi_apart_le` (in `KExclusion/Apart/Infinite`)
  is the same for countably many coordinates. `field_apart_le` (in `KExclusion/Apart/Clocks`) is a form for Poisson clocks, only for events
  of the kind "somebody in a countable family hears few rings".
* `lintegral_sum_rings` (in `Growth/Line/Clock`): Mecke's formula for one ring of a Poisson clock with a finite mean number of rings.
* `integral_sum_pow_le` (in `KExclusion/Price/Sums`): Rosenthal's upper bound for the moments of even order of a sum of independent
  variables with mean zero.

AI agents, directed by Sauers, found and formalized the proof and wrote this text; no human expert has checked it. The AI systems used are not
named here. Released under the [Apache License 2.0](LICENSE).
