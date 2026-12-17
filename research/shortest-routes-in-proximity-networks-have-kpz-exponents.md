---
rg: 2
id: shortest-routes-in-proximity-networks-have-kpz-exponents
kind: claim
title: "In planar proximity networks on random points (Gabriel graph and its relatives) the shortest route between places at distance r has length fluctuations of order r^(1/3) and strays r^(2/3) from the straight line (question of David Aldous)"
---

**Answered here, as far as two readers can tell (2026-12-17).** The proof is in `shortest-routes-in-proximity-networks-have-kpz-proof`. Two AI agents who did not write it read every line independently. One of them had earlier proposed repairs in a first version of the power lower bound (now Proposition 7.1). Both found the same misstated condition. One estimate was written for the line through the two ends instead of the segment between them; one reader pointed it out, the other had missed it. The rest were small inaccuracies. All this is corrected, and both accept the final text. No human expert has looked at it, and there is no Lean proof.

**What it rests on.** On `proximity-network-routes-are-at-most-linear` and on standard probability. The plan (two sources, contacts, a recursion for their number, moving one source far away) is that of two texts in the repository [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations), whose mathematics is by the AI model Astra 6.3; no statement of theirs is used as an input. The exponent `1/3` for the length was conjectured by Hirsch, Neuhäuser and Schmidt (2016) for the Delaunay triangulation. Both bounds are proved by contradiction, so none of the constants gets an explicit value.

**What was searched (17 December 2026).** arXiv by title and abstract, in two rounds with different words, the second one with the newest papers; DataCite; public repositories on GitHub; and the web. In the words of the search report: "Nothing found for the exponents 1/3 and 2/3 in proximity networks, neither upper nor lower bounds." The author had searched arXiv separately, with the same result. Zenodo and citation indexes were not searched.

**In plain words.** Scatter towns at random over a plane and join two towns by a straight road when no other town lies in a certain region between them. The shortest route between two far towns is not straight. How far does it stray from the straight line, and how much does its length change from one random map to another?

## The question

David Aldous asks it in a public [list of open problems](https://www.stat.berkeley.edu/~aldous/Research/OP/random_proximity.html) (the page shows no year; it cites a study of 2019). In our words, for a proximity graph on a Poisson process in the plane, let `D_r` be the length of the shortest route between two vertices at distance `r`, and `T_r` the largest distance of this route from the straight segment between its ends. What are the orders of magnitude of `T_r` and of `Var D_r`?

**The statement.** Let `A` be a convex template between the open disc with diameter `xy` and the lune of `x, y`, symmetric and moved along by similarities. Two Poisson points are joined when their template holds no other point. This covers the Gabriel graph, the relative neighbourhood graph and the beta-skeletons with `1 <= beta <= 2`. The Delaunay triangulation is included as well. Let `D_r` and `T_r` belong to the shortest route between the points nearest to `0` and to `r e_1`. Then there are `mu > 1` and `0 < c < C` with, for all large `r`,

* `c r^(1/3) <= sd(D_r) <= C r^(1/3)` and `|E D_r - mu r| <= C r^(1/3)`;
* for every `eps > 0` there are `0 < c' < C'` with `P( c' r^(2/3) <= T_r <= C' r^(2/3) ) >= 1 - eps` for all large `r` (how large may depend on `eps`).

All these graphs are planar. That matters: two routes that cross must meet in a town. Networks with crossing roads, such as the random geometric graph, are not covered by this statement.

## What is known

* **Definition of the networks:** D. Aldous and J. Shun, [*Connected spatial networks over random points and a route-length statistic*](https://arxiv.org/abs/1003.3700), Statistical Science 25 (2010).
* **Mean route length is at most linear in the distance:** D. Aldous, [arXiv:0911.5296](https://arxiv.org/abs/0911.5296).
* **An upper bound with exponent 1/2, and the conjecture 1/3:** C. Hirsch, D. Neuhäuser and V. Schmidt, [*Moderate deviations for shortest-path lengths on random segment processes*](https://www.numdam.org/item/10.1051/ps/2016012.pdf), ESAIM Probab. Stat. 20 (2016) 261-292. Their Theorem 2.1 covers Delaunay, Voronoi and relative neighbourhood graphs, with Euclidean length: for every `b > 1/2`, `|D_r - mu r| <= r^b` outside an event of
  probability at most `c_1 exp(-r^(c_2))`. On page 264 they conjecture that in the plane the exponent is `1/3` for the Delaunay and Voronoi graphs. So the value `1/3` asked for here is their conjecture for these graphs, and it is older than the simulation below.
* **Shortest routes in the same direction merge**, for the Delaunay triangulation and the relative neighbourhood graph: D. Coupier and C. Hirsch, [arXiv:1603.05171](https://arxiv.org/abs/1603.05171).
* **Simulation:** A. P. Kartun-Giles, M. Barthelemy and C. P. Dettmann, [arXiv:1906.04314](https://arxiv.org/abs/1906.04314) (2019). They report two classes: wandering `3/5` and fluctuation `1/5` for random geometric and nearest-neighbour graphs, and `7/10` and `2/5` for the Gabriel graph, the relative neighbourhood graph and the Delaunay triangulation. The statement above would give `2/3` and `1/3` for the second class.
* **Upper bound for a related model:** the repository [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations) of S. Armstrong (December 2026; its text says that the mathematics is by an AI model) treats passage times for a random density in the plane that is isotropic, bounded above and below, and depends on the noise only within unit distance; Poisson points are allowed as noise. It shows fluctuations of order at most `s^(1/3)`, and reports a proof in Lean.
* **Matching lower bound for the same model, under an extra condition:** a draft in the archive of that repository (`separating.tex`, 13 December 2026), without a Lean proof. It assumes that there is a strictly favourable crossing on one fixed scale. Two readers here read the parts that we use and found no error.
* **A Poisson model without a fixed range, with a logarithm:** a draft in the same archive ([`euclidean.tex`](https://github.com/scottnarmstrong/FPP-fluctuations/blob/HEAD/research/archive/20261213T021053Z/euclidean.tex), 13 December 2026) treats the model of Howard and Newman, where any two Poisson points may be joined at cost length^`a`, `a > 1`. It states fluctuations of order at most `s^(1/3) (log s)^((2a-1)/3)`. The README lists no Lean proof for it, and we have not checked the proof. It does not cover road
  networks: there a long edge can always be replaced by two shorter ones, here it cannot.
* **Smaller than the square root:** S. Armstrong and A. Bou-Rabee, [arXiv:2610.42124](https://arxiv.org/abs/2610.42124), variance at most `C n^(1-eps)` for rotation-invariant models with bounded densities. The repository above builds on it.
* **Relations between the exponents:** R. Basu, V. Sidoravicius and A. Sly, [arXiv:2312.14143](https://arxiv.org/abs/2312.14143), for every rotation-invariant planar model that satisfies a list of assumptions. They check the list for four models; proximity networks with Euclidean length are not among them. If it can be checked for these networks, concentration on the scale of the standard deviation and the relation between fluctuation and wandering follow. We have not tried this yet.
* **Both bounds on the square lattice:** the same repository reports a Lean proof that passage times with independent edge weights have standard deviation and mean error of order `n^(1/3)`. There the weights may be unbounded, with a finite exponential moment.

**Why this does not settle the question.** A road network is not in the class of bounded densities, and it is not a lattice with independent weights. Off the roads the cost is infinite, a road can be long, and the cost of a local detour has no fixed upper bound. Cutting these quantities off at size `log r` would leave constants that depend on the cut-off.

**A variant that follows from the theorem for bounded densities.** If one may also walk across country at a fixed slow speed, and roads longer than a fixed length are left out, then the theorem for bounded densities applies directly: fluctuations are at most of order `r^(1/3)`, and the wandering is at most of order `r^(2/3)`. See `slow-walking-road-nets-fluctuate-by-cube-root`. The constants depend on the walking speed, so this does not pass to networks without walking.

## Attempts

**The upper half: carrying the bounded-density proof over to networks (December 2026).** `planar-road-nets-fluctuate-at-most-by-cube-root` states that `sd(D_r) <= C r^(1/3) (log r)^C`, and that routes stray at most `C r^(2/3) (log r)^C` with high probability, for all networks named above. So the two exponents are at most `1/3` and `2/3`. It follows the proof for bounded densities in the repository above, statement by statement, and is as reliable as that text, which one of our readers has refereed without finding an error in what is used here. That one can pass to Poisson points without a fixed range at the price of a logarithm was shown first in the draft on the Howard-Newman model there.
Two readers who did not write the proof found it correct, given that text; the first of them had found gaps in an earlier draft, see below. Its steps:

1. *Local routes* (`proximity-network-routes-are-at-most-linear`). For the relative neighbourhood graph, if `uv` is not a road there is a town `w` with `|uw|, |wv| < |uv|`. Repeating this gives chains with decreasing steps, and long chains are very unlikely. A spanning forest made of roads then gives linear route lengths with exponential tails.
2. *Exploring without a fixed range.* On scale `r` all local irregularities are smaller than a power of `log r`, outside an event of probability smaller than every power of `r`. The exploration from two sources reveals the plane with this margin.
3. *Contacts between two routes* are counted from an allowance `(log r)^C` upwards. This is where the logarithm enters.

**The lower half (December 2026).** `planar-road-nets-have-exponents-one-third-two-thirds` gives `sd(D_r) >= r^(1/3) (log r)^(-C)`, and wandering at least `r^(2/3) (log r)^(-C)` with probability at least `1 - C/r`. The length at special distances follows the draft `separating.tex` named above: move one of two sources far away and compare loss and gain over many scales. All other distances follow by cutting a long route into pieces. For the wandering, two parallel strips would otherwise give two independent lengths that are almost equal.

**Removing the logarithms (December 2026).** The logarithm came in because one margin for local irregularities had to serve the whole map, and the largest irregularity on it grows with `log r`. The proof measures the irregularity at each place separately. Three things had to change with it. The network is cut along two lines, and these lines become paved roads, so that every route ends on the line. A contact between two routes gets separate allowances for place and for time. And two routes are shown to meet at a place whose irregularity has a fixed size. For the wandering from below, a route that stays close to the straight line would be a chain of `k` independent pieces, and their sum would vary by `k^(1/6) r^(1/3)`, more than the length does.

*Mistakes in the drafts of this proof.* The author had a safety margin that could be larger than the gain it protects. A repair of another line then asked for a town outside a region in every small disc, also in discs inside this region, which is impossible; both readers found this. Both are corrected.

**A mistake in our first draft of the lower half, found by a reader.** In the text for bounded densities routes end on the far side of the strip. In a network they end at the last town before it, and another route can slip through the gap. We had written "as there" and missed it.

**Two mistakes in our first draft, found by a reader.** We bounded the cost of many bad places along a route as if they were nearly independent. They are not: one long bad region touches many steps and was counted in each of them. It has to be counted once. And a change of the points inside a disc can destroy roads far outside it, so the disc needs a ring of short roads around it which no change inside can touch.

**A shortcut that fails.** We first wanted to bound the total length of roads in a bad region by the sum of their squared lengths, which should be at most a constant times the area. For the relative neighbourhood graph this is false: the points `(0, i h)` and `(1, i h)` give many parallel roads of length 1. It is true for a minimal spanning tree of the points in the region, and this is enough.

**A shorter way that we could not carry over.** The draft on the Howard-Newman model does not count contacts at a distance. It moves one Poisson point, and only the first common point of two shortest paths matters. In a proximity network a moved point also creates and destroys roads between other points. So two routes that pass near the point, without a common town, both change, and near encounters have to be counted after all.

**A reduction that fails.** One cannot simply replace the network by a bounded density and quote the theorem above, for the reasons given under "Why this does not settle the question".

**A weaker aim that does not need these drafts.** The classical inequalities of Newman and Piza, with the relation between the exponents, suggest `1/5` and `3/5` as lower ends for isotropic models. A count over many scales suggests that they are not attained. This too is only a sketch.
