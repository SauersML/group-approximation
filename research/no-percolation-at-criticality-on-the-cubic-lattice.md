---
rg: 2
id: no-percolation-at-criticality-on-the-cubic-lattice
kind: claim
title: "On the cubic lattice there is no infinite cluster at the critical point, neither for edges nor for vertices"
distinct_from:
  no-percolation-at-criticality-quasi-transitive: "that is the theorem for edges on all quasi-transitive graphs; this is the cubic lattice only, but also for vertices."
---
**ESTABLISHED (literature import)** by `no-percolation-at-criticality-cubic-lattice-via-openai`. The proof cited here is by
OpenAI, [*Critical bond and site percolation on the cubic lattice*](https://github.com/openai/math/tree/main/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026), 24 September 2026. It is not
the first one that was made public, see the history.

**In plain words.** Open each street of an endless three-dimensional city with the same probability. If it is small, one can only walk through a finite part of the
city; above a certain value, some paths go on forever. Exactly at this value there are none yet. The same is true if one opens or closes
the crossings instead of the streets.

**Statement.** Take `Z^3` with edges between nearest neighbours.
1. Keep each edge independently with probability `p`, and let `p_c` be the infimum of the `p` for which there are infinite clusters. At
   `p = p_c` almost surely all clusters are finite.
2. The same holds if vertices are kept instead of edges, at the critical probability for vertices.

So in both models the probability that the origin lies in an infinite cluster is a continuous function of `p` at the critical point.

**History, as told in the paper.** This was a classical open problem. In the plane it was known (Harris and Kesten for edges, Russo for vertices), and in high
dimension by the lace expansion (Hara and Slade; for edges from dimension eleven on by Fitzner and van der Hofstad; for vertices also Heydenreich and
Matzke). For edges on slabs (layers of finite thickness) it was proved by Duminil-Copin, Sidoravicius and Tassion. Kozma and
Nitzan (2024) connected the problem with a conjectured inequality between connection probabilities in finite graphs; the inequality at the heart of this
paper contains it. The paper names public accounts that came before it. Leder (August 2026) reports a formal proof in Lean for edges on `Z^d` for every
`d >= 2`, and the paper says that a step of that proof already implies its inequality for edges. Two expositions of work by AI systems, prompted by Ahmed Bou-Rabee
(updated 5 September 2026), report stronger finite inequalities and the case of vertices for every `d >= 3`. The paper calls its aim
a self-contained argument for the cubic lattice. We have not read these accounts.

**What it gives us.** Part 1 is a special case of `no-percolation-at-criticality-quasi-transitive`, which is for edges on every quasi-transitive
graph. Part 2 is the only case of vertices that we have on a page. For vertices on `Z^d` with `d >= 4` the paper names the public exposition mentioned
above; for other groups we have not looked for sources.

**Not said.** Nothing about the behaviour near the critical point, such as exponents.
