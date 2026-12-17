---
rg: 2
id: mixing-on-transitive-graphs-can-exceed-diameter-squared
kind: claim
title: "Lazy random walk on a transitive graph can need longer than any constant times degree times diameter squared: there are Cayley graphs of degree 4 whose mixing time is of order D^2 log D"
distinct_from:
  adding-bridges-makes-every-infinite-graph-fast: "That speeds a walk up by adding edges to a given graph. Here the graph is transitive and fixed, and its mixing time is compared with its diameter."
---

**The question.** Let `G` be a finite transitive graph with degree `Delta` and diameter `D`. Is the mixing time of the
lazy simple random walk at most `c Delta D^2`, with one constant `c` for all such graphs? Asked in Levin, Peres and
Wilmer, *Markov Chains and Mixing Times*, second edition (2017), Chapter 26, Question 8; it is not in the list of the
first edition (2009). The mixing time is meant in total variation, with threshold 1/4.

The question is older than the book's list. For bounded degree it was a printed conjecture: Yuval Peres, slides *Mixing
time and diameter in random graphs*, 5 October 2009 (helper.ipam.ucla.edu/publications/CMAWS1/CMAWS1_8297.pdf): "In
bounded degree transitive graphs, Tmix is known to be at most O(diam)^3 and conjectured to be at most O(diam)^2." It is
called an open problem in the lecture notes of Komjathy and Peres, *Topics in Markov chains: mixing and escape rate*
(arXiv 1506.04850, after Corollary 5.3), and Peres posed it again as Open Question 1.2 in the open problem session of a
Simons Institute workshop on 24 February 2016, where the bound for the relaxation time is credited to Babai. Breuillard and Tointon also write, for Cayley graphs, that it is not known
whether the mixing time is always at most of the order of `D^2`, with a constant that depends on the number of generators
(arXiv 1506.00886, Section 6). For the relaxation time the bound is true (Theorem 13.26 of the book).

**Answer: no, first by Kaiwen Jin.** The paper [*Slow Mixing on Vertex-Transitive Graphs of Bounded
Diameter*](https://github.com/MColbrook/AIM/pull/206), public since 3 December 2026, constructs vertex-transitive graphs with
degree `Delta = 2^r`, diameter at most 5 and mixing time at least `c Delta log r`. So no constant works for all transitive
graphs, which answers Question 8. We learned of this paper on 17 December 2026, after this page was written.

**What this page adds: bounded degree.** In Jin's graphs the degree tends to infinity. The conjecture of 2009 is about graphs
of bounded degree. It fails too: already for degree 4 there is no such constant.

The distance here is total variation. In two other distances it was known that `D^2` is not enough: in the uniform norm
the lamplighter on a ring already needs order `D^3` (Breuillard and Tointon, Section 6, who refer to Haggstrom and
Jonasson 1997 and to Peres and Revelle 2004), and in relative entropy it needs order `D^2 log D` (Ganapathy and Tetali
2006, as cited by Salez, Tikhomirov and Youssef, arXiv 2212.06028, Section 1.3). In total variation the usual lamplighter needs only order `D^2` (Haggstrom and Jonasson; Peres and Revelle).

**The graphs.** Let `m = 2h` be even, `m >= 4`. Let `a, b` be two different transpositions in the symmetric group `S_3`.
Take the wreath product `S_3 wr Z_m`: a state is a pair `(g, z)`, where the walker stands at the place `z` of a ring with
`m` places and each place `x` has a lamp `g_x` in `S_3`. There are four generators (multiplied on the right):

- the walker goes one step to the left or to the right,
- `alpha`: the lamp *at the walker's place* is multiplied by `a`,
- `beta`: the lamp *on the opposite side of the ring*, at `z + h`, is multiplied by `b`.

Let `G_m` be this Cayley graph. It is a simple graph, connected and of degree 4.

**Theorem.** There are constants `c, C > 0` such that for all large even `m`:

1. the diameter `D` of `G_m` satisfies `m/2 <= D <= 5 m`;
2. the mixing time satisfies `c m^2 log m <= t_mix(G_m) <= C m^2 log m`.

So `t_mix(G_m)` is of order `D^2 log D`, and `t_mix/(Delta D^2)` tends to infinity. The lower bound holds in the strong
form that the distance to uniform is still `1 - o(1)` at time `c m^2 log m`.

**The idea.** With `a` alone and `b` alone a lamp reaches only two states. To reach all six it must see `a` and `b` in
turn, so the walker has to travel between two opposite places. *On purpose* the walker sets all `m` lamps at once, in one
and a half trips round the ring: `O(m)` steps. *At random* they need about `m^2` steps for each trip, and each trip
brings a lamp closer to uniform only by a constant factor. All `m` lamps together look uniform only when each of them is
closer than `m^(-1/2)`, and this needs of order `log m` trips.

**Why the usual lamplighter is not enough.** If all lamp generators act at the walker's place, one trip past a lamp makes
it almost uniform, because the walker typically spends of order `m` steps there. The mixing time is then of the order of
the cover time of the ring, `m^2`. For lamps of any fixed kind, in a closely related walk, this follows from Theorem 1.4 of
Komjathy and Peres (arXiv 1208.5930). The logarithm comes from the distance between the two generators.

**A consequence.** Lee and Peres (*Harmonic maps on amenable groups and a diffusive lower bound for random walks*, arXiv
0911.0274, Remark 2.4) mention the possibility that the mean squared distance from the start has a linear lower bound
until the mixing time. The distance is never more than `D`, so the theorem excludes a bound `c t/Delta` for all times up
to the mixing time in total variation. The remark does not name the distance. In the uniform norm the possibility already fails
for the usual lamplighter on a ring with `n` places: the mixing time there has the order `n^3` (Breuillard and Tointon, Section 6), and the squared distance
is at most of the order `n^2`. Their Conjecture 2.5 is only about times up to a small multiple of `D^2`; this example says nothing
against it.

**What stays open.** For all transitive graphs `t_mix` is at most a constant times `Delta D^2 log(4 |G|)`, by Theorem
13.26 of the book and the usual bound of the mixing time by the relaxation time; and `log |G| <= D log Delta + 1`. So for
bounded degree the largest possible mixing time lies, up to constants, between `D^2 log D` and `D^3`. Is
`C D^2 log D` always enough for bounded degree, with a constant `C` that may depend on the degree? We do not know: we have
no result on it and no recorded attempt. With one constant for all degrees `C Delta D^2 log D` is not enough: Jin's graphs
have diameter at most 5, and `t_mix/Delta` tends to infinity for them.

**Credit for the groups and the device.** The groups are not new. With its generators, `G_m` is the Cayley graph of the
group called `Γ(h, 3, 2h)` by Jeremie Brieussel, *About the speed of random walks on solvable groups* (arXiv 1505.03294,
2015, Section 2.2). There the lamps on a ring are dihedral groups (`S_3` is the one of order 6), one lamp generator acts at
the walker's place and the other one at a fixed distance. The idea to place the two far apart is from that article, and so
is the idea to count how often the walker changes from one to the other (proof of Lemma 3.1), there for the speed of walks
on infinite groups. We found no mixing time and no diameter of these groups in it. Brieussel and Zheng (arXiv 1510.08040)
developed both ideas for many other lamps. Two days before this page, Zixuan He used the device on a ring, with the second half of the lamp
generators on the opposite side: *Mixing-time slowdown from bounded additions to Cayley generating sets*, 14 December
2026, doi 10.5281/zenodo.25193140, with lamps in `GL_N(2)`. That paper answers a different question, asked by Itai
Benjamini and, for bounded degree, by Hermon and Kozma (arXiv 2008.07517, Section 1.1 and Question 1.2): can a few more
generators slow a walk down? An AI agent read it in full: it does not compare
the mixing time with the diameter of the group, and its bounds stay far below the square of the diameter.

**Search.** For bounded degree we found no earlier answer (web search on 16 December 2026, and two more searches by different
AI agents, on 17 December also in arXiv, zbMATH, DataCite and GitHub). This cannot exclude one: the web searches had not shown
Jin's paper either, and only a search in the files on GitHub found it. The
problem list of the AIM workshop of 2016 (aimpl.org/markovmixing) does not contain the question. Not checked: the list of
the AIM workshop of 2004, *Sharp thresholds for mixing times*, whose pages were not found; MathSciNet; MathOverflow. Zenodo's own
search, used on 17 December, showed nothing. Known positive cases: moderate growth (Diaconis and Saloff-Coste for groups; for transitive graphs
announced by Tessera and Tointon, arXiv 1908.06044, Remark 2.9, proved for bounded degree by Berestycki, Hermon and
Teyssier, arXiv 2202.02255, Proposition 2.14, and in general by Guo, arXiv 2611.41534), and non-negative curvature (Munch and Salez, arXiv 2206.08294).

**Checked.** A different AI agent redid every line of the proof and found nothing to repair. No human expert has reviewed it.

**In Lean.** These parts are proved in Lean, with nothing assumed; they use only Lean's three standard axioms. The Lean proofs
were written by an AI agent. The definitions are in [Statement.lean](../GroupApproximation/MixingDiameter/Statement.lean). Another AI
agent compared the definitions and the two statements there, and the theorems in Main.lean that settle them, with the sources; it did
not check the proofs. The other six files were read by nobody but their author.

- For every constant `c` there is a finite connected Cayley graph of degree 4 whose mixing time (lazy walk, total variation,
  threshold 1/4) is larger than `c` times the square of its diameter: `cayleyGraphsExceed` in [Main.lean](../GroupApproximation/MixingDiameter/Main.lean).
- So Question 8 has a negative answer, which Jin gave before: `not_questionHasPositiveAnswer` in the same file.
- The explicit bounds behind it, for the graph above with `m = 4q`: the mixing time is larger than `q^2 (k + 1)` if
  `8 * 4^(k + 2) <= q` (`lt_mixingTime`), and the diameter is at most `28 q` (`connected_and_diam_graph_le` in
  [Rounds.lean](../GroupApproximation/MixingDiameter/Rounds.lean)).

*Not in Lean:* the lower bound for the diameter, the upper bound for the mixing time, the statement that the distance to uniform is
still `1 - o(1)`, rings whose number of places is not a multiple of four, the consequence for the remark of Lee and Peres, and
everything under "What stays open".
