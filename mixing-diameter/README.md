# Mixing can take longer than the square of the diameter

Start a random walk somewhere in a finite graph that looks the same from each of its vertices. How long does it take until the
walk could be anywhere, with almost equal probabilities? On a ring with D places on each side of the start, the answer is about D²
steps, and this is the usual rule for how far a walk without a drift gets. Is the square of the diameter always enough?

> For lazy simple random walk on a transitive graph G with vertex degree Δ, does there exist a universal constant c such that the
> mixing time is at most c · Δ · diam²(G)?

This is Question 8 in Chapter 26 of D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, [*Markov Chains and Mixing
Times*](https://pages.uoregon.edu/dlevin/MARKOV/), second edition (2017), page 361. For bounded degree the bound was stated as a
conjecture in [slides of Y. Peres](http://helper.ipam.ucla.edu/publications/CMAWS1/CMAWS1_8297.pdf) (2009). For Cayley graphs [E.
Breuillard and M. Tointon](https://arxiv.org/abs/1506.00886) (2016, Section 6) write that it is not known whether the mixing time
is always at most of the order of the square of the diameter, with a constant that may depend on the number of generators.

**The answer is no.** There are Cayley graphs of degree 4, with diameter D as large as one likes, that need at least a constant
times D² log D steps. So a walk on a very symmetric graph can be slower than the diameter suggests, and the reason is simple: two
things that must alternate happen far apart from each other.

## The theorems

The *lazy* walk stays where it is with probability 1/2 and otherwise goes to a random neighbour. The *mixing time* t_mix(ε) is the
first time at which its distribution, from the worst starting point, is within ε of the stationary distribution in total
variation. The book writes t_mix for t_mix(1/4).

1. **The answer to the question** (`no_universal_constant`). There is no constant c such that t_mix(1/4) ≤ c Δ D² for all finite
   connected transitive graphs with at least two vertices, where Δ is the degree and D the diameter.
2. **How slow it can be** (`exists_slow_cayleyGraph`). There is a constant c > 0 such that for every ε with 0 < ε < 1 and every n
   there is a finite connected Cayley graph of degree 4 with diameter D ≥ n and t_mix(ε) ≥ c D² log D. The constant does not
   depend on ε, so just before the time c D² log D the walk can still be almost as far from uniform as it can be at all.
3. **The distance from the start** (`no_linear_bound_until_mixing`). Let κ > 0. There is no constant c > 0 such that after t steps
   the mean squared distance from the starting point is at least c t/Δ, for all finite connected transitive graphs and all times t
   with Δ ≤ t ≤ κ t_mix(1/4). [J. R. Lee and Y. Peres](https://arxiv.org/abs/0911.0274) (2013) proved such a bound until the
   relaxation time, and write in Remark 2.4: "One might conjecture that E[dist(X₀, X_t)²] continues to have a linear lower bound
   until the mixing time." Their Conjecture 2.5, about times up to a small multiple of D², is not touched.

## The proof

The idea: put a lamp at each place of a ring, and let a lamp need two different switches in turn. One switch works on the lamp
next to the walker, the other one on the lamp at the opposite side. Somebody with a plan sets all lamps in a few rounds. A random
walker needs about D² steps for each trip to the other side, and one trip only brings each lamp closer to random by a constant
factor. With many lamps, about log D trips are needed.

1. *The graph.* The ring has 4q places, and the state of a lamp is a permutation of three points. Let a and b be two different
   transpositions. There are four generators: the walker goes one place to the right, or one to the left, or multiplies the lamp
   at their own place by a, or multiplies the lamp at the opposite place by b. This is a Cayley graph of the wreath product of S₃
   with the cyclic group of order 4q.
2. *The diameter* is between 2q and 28q. Every permutation of three points is a product of a, b and a, where some of them may be
   left out. So three rounds along the ring set all lamps as one likes, and part of a fourth one brings the walker to the right
   place. On the other hand the opposite place is 2q steps away.
3. *The lamps remember.* Fix the path of the walker and average only over whether each switch was really used. Then the lamps are
   independent. There is a function f_a on S₃ with mean zero, values between −1 and 1 and f_a(1) = 1 that the multiplication by a
   does not change, and there is a similar function f_b for b. If one switch acts on a lamp again and again, the mean of the
   function for this switch stays the same, and the other mean tends to half of it. So only a change from one switch to the other
   costs a factor, at most 2. For such a change the walker has to go to the opposite side. After k trips of length q the mean of
   f_a is still at least 2^(−k−2) for every lamp.
4. *Trips are slow.* Let r be the number of finished trips and s the distance from the place where the present trip began. The
   quantity 2^r (q² + s²) does not jump when a trip ends, and in each step it grows on average by a factor of at most 1 + 1/(4q²).
   So until the time q² (k + 1) there are more than k trips only with probability at most (2/3)^(k+1).
5. *The test.* Add up f_a over all 4q lamps. In the uniform distribution the sum has mean zero, and after at most k trips it has
   mean at least 4q · 2^(−k−2). By Chebyshev's inequality the two cases can be told apart with an error of at most δ/4 each, if 4
   · 4^(k+2) ≤ δ q. If also 4 · (2/3)^(k+1) ≤ δ, then t_mix(1 − δ) > q² (k + 1). For fixed δ and all large q, k may be at least a
   constant times log q, with a constant that does not depend on δ, and this gives theorem 2. Theorem 1 follows because log D is
   not bounded, and theorem 3 because no distance is larger than D.

## What this builds on

[J. Komjáthy and Y. Peres](https://arxiv.org/abs/1506.04850) (2015) also call the question an open problem, and Y. Peres asked it
again in a [problem session](https://simons.berkeley.edu/sites/default/files/docs/4458/openproblems.pdf) at the Simons Institute
(2016, Open Question 1.2), with a constant that may depend on ε; theorem 2 answers this form too. For the relaxation time a bound
of this form is true: that list credits it to L. Babai, and it is Theorem 13.26 of the book. For the mixing time it is known for
groups of moderate growth, by P. Diaconis and L. Saloff-Coste (1994). For transitive graphs of moderate growth it was announced by
[R. Tessera and M. Tointon](https://arxiv.org/abs/1908.06044) (2019, Remark 2.9) and proved for bounded degree by [N. Berestycki,
J. Hermon and L. Teyssier](https://arxiv.org/abs/2202.02255) (Proposition 2.14) and in general by [D.
Guo](https://arxiv.org/abs/2611.41534) (2026). The constants depend on the growth. We found no earlier answer to the question.

On the usual ring with n lamps, where every switch works at the walker's own place, the order n² is enough in total variation: for
lamps that are on or off by O. Häggström and J. Jonasson (1997) and [Y. Peres and D. Revelle](https://arxiv.org/abs/math/0404190)
(2004), and for any fixed kind of lamp, in a closely related walk, by [J. Komjáthy and Y. Peres](https://arxiv.org/abs/1208.5930)
(2013, Theorem 1.4). So the distance between the two switches is what matters here. In two other distances the usual ring is
already slower: it needs the order n² log n in relative entropy, by [M. K. Ganapathy and P.
Tetali](https://arxiv.org/abs/math/0610345) (2006), and n³ in the uniform norm. We take these facts from [J. Salez, K. Tikhomirov
and P. Youssef](https://arxiv.org/abs/2212.06028) (Section 1.3) and from Breuillard and Tointon (Section 6).

The graphs themselves are not new. They are Cayley graphs of groups of [J. Brieussel](https://arxiv.org/abs/1505.03294) (2015,
Section 2.2): lamps with dihedral groups as states, where one switch works at the walker's place and the other one at a fixed
distance. In the notation of that paper ours is Γ(2q, 3, 4q), since S₃ is the dihedral group with six elements. The idea to place
the two switches far apart is from there, and so is the idea to count how often the walker changes from one switch to the other,
there for the speed of walks on infinite groups. [J. Brieussel and T. Zheng](https://arxiv.org/abs/1510.08040) (2021) developed
both for many other lamps. Before us [Z. He](https://doi.org/10.5281/zenodo.25193140) (14 December 2026) used this device on a
ring, with matrices as lamps, to answer a question of I. Benjamini, printed and continued by [J. Hermon and G.
Kozma](https://arxiv.org/abs/2008.07517): can a few more generators slow a walk down? What is added here is the comparison of
mixing time and diameter: with lamps of six states and the switches at opposite places the diameter stays of the order of the
ring, while the walk needs about log D trips. Random walks with lamps, and lower bounds by a test function, are classical; both
are in the book.

Of the articles of Diaconis and Saloff-Coste, Häggström and Jonasson, Peres and Revelle, Ganapathy and Tetali, and He we read at
most the abstract, and of the other papers the places we cite, not the whole papers. We claim no approval by anybody cited here.

## What can be used elsewhere

* `lt_mixingTime`: the explicit bound for the graph with 4q places. If 0 < δ < 1, 4 · (2/3)^(k+1) ≤ δ and 4 · 4^(k+2) ≤ δ q, then
  t_mix(1 − δ) > q² (k + 1). The diameter is between 2q and 28q (`two_mul_le_diam`, `connected_and_diam_graph_le`).
* `exists_distance_le`: on a finite connected graph with at least two vertices the lazy walk converges, that is, for every ε > 0
  there is a time t with d(t) ≤ ε. With it, `distance_mixingTime_le` says that d(t_mix(ε)) ≤ ε.
* `sum_wt_le_of_far`: Chebyshev's inequality for finitely many independent terms, each with mean zero and second moment at most 1:
  the sum of n terms has absolute value at least r with probability at most n/r².
* `IsSymm.lazyWalk_mulVec`: for a finite set S of generators that does not contain 1 and contains all inverses, one step of the
  lazy walk on the Cayley graph changes a function F into the function with the value F(x)/2 + m(x)/2 at x, where m(x) is the mean
  of F(xs) over all s in S.

## Scope

The theorems are lower bounds for special graphs. For Cayley graphs with a bounded number of generators the order D³ is always
enough (Breuillard and Tointon, Section 6). Whether a constant times Δ D² log D is always enough is not answered here. All graphs
are finite, connected and simple.

AI agents, directed by Sauers, found and formalized the proof and wrote this text; no human expert has checked it. The AI systems
used are not named here. Released under the [Apache License 2.0](LICENSE).
