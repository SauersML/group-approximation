---
rg: 2
id: a-fast-decoupled-state-on-a-line-is-alone
kind: claim
title: "On a line a stationary measure that forgets exponentially fast and is asymptotically decoupled is the only one, and every start is forgotten"
---

**What it is for.** The open claim `a-memory-on-a-line-has-a-slow-phase` says that a line cannot keep a bit with phases that forget exponentially fast. This page names what is missing: a fast phase with a rival must make some wrong words of length `n` cheaper by a factor `exp(c n)`, through surroundings across a gap proportional to `n`. We do not know whether "fast" allows that.

**Setting.** A probabilistic cellular automaton with finite alphabet, range `r >= 1` and a translation invariant rule. Given the time before, the new letters are independent, and each letter has probability at least `p > 0`. Write `q = log(1/p)`. Let `mu` be a translation invariant stationary measure.

- `mu` is *fast* with rate `g > 0` if `|mu(B and A_t) - mu(B) mu(A_t)| <= C L^C exp(-g t)` for every event `B` on an interval of length `L >= 1` at time 0 and every event `A_t` on a fixed interval `J` at time `t`; `C` may depend on the length of `J`.
- **(D+)** with functions `c`, `w`: `mu(A and B) <= exp(c(n)) mu(A) mu(B)` for every event `A` on a cube of side `n` and every event `B` on finitely many places at distance `> w(n)` from it.
- **(D-)** with functions `b`, `w`, on the line: `mu(A and B) >= exp(-b(n)) mu(A) mu(B)` for `A` on an interval of length `n` and `B` on finitely many places to the left of it at distance `> w(n)`.

Both halves together, with `c, b = o(n^d)` and `w = o(n)`, are contained in C.-E. Pfister's notion "asymptotically decoupled". Gibbs measures for summable potentials have it.

**Theorem.**
1. *(Every dimension.)* Let `mu` satisfy (D+) with `c(n) = o(n^d)` and `w(n) = o(n)`. Then every translation invariant stationary measure `nu` satisfies `nu(a) <= exp(o(n^d)) mu(a)`, uniformly over all patterns `a` on a cube of side `n`. So the relative entropy density of `nu` with respect to `mu` is 0.
2. *(Line.)* Let `mu` be fast and satisfy (D+) with `limsup (c(n) + 3 w(n) q)/n < g/(2r)`. Then `mu` is the only translation invariant stationary measure.
3. *(Line.)* Let `mu` be fast and satisfy (D+) and (D-) with `limsup (c(n) + b(n) + 4 w(n) q)/n < g/(2r)`. Then for every start and every local event `A` the probability of `A` at time `t` tends to `mu(A)`, uniformly over all starts. In particular `mu` is the only stationary measure of any kind.

Nothing is assumed about other stationary measures or their number. Part 3 gives no rate.

**Zero or one** (every dimension, no positive probabilities needed, no (D)). Let `mu` be stationary, and for every local event `A` let the mean over starts `x` drawn from `mu` of `|P_t(x,A) - mu(A)|` tend to 0. Let `b_J(t)` be the supremum over all starts of the total variation distance to `mu` on the finite set `J` at time `t`, and `b` the supremum over `J` of its limit. Then `b` is 0 or 1. So for such a measure any bound below 1 that is uniform in the start and in `J` already gives convergence from every start.

**What a memory on a line must contain (no assumption (D)).** Let `d = 1`.
- *Corollary 1.* Let `mu` be fast and not the only translation invariant stationary measure. Let `0 < delta < g/(6rq)` and `0 <= c' < g/(2r) - 3 delta q`. Then for infinitely many `n` there are a word `A` of length `n` and an event `B` on places at distance `> delta n` from it, on both sides, with `mu(A and B) > exp(c' n) mu(A) mu(B)`.
- *Corollary 2.* Let `mu` be fast, and suppose the automaton does not forget every start uniformly. If `c', b' >= 0` and `delta > 0` satisfy `c' + b' + 4 delta q < g/(2r)`, then for infinitely many `n` (D+) fails with `c(n) = c'n`, `w(n) = delta n`, or (D-) fails with `b(n) = b'n`, `w(n) = delta n`.

So in a fast phase that has a rival, far surroundings make some long word exponentially more likely, across a gap proportional to its length. See the open claim `a-memory-on-a-line-has-a-slow-phase`, and for surroundings on one side only `fast-one-sided-decoupled-phases-on-a-line-are-alone`.

**In words.** In one step on a long interval almost no relative entropy is lost, because only the two ends can feed it. So in almost every block the other measure looks exactly like `mu`, given its surroundings. If surroundings hardly matter for `mu`, the other measure is not much larger than `mu` on any word. Fast forgetting then beats this factor.

**Line and plane.** Part 1 holds in every dimension. Parts 2 and 3 need that the letters next to an interval are few compared with its length, which is of the order of the time in which it is forgotten.

**Not known to us:** a stationary measure on a line with positive probabilities that is asymptotically decoupled and not Gibbs; and whether a fast phase always satisfies (D+), which would prove more than the open claim.

**Credit. The method is old, and for Gibbs and product measures the content is known in substance.**
- Bounding the entropy production in a box by terms at its boundary goes back to R. Holley (1971) and to R. Holley and D. Stroock, *In one and two dimensions, every stationary measure for a stochastic Ising model is a Gibbs state* (Comm. Math. Phys. 55, 1977, 37-45).
- A. F. Ramírez (ESAIM: Probability and Statistics 6, 2002, 147-155, https://www.numdam.org/articles/10.1051/ps:2002008/) uses it for spin systems in continuous time that need not be reversible: an invariant product measure is the only translation invariant one in every dimension, the only one in dimensions 1 and 2, and in dimension 1 every start converges to it. For the convergence he quotes T. S. Mountford (J. Math. Kyoto Univ. 35, 1995, 43-52) and A. F. Ramírez and S. R. S. Varadhan (J. Math. Kyoto Univ. 36, 1996, 869-875).
- In continuous time, on a line with finite range, a unique stationary measure already attracts every start (Mountford 1995). So there the content of part 3 beyond Mountford is that `mu` is unique among ALL stationary measures, not only among the translation invariant ones. In discrete time uniqueness alone does not give convergence in general (P. Chassaing and J. Mairesse, https://arxiv.org/abs/1009.0143); part 3 proves the convergence directly.
- That one stationary Gibbs measure makes all translation invariant stationary measures Gibbs for the same potential is due to H. Künsch (Z. Wahrsch. verw. Gebiete 66, 1984, 407-424) for spin systems, and for automata it is Proposition 2.2 of P. Dai Pra, P.-Y. Louis, S. Roelly (https://arxiv.org/abs/1604.07970, 2002). Part 1 is the entropy half of this for decoupled measures.
- I. Marcovici and S. Taati (https://arxiv.org/abs/2605.16904) prove exponential forgetting for automata with a stationary product measure. J.-R. Chazottes, F. Redig, E. Ugalde (https://arxiv.org/abs/2507.05431), Theorem 4.2, use a Gaussian concentration bound in place of fast forgetting, for Gibbs measures.
- The definition of "asymptotically decoupled" is quoted after R. Fernández, A. Le Ny, F. Redig (https://arxiv.org/abs/math/0107081, Definition 2.12).

**Not read by us:** the papers of Holley, Holley and Stroock, and Pfister; Mountford, and Chassaing and Mairesse (excerpts only, through search results; we do not know whether the example of the latter has positive probabilities); Künsch (abstract only, through search results); and Ramírez and Varadhan 1996, whose title is the closest to part 3. In a few searches we found no earlier source for the statement with decoupled measures. That is weak evidence, and we do not call it new.
