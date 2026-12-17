---
rg: 2
id: growth-is-the-price-of-moving-everything-to-infinity
kind: claim
title: "In a free measure-preserving action of an infinite group of growth degree d, everything can be moved to infinity with traffic in L^p exactly if p < 1 - 1/d"
distinct_from:
  spectral-gap-iff-mean-zero-functions-are-differences: "That is about bounded traffic and functions with integral zero, and it detects a spectral gap; this is about traffic without a first moment and functions with any integral, and it detects the growth of the group."
---

**Where this comes from.** In 2007 B. Tsirelson (https://arxiv.org/abs/0709.1270), after an idea of B. Weiss (1997), constructed a stationary random vector field on the edges of `Z^2` whose divergence is 1 everywhere, and saw that this is impossible on `Z`. His field has finite moments of all orders `p < 1/2`. His Question 1 reads: "Is the condition `E sqrt(|v_y|) < ∞` compatible with `div v = 1`?" Here `v_y` is the value of the field on an edge `y`. (He restricts himself to integer values there; the answer below holds for all real values.) This page answers the question (no, if it is asked for all edges `y`), and finds the critical exponent for every infinite finitely generated group: it is `1 - 1/d`, where `d` is the growth degree.

**Setting.** Let `Γ` be an infinite group with a finite generating set `S` that does not contain 1, acting on a standard probability space `(X, μ)` and preserving `μ`. Write `(s.h)(x) = h(s^-1 x)`. Read `h_s(x)` as the amount of goods that goes from `x` to `sx`. Then

```text
sum over s in S of ( h_s - s.h_s )  =  f                                        (1)
```

says that at every point `x` exactly `f(x)` more goes out than comes in. For `f = 1` every point sends one new unit on its way, and nothing ever stays anywhere: everything is moved to infinity.

Let `V(r)` be the number of elements of `Γ` of length at most `r`. If `Γ` is virtually nilpotent, `V(r)` lies between two multiples of `r^d` for a whole number `d >= 1`, the *growth degree*. In all other cases `V` grows faster than every polynomial, and we put `d = ∞` and `1/d = 0`.

**Theorem.**

1. **The lower bound.** Let `h_s` be measurable functions that solve (1) for `f = 1`. Then `∫ |h_s|^p dμ` is infinite for some `s`, for `p = 1 - 1/d` and so for all larger `p`. If `d = 1`, there are no such functions at all. The action need not be free.
2. **The upper bound.** Let the action be free and `0 < p < 1 - 1/d`. Then for every integrable `f` there are `h_s` in `L^p(X, μ)` that solve (1). If `f` has integer values, so have the `h_s`. One solution serves all these `p` at once.

So the growth degree can be read off from one single free action, whichever it is: `1 - 1/d` is the critical exponent for moving everything to infinity.

**In plain words.** If each place on a map sends out one parcel for ever, the traffic on some roads must be enormous. How enormous depends only on how much room there is. On a line it is impossible. In the plane the square root of the traffic has no finite mean, whatever one does, but every smaller power can have one. The more room, the closer one gets to a finite mean, and one never reaches it.

**Consequences.**

- *Tsirelson's question.* The answer is no, if the condition is asked for all edges, as in his Lemmas 1 and 2: `E sqrt(|v_y|)` is infinite for the edges in at least one of the two directions. One cannot say in advance for which: by `stationary-fields-with-divergence-one-by-direction` the exponents `p` and `q` for the two directions are possible exactly if `p + q < 1`, so one direction can have a finite moment of order 0.9 if the other one pays for it.
- *Forests.* Let `d >= 2`. Take a random spanning forest of a Cayley graph of `Γ` whose law is invariant, in which every vertex has one parent and finitely many descendants. Let `D` be the number of descendants of a vertex, itself included. Then `D^(1 - 1/d)` has no finite mean. (Let each vertex send `D` units to its parent.) For `d = 1` there is no such forest. In `Z^d`, `d >= 2`, some forest of this kind has `D` in `L^p` for all `p < 1 - 1/d`, by `stationary-fields-with-divergence-one-by-direction`.
- *No obstruction below the critical exponent.* In `L^1` the integral of `f` is an obstruction to (1). For free actions, integrable `f` and `h_s` in `L^p`, `p < 1 - 1/d`, there is none.

**What was known.**

- B. Tsirelson, https://arxiv.org/abs/0709.1270: for `Z^2` there is a solution with tail `P(|h| > C) = O(C^(-1/2))`, so in `L^p` for all `p < 1/2`, and for `Z` there is none. He credits the idea to B. Weiss, *Measurable entire functions* (1997). So part 2 for `f = 1` and one action of `Z^2`, and part 1 for `Z`, are his, and his field already follows a forest.
- M. Bramson, O. Zeitouni and M. Zerner, *Shortest spanning trees and a counterexample for random walks in random environments*, Ann. Probab. 34 (2006), 821-856, https://arxiv.org/abs/math/0501533. Their Theorem 2: for every `d >= 2` there is a stationary directed forest on `Z^d` in which the height `h` of the tree of descendants of a vertex satisfies `P(h >= n) = O(n^(-(d-1)))`. A vertex has at most a constant times `(h+1)^d` descendants. So their number is in `L^p` for all `p < 1 - 1/d`, and this gives part 2 for `f = 1` and one action of `Z^d`. Their Theorem 1 says that for no stationary forest on `Z^d` the tail of `h` is of smaller order. We learned of this paper after the first version of this page.
- C. Conley, D. Gaboriau, A. Marks and R. Tucker-Drob, https://arxiv.org/abs/2104.07431, and Á. Timár, https://arxiv.org/abs/1805.10690, show when one-ended spanning forests exist: for a measure-preserving graph with infinite components, locally finite, exactly if it is nowhere two-ended (the first paper). So the existence of a solution of (1) for `f = 1` is theirs for every free action with `d >= 2`, without a bound on the size.
- J. van den Berg, M. Hilário and A. Holroyd, https://arxiv.org/abs/1008.2426: in an invariant one-ended forest on `Z^d` the mean number of descendants is infinite.
- A. Holroyd and Y. Peres, https://arxiv.org/abs/math/0306402 and https://arxiv.org/abs/math/0211455 (seen in excerpts): invariant allocations and trees for point processes. The bounds there that we saw are for the distance that the goods travel, not for the traffic on an edge.
- P. Nowak and J. Špakula, https://arxiv.org/abs/0809.3286, study such flows on one graph, without invariance, with a bound that may grow with the distance from a base point. There linear growth is always enough, and for infinite polycyclic groups it is needed (their Corollary 5.5), so that version does not see `d`.
- A bounded flow to infinity on a Cayley graph, without invariance, exists exactly if the group is not amenable. Later papers credit this to J. Block and S. Weinberger, J. Amer. Math. Soc. 5 (1992); see also V. Guba, https://arxiv.org/abs/2112.09812.

We found no earlier answer to Tsirelson's question, and the theorem for other groups nowhere, in searches by three AI agents on 2026-12-16 (web searches, and papers that cite Tsirelson, some of them only in part). MathSciNet, zbMATH, Google Scholar and MathOverflow were not searched, and we did not see the paper of Weiss. This is not a claim of priority. The answer to the question is short.

**What stays open.** Is there, for every group with `d >= 2`, an invariant one-ended spanning forest with `D` in `L^p` for all `p < 1 - 1/d`? For `Z^d` yes, as said above; the flows of part 2 need not follow a forest. And what does it cost to move cycles of higher dimension to infinity?

**Lean.** Part 1 is proved in Lean, with the three usual axioms and nothing else assumed: for stationary flows and for actions that preserve a probability measure (`GroupApproximation/StationaryFlow/`). The Lean theorem starts from the bound `|B(n)| <= C n^d`. That a virtually nilpotent group satisfies it is not proved there, except for `Z^2`. So the answer to Tsirelson's question, no if it is asked for all edges, is complete in Lean. Part 2 is not in Lean.

**Status.** Proved in `growth-is-the-price-of-moving-everything-to-infinity-proof`. An AI reader redid both parts by hand and found no gap. No human expert has read it.
