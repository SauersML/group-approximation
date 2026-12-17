---
rg: 2
id: strong-ratio-limit-property-can-fail
kind: claim
title: "Walk at random on a group for a long time: the odds between two places need not settle. There is a finitely generated group with a symmetric finitely supported lazy random walk for which the strong ratio limit property fails"
artifacts:
  - research/artifacts/ratio-limits/check_identities.py
---

**In one sentence.** Take `n` random steps on a group and compare the chance to stand at `x` with the chance to be back at the start; there is a group, and a symmetric walk with finitely many kinds of steps, for which this ratio swings between nearly 0 and nearly 1 for ever.

![Above: a walker at home between two gardens, behind door A and door B. Below: the chance that door A was used, given that the walker is home at time n, goes up and down as n grows](artifacts/ratio-limits/two-doors.svg)

**The question.** Let `mu` be a probability measure on a countable group `G` whose finite support generates `G` as a semigroup, and let `p_n(x)` be the probability that the walk with step law `mu`, started at the identity `e`, is at `x` after `n` steps. The walk has the *strong ratio limit property* (SRLP) if `p_n(x)/p_n(e)` converges for every `x`. It must be aperiodic for this. Is that enough? This is printed as unknown in

- A. Dor-On, *Toeplitz quotient C\*-algebras and ratio limits for random walks*, Doc. Math. 26 (2021), [arXiv:2104.11565v2](https://arxiv.org/abs/2104.11565v2), introduction: "In general, it is unknown whether or not aperiodic random walks automatically satisfy SRLP."
- A. Dor-On, M. Dussaule and I. Gekhtman, *Ratio-limit boundaries for random walks on relatively hyperbolic groups*, [arXiv:2303.10769](https://arxiv.org/abs/2303.10769), remark after the definition of the ratio-limit kernel in Section 2: "It is still unknown to us whether the limits always exist as m -> infinity, and whether the definition of ratio-limit boundary is independent of the choice of non-principle ultrafilter."
- A. Dor-On, I. Gekhtman and P. Prudnikov, *Space-time boundaries for random walks and their application to operator algebras*, [arXiv:2603.05967](https://arxiv.org/abs/2603.05967) (March 2026), before the definition of SRLP: "In general, we do not know if this limit exists".

**Theorem.** For every `delta` with `0 < delta < 1/2` there are a finitely generated group `G`, a symmetric probability measure `mu` on `G` with finite support that generates `G`, with `mu(e) > 0`, and an element `a` of finite order in `G`, such that the limit points of the sequence `p_n(a)/p_n(e)` form a closed interval that contains `[delta, 1 - delta]`.

So the answer is no, even for symmetric lazy walks with finite support. The first question of the second quotation is answered; the second one, about the boundary, is not. What follows at once is only that the ratio-limit *kernel* depends on the ultrafilter for this walk.

**Checked in Lean: the property can fail.** The answer to the printed question has a second, shorter proof, and that one is checked in Lean 4 with Mathlib, with nothing assumed: there are a group and a symmetric, lazy, aperiodic step law with finite support for which some `p_n(x)/p_n(e)` has no limit (`RatioLimit.exists_not_strongRatioLimitProperty`; in the form of the question, `RatioLimit.not_forall_aperiodic_strongRatioLimitProperty`). Lean has also checked a quantitative form: for one element `x` and some `a > 0` the quotient `p_n(x)/p_n(e)` is less than `a` for infinitely many `n` and greater than `2a` for infinitely many `n` (`RatioLimit.exists_swinging_quotient`). The theorem above says more, namely that the limit points fill an interval that can be chosen as near to `[0,1]` as one likes. That part is not checked in Lean. The shorter proof is Section 8 of the [proof page](strong-ratio-limit-property-can-fail-proof.md). The statements are at the end of [Main.lean](../GroupApproximation/RandomWalk/RatioLimit/Main.lean), and the definitions are in [Defs.lean](../GroupApproximation/RandomWalk/RatioLimit/Defs.lean).

**Which ratio fails, and which does not.** What fails is the ratio of two different places at the same time, `p_n(a)/p_n(e)`. The ratio of one place at two consecutive times, `p_{n+1}(x)/p_n(x)`, does not fail: for every irreducible aperiodic walk on a group it tends to the spectral radius (Gerl 1978; Woess, [arXiv:2209.00319v2](https://arxiv.org/abs/2209.00319v2), Theorem 1), in our example too.

**Nearest earlier work.** Outside of random walks on groups such a failure was known.

- F. J. Dyson, in K. L. Chung's book on Markov chains (1960, Part I, Section 10): an aperiodic recurrent Markov chain, not reversible. We know it only from Kozma's paper.
- G. Kozma, *A graph counterexample to Davies' conjecture*, Rev. Mat. Iberoam. 30 (2014), 1-12, [arXiv:1111.4593](https://arxiv.org/abs/1111.4593): a connected graph with bounded weights and two vertices `x, y` for which `p(x,x;t)/p(y,y;t)` does not converge. Two halves, joined by one edge, take turns for ever in being the better place for a return. So this idea is his. On a group his ratio is always 1.
- B. Li, [arXiv:2611.39394](https://arxiv.org/abs/2611.39394) (November 2026): the same failure for the heat kernel of a complete surface with two ends.
- P. Wu and Q. Peng, *Oscillating convolution ratios on a torsion-free group*, [doi:10.5281/zenodo.24746416](https://doi.org/10.5281/zenodo.24746416) (2 December 2026): on a finitely generated torsion-free solvable group, powers of an element `b* b` of the real group algebra whose normalized coefficient at a central element has every point of `[-1,1]` as a limit point. Two lazy walks overtake each other for ever, as here. Their element has negative coefficients, so it is not the step law of a random walk. It could not be one: their group is amenable, and there symmetric aperiodic walks have the property (Avez).

New here, as far as we can see, is a *random walk on a group*: symmetric, lazy and with finite support.

**Where the property was known.** Symmetric walks on amenable groups (Avez 1973; the limit is 1), aperiodic walks on finitely generated amenable groups without symmetry (Dougall and Sharp, [arXiv:2309.01766](https://arxiv.org/abs/2309.01766)), walks on nilpotent groups (Margulis 1966), symmetric walks on hyperbolic groups (Gouezel 2014), large classes of walks on relatively hyperbolic groups (named in arXiv:2303.10769), and all cases with a local limit theorem. For every aperiodic irreducible walk `p_{n+1}(x)/p_n(x)` converges to the spectral radius (Gerl 1978, see Woess, [arXiv:2209.00319](https://arxiv.org/abs/2209.00319), Theorem 1). So the walk can change its mind about `a` only slowly. That is why the limit points fill an interval. The theorem also shows that such a walk has no local limit theorem of the usual form `p_n(x) ~ b(x) rho^n n^-c`.

**Why it is true.** `G` is a free product `A * B`. The walker at home has two doors, one into `A` and one into `B`. The element `a` is chosen such that `p_n(a)/p_n(e)` is exactly the chance that door `A` was used at home, given that the walker is home at time `n`. Being home after a very long time is a rare event. It happens in the cheapest way, and here the cheapest way is one long excursion behind one door, while next to nothing happens behind the other. Which door is cheaper depends on one number for each factor and on how often each factor is chosen. Now change the group `B` far away from its identity, so far that the first million steps notice nothing, and so that long excursions into `B` become a little cheaper. Then door `B` wins in the long run. Then change `A`, still farther away, so that door `A` wins again, and so on. The changes get smaller and farther, and in the limit there is one group with one walk that never decides.

**The groups.** Both factors have the form `E x Z^5 x Z/m`. The group `E` has two generators and sits in a product of wreath products: for `k = 1, 2, ...` think of a row of lamps at the whole numbers whose switches are such that a switch acts on its own lamp and on the lamp `k` places further on. Two switches quarrel only if they are exactly `k` places apart. A quarrel in a free group makes returning harder. A quarrel in a solvable group that looks like the free group in a large ball costs nothing in the long run. For each `k` one can choose between the two, and this choice is the change far away. `Z^5` makes the walk behind each door run away fast enough, and `Z/m` contains `a` (a large `m` also makes short visits rare).

**What is used from the literature.** Only standard facts: Kesten's theorem on amenable normal subgroups (the half that needs an argument is proved on the page), amenability of solvable groups, and return probabilities on `Z^5`. The measuring device, a weight that lets a little mass escape to infinity, is an old idea of Rudin (1973).

**Status.** Written here on 16 December 2026 with AI assistance. One fresh AI agent, who had no part in it, derived every step again, tested the main steps with programs of its own, and found the proof correct; its small corrections of wording are made ([report](../research-reviews/strong-ratio-limit-property-can-fail-proof.md)). No human expert has read it. Sections 7 and 8 of the proof page were added after this report; Section 8 is the shorter proof whose result is checked in Lean. Searched on that day: the web for "strong ratio limit property", "ratio limit" with random walks on groups, and later papers that cite the three sources; and this graph. A second AI agent searched again for earlier answers and named most of the neighbours above. We found no earlier answer for groups.

**About the picture.** The curve is computed with the exact formula for free products, but the return probabilities of the two factors that were put into it are invented (`artifacts/ratio-limits/toy.py`). It shows the mechanism, not the group of the theorem.

**What stays open.**

1. The weights of the two factors are real numbers that come out of the construction. Is there an example where all steps are equally likely, that is, a lazy simple random walk on a Cayley graph?
2. Does the ratio-limit *boundary* depend on the ultrafilter (second question in the second quotation)?
3. Which groups have the property for all symmetric aperiodic walks with finite support? Amenable and hyperbolic groups do. Do direct products of two free groups?

## Attempts

- *Equal weights* (open question 1), not done. With `alpha = 1/2` fixed, the changes far away must bring the two numbers `theta_A` and `theta_B` to the same limit and let them overtake each other infinitely often. A greedy choice does this if every single change is smaller than the sum of all later ones. We have upper bounds for the changes (step 4 of Lemma 4) but no lower bounds of the same size, and this is where it stops. Lower bounds in Kesten's theorem for these groups would revive it.
- *Amenable factors only*, given up. Then `theta` is the expected number of visits. To let the winner change, a change far away would have to add a fixed amount to it. For `Z^d` it cannot: groups close to `Z^d` are quotients of it, and the added amount is either tiny or infinite. For other amenable groups we did not find a way either. This is why the factors here are not amenable: there a change far away can move the spectral radius by a small amount that does not depend on how far away it is.
- *A central element of order two* in place of `a`, given up without a proof. A rough argument says that its ratio always tends to 1.
