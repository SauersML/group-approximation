---
rg: 2
id: whole-decks-on-roomy-networks-mix-abruptly
kind: claim
title: "A full deck of N cards on a torus or grid of any fixed dimension, or on any large transitive network of bounded degree and polynomial diameter, shuffled by swaps of random neighbours, has cutoff at half the one-card relaxation time times log N"
---

**In plain words.** Put a different card on every place of a network. Again and again a random pair of neighbours changes places. How long until the order of the whole deck is random? We show: on every network that looks like a space of some fixed dimension, the deck is still clearly out of order until one certain moment, and as good as perfectly mixed directly after it. The moment can be computed from the walk of a single card. No knowledge about the other `N - 1` cards is needed.

## Statement

Let `P` be an irreducible symmetric stochastic matrix on `N` places. For each pair `i < j` the cards at `i` and `j` change places at rate `P(i,j)`, independently (the *interchange process*). A single card then does the walk with generator `P - 1`. Let `0 < λ_2 <= ... <= λ_N` be the nonzero eigenvalues of `1 - P`, let `t_rel = 1/λ_2` and `P_t = exp(t(P - 1))`. Consider a sequence of such `P` with `N -> infinity`, and the condition of Hermon, Kozma and Salez:

    (R)   for every u > 0:   limsup  N max_i P_{u t_rel}(i,i)  <  infinity.

**Theorem 1.** Under (R) the law of the whole deck has cutoff at `(1/2) t_rel log N`. For every fixed `0 < δ < 1`:

* at time `(1 + δ)/2 · t_rel log N` the distance from uniform tends to 0, in total variation and even in the chi-squared sense;
* at time `(1 - δ)/2 · t_rel log N` the total variation distance tends to 1.

**Theorem 2 (lower bound for every homogeneous network).** Let `P_t(i,i)` be the same for all `i`, for instance because the network is transitive. Put `S(t) = N (exp(-2 λ_2 t) + ... + exp(-2 λ_N t))`. Then at every time `t` the total variation distance of the deck from uniform is at least `1 - 8/sqrt(S(t)) - 16/S(t)`. No other condition is needed.

**Where (R) holds.** For simple random walk on tori and grids `{1,...,n}^d` with `d` fixed, and for every sequence of finite transitive graphs with bounded degree and diameter at least a fixed power of the number of places (Hermon, Kozma and Salez, Corollary 2). For the torus the time is `d^2 n^2 log n / (4 π^2)`, for the grid `d^2 n^2 log n / π^2`, if each place has total rate 1.

It fails for expanders, for the hypercube and for the complete graph.

## Where the credit goes

* **J. Hermon, G. Kozma, J. Salez**, [Universality of cutoff for the Exclusion Process](https://arxiv.org/abs/2609.31187), September 2026: the same theorem for cards that carry only two colours. Condition (R), the comparison `L_{P_t} <= t L_P` and the plan to treat low and high representations differently are theirs. Our proof starts from theirs. Going from two colours to `N` different cards is what is added here.
* **P. Caputo, T. Liggett, T. Richthammer**, [Proof of Aldous' spectral gap conjecture](https://arxiv.org/abs/0906.1238), 2010: the octopus inequality.
* **G. Alon**, [Spectral comparison on Specht modules and mixing of the interchange process](https://arxiv.org/abs/2610.22151), October 2026: the energy bound of step 2 of the proof is Lemma 5.3 there.
* **Y. Shmalo** (December 2026, see `three-card-shuffles-of-the-mixing-book-have-cutoff`): counting each layer with functions of `k` places that have mean zero in each place.
* **Known cases:** the segment by H. Lacoin (2016) and the cycle by C. Defant (September 2026). J. P. Chen and R. Marinho announced tori, grids, hypercubes and more, also for the whole deck, in [Cutoffs for exclusion and interchange processes on finite graphs](https://arxiv.org/abs/2010.16227), 2020; the authors' own comment on arXiv says that the proof has a gap.

Apart from this announcement we found no earlier proof for the whole deck in dimension two or more.

**Status (17 December 2026).** The proof is in `whole-decks-on-roomy-networks-mix-abruptly-proof`. It was written by an AI agent and read line by line by a second one, who found it correct. No human expert has looked at it. A further independent reader is advisable, and a search of arXiv has not been made yet.

## What is new in the method

A bound for the energy of a deck function by the shape of its representation, which does not see the network at all. Let `Q` be a symmetric stochastic matrix with nonnegative eigenvalues and `L_Q` the generator of its interchange process. On the irreducible representation of a shape whose rows below row `R` have length at most `q` and contain `m` boxes together,

    L_Q  >=  m/2 - (1/2 + q) trace(Q).

So as soon as one card is spread out (small trace), all functions that really depend on many different cards cost as much energy as they possibly can.
