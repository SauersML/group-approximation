---
rg: 2
id: every-homogeneous-network-shuffles-a-deck-abruptly
kind: claim
root: true
title: "On every large network that looks the same from each place, a full deck shuffled by random swaps along the links mixes abruptly, at a time that is read off from the walk of one card"
---

**OPEN, as far as we know.** The title is a statement that we propose; nobody has proved or refuted it, as far as we know. It is our precise version of a question behind Question 6 in Chapter 26 of D. Levin and Y. Peres with E. Wilmer, *Markov Chains and Mixing Times* (second edition 2017), which asks for cutoff for three single shuffles that are known to mix in the right order of time. What is wanted is a principle that gives cutoff for a whole class of shuffles at once.

**In plain words.** Each place of a network carries a card. Random pairs of linked places exchange their cards. If the cards moved independently of each other, there would be a sharp moment at which all `N` of them together become random, and one could compute it from the walk of one card. The cards are not independent, since two can never share a place. The statement says that this does not matter: the deck has the same sharp moment.

## Statement

Let `P` be a symmetric stochastic matrix on `N` places whose symmetries act transitively on the places. The cards at `i` and `j` change places at rate `P(i,j)`. Let `0 < λ_2 <= ... <= λ_N` be the nonzero eigenvalues of `1 - P`, and

    S(t) = N (exp(-2 λ_2 t) + ... + exp(-2 λ_N t)),      t* = the time with S(t*) = 1.

**Conjecture.** For every sequence of such `P` with `N -> infinity` and every fixed `δ > 0`, the total variation distance of the deck from uniform tends to 1 at time `(1 - δ) t*` and to 0 at time `(1 + δ) t*`.

`S(t)` bounds the chi-squared distance of `N` independent cards from uniform (it is at most `exp(S) - 1`), and always `t* >= t_rel (log N)/2`. If only few eigenvalues are close to `λ_2`, then `t*` is about `t_rel (log N)/2`. For the complete graph it is about `t_rel log N`.

**Why homogeneous.** If one place hangs on the rest by a single weak link, everybody waits for one ring of that link, and there is no sharp moment. R. Patkó and G. Pete state a conjecture for general graphs in [their paper on dumbbell graphs](https://arxiv.org/abs/1908.09406), 2019.

## What is known

* **The complete graph:** P. Diaconis and M. Shahshahani, 1981. **The cycle:** C. Defant, [Cutoff for the Adjacent Transposition Shuffle on a Cycle](https://arxiv.org/abs/2609.40076), September 2026.
* **Two colours instead of `N` cards:** J. Hermon, G. Kozma and J. Salez, [Universality of cutoff for the Exclusion Process](https://arxiv.org/abs/2609.31187), September 2026, for transitive graphs of bounded degree and polynomial diameter, among others. They write that their methods do not cover expanders or the hypercube.
* **Order of the mixing time.** R. Oliveira conjectured that `C t_rel log N` is enough on every weighted graph. Haoran Zhu, *Random walks versus the interchange process*, November 2026, announces a proof, in the stronger form conjectured by J. Hermon and J. Salez: the energy of every deck function on the graph is at least a constant times the spectral gap of one card times its energy on the complete graph with rates `1/N`. We know this paper only from its abstract in a listing on ResearchGate and could not open the text. Before it, G. Alon, [Spectral comparison on Specht modules and mixing of the interchange process](https://arxiv.org/abs/2610.22151), October 2026, had `C t_rel (log N)²`, and J. Hermon and J. Salez, [The interchange process on high-dimensional products](https://arxiv.org/abs/1905.02146), 2021, had the hypercube.
* **So the right order is known here.** For homogeneous networks `t*` is at least `t_rel (log N)/2`, so with Zhu's theorem the mixing time is always between `t_rel (log N)/2` and `C t_rel log N`, up to lower-order terms. What is missing is the sharp constant.

## What is open

* The upper half for expanders and for the hypercube, already for two colours.

## Attempts

**Revealing the paths of the other cards.** Given the whole paths of the other cards, one card walks on the places they leave free. This walk is slower by the factor (free places)/N, so the last cards seem to need far too long. The loss is real for this way of counting: it forgets that the paths of the others are also random.

**Comparison with a dense network.** For tori and other networks of fixed dimension one can replace the rates by the heat kernel at a small multiple of `t_rel`; it is spread out over all places, and the comparison of Hermon, Kozma and Salez loses almost nothing. *Where it broke:* on expanders and on the hypercube the heat kernel is spread out only after a time much longer than `t_rel`, and then the comparison loses a factor that grows with `N`.
