---
rg: 2
id: three-card-shuffles-of-the-mixing-book-have-cutoff
kind: claim
title: "Reported: cyclic-to-random transpositions, random-to-random insertions and the card-cyclic-to-random shuffle all mix abruptly (theorems of Yitzchak Shmalo, December 2026, and of Megan Bernstein and Evita Nestoridi with Eliran Subag)"
---

**In plain words.** Many ways of shuffling cards have a sharp moment: just before it the deck is still clearly out of order, just after it the order is as good as random. This is called cutoff. For three simple shuffles it was known for years that the time to mix is right up to a constant factor, but not whether there is a sharp moment. By now all three have one, and its place is known.

## Whose results these are

Nothing on this page is ours.

* **The question** is asked in D. Levin and Y. Peres with E. Wilmer, *Markov Chains and Mixing Times*, second edition 2017, Chapter 26, Question 6 ([PDF](https://pages.uoregon.edu/dlevin/MARKOV/)). For the first shuffle it goes back to E. Mossel, Y. Peres and A. Sinclair, [Shuffling by semi-random transpositions](https://arxiv.org/abs/math/0404438), 2004.
* **(a) Cyclic-to-random transpositions.** Yitzchak Shmalo, *Cutoff for the cyclic-to-random transposition shuffle*, Zenodo, 9 December 2026, [doi:10.5281/zenodo.24995510](https://doi.org/10.5281/zenodo.24995510), new version 15 December 2026, [doi:10.5281/zenodo.25243751](https://doi.org/10.5281/zenodo.25243751), with [source](https://github.com/yspennstate/cyclic-to-random-transposition-cutoff). Not refereed.
* **(b) Random-to-random insertions.** Upper bound: Megan Bernstein and Evita Nestoridi, [Cutoff for random to random card shuffle](https://arxiv.org/abs/1703.06210), Ann. Probab. 47 (2019), 3303–3320. The matching lower bound is due to Eliran Subag (2013).
* **(c) Card-cyclic-to-random.** Yitzchak Shmalo, *Cutoff for card-cyclic random insertion*, Zenodo, 15 December 2026, [doi:10.5281/zenodo.25242257](https://doi.org/10.5281/zenodo.25242257), with [source](https://github.com/yspennstate/cutoff-for-card-cyclic-random-insertion). Not refereed. The order `n log n` is due to B. Morris, W. Ning and Y. Peres, [Mixing time of the Card-Cyclic-to-Random shuffle](https://arxiv.org/abs/1207.3406), 2014.

## Statements

There are `n` cards; distances are in total variation; times count single moves.

* **(a)** At step `t` the card at place `t mod n` changes places with the card at a uniformly random place. Let `ζ` be the root of `e^z = 1 + z` with the smallest positive imaginary part, `Re ζ = 2.0888...`. Cutoff at `n log n / (2(1 + Re ζ))`, about `0.162 n log n`, with a window of order `n`.
* **(b)** A uniformly random card is taken out and put back at a uniformly random place. Cutoff at `(3/4) n log n - (1/4) n log log n`, with a window of order `n`.
* **(c)** At step `t` the card with label `t mod n` is taken out and put back at a uniformly random place. Cutoff at `n log n / (2 Re ζ)` with the same `ζ`, about `0.239 n log n`. The upper bound has an error of order `n log log n`.

**What decides the time.** In (a) it is the slowest mode of a single card. In (c) it is not: the order of *pairs* of cards forgets the start more slowly than the place of one card. So a general principle for all shuffles cannot look at one card only.

## A tool from (c) that works for every shuffle

The last step of Shmalo's paper is a lemma about any probability law `p` on the orders of a deck. Written for random walks on the symmetric group it says: let `h_ij(t)` be the squared Hellinger distance between the deck after `t` steps and the deck after `t` steps when cards `i` and `j` were exchanged at the start. Then the squared total variation distance from uniform is at most the sum over `i` of the average of `h_ij(t)/2` over `j > i`, up to the factor `(n-i)/(n-i+1)`. In short: **the deck is mixed as soon as a single exchange of two cards at the start is forgotten to an accuracy better than `1/n`.** The rewriting for walks is immediate, because exchanging two labels commutes with the shuffle.

## What we checked

On 16 and 17 December 2026. Of the paper for (c) we read the statement and the proof of the upper bound and found no gap. Of the paper for (a) we read the statement, the outline and the first third. For (b) we read abstracts and search excerpts. Zenodo itself did not answer us; dates and authors are from DataCite, the texts from the author's public repositories.

## What is open

* Whether the window in (c) can be brought down to order `n`; the paper leaves this open.
* A principle that gives cutoff for card shuffles in general.
