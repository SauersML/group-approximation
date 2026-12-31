# A full deck of cards on the hypercube mixes abruptly

Put a different card on every corner of a cube with very many dimensions. Each edge exchanges the two cards at its ends at random moments, once per unit of time on average. The order of the whole deck is clearly not random until one certain moment, and as good as perfectly random directly after it. For the `n`-dimensional cube the moment is `(log 2) n/4`.

J. Hermon and J. Salez, [The interchange process on high-dimensional products](https://arxiv.org/abs/1905.02146) (Ann. Appl. Probab., 2021), proved that on products of `n` graphs with a fixed number of places the mixing time is of order `n`, which settled a conjecture of D. Wilson. In Remark 1, about the Hamming graphs, the hypercube included, they write:

> Improving this to a true cutoff (i.e. C_ℓ = c_ℓ) remains a fascinating open problem.

## The theorems

All distances are total variation distances from a uniformly random order. *Cutoff at time `t_n`* means: for every `0 < δ < 1` the distance tends to 1 at time `(1-δ) t_n` and to 0 at time `(1+δ) t_n`.

* **Hamming graphs** (`cutoff_hamming`). The deck on the words of length `n` over `q ≥ 2` letters, each edge ringing at rate 1, has cutoff at `n log q / (2q)`.
* **Hypercube** (`cutoff_hypercube`). Cutoff at `n log 2 / 4`.
* **Products** (`cutoff_products`). Fix `ℓ`. For each `n` take any `n` connected networks with between 2 and `ℓ` places each and any symmetric rates. The deck on their product has cutoff, from every start, at half the relaxation time of one card times the logarithm of the number of cards.
* **Gap of a product** (`spectralGap_productRates`). The spectral gap of one card on a product is the smallest gap of the factors.

## The idea

Split the `n` factors into two halves. The places become a table whose rows and columns are smaller products. A permutation that keeps every row and also every column is the identity. With the Golden-Thompson inequality this bounds the chance that the whole deck is back in its first order by the same chances for the small products. The loss is small compared with the number of orders.

## Credit

* **P. Caputo, T. M. Liggett, T. Richthammer**, [Proof of Aldous' spectral gap conjecture](https://arxiv.org/abs/0906.1238), 2010: the octopus inequality. Its Lean proof is adapted from the repository google-deepmind/formal-papers.
* **J. Hermon, G. Kozma, J. Salez**, [Universality of cutoff for the Exclusion Process](https://arxiv.org/abs/2609.31187), 2026: the comparison with the heat kernel, and the plan to treat low and high layers differently.
* **D. B. Wilson**, [arXiv:math/0102193](https://arxiv.org/abs/math/0102193), 2004: the method of the lower bound, and the sharp lower bound for the cube.
* **S. Golden** and **C. J. Thompson**, 1965: the trace inequality.
* **G. Alon**, [arXiv:2610.22151](https://arxiv.org/abs/2610.22151), 2026: an energy bound for a layer, used in the written proof for the cube.
* Lean 4 and Mathlib, with the work of all their contributors.

## Nearest other work

Haoran Zhu, [The interchange process versus independent random walks](https://haoran-horace-zhu.github.io/assets/pdf/zhu-interchange-process-versus-independent-random-walks.pdf), 2026, has cutoff in the `L^p` distances, `1 < p < ∞`, for every sequence of networks, at a time known up to a constant factor. J. P. Chen and R. Marinho announced cutoff for the full deck on the hypercube in [arXiv:2010.16227](https://arxiv.org/abs/2010.16227), 2020; the paper is withdrawn, with the comment "There is a gap in the proof in Section 5 of the paper". A talk by J. Hermon, announced for autumn 2026, may contain a theorem of this kind; we know only search excerpts of its abstract. We make no claim that the theorems are new.

## What is not covered

* The written proof also bounds the chi-squared distance. That is **not** stated as a theorem in Lean.
* That the distance does not increase with time, which covers times `(1+δ) t_n` with `δ ≥ 1`, is not stated as a theorem.
* The number of places of a factor is bounded. Networks that are not products are not covered.

AI agents, directed by Sauers, found and formalized the argument and wrote this text. The AI systems used are not named here. No human expert has checked this work.

Released under the Apache License 2.0.
