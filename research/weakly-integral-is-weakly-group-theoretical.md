---
rg: 2
id: weakly-integral-is-weakly-group-theoretical
kind: claim
root: true
title: "Every weakly integral fusion category is weakly group-theoretical"
---

**OPEN, as far as we could find.** This is the positive answer to Question 2 in Section 11 of P. Etingof, D. Nikshych and V. Ostrik, *Weakly group-theoretical and solvable fusion categories*, Advances in Mathematics 226 (2011), 176–205, https://arxiv.org/abs/0809.3031. They ask it the other way round: does there exist a weakly integral fusion category which is not weakly group-theoretical? This page only records the question and two literature checks, of 16 and 17 December 2026. It contains no mathematics of ours.

## In plain words

A fusion category is a finite quantum symmetry, and it has a total size. If that size is a whole number, is the symmetry always built from ordinary finite groups in a controlled way? Or is there one that groups cannot make?

## Precise statement

All categories are over the complex numbers, and dimension means Frobenius–Perron dimension. A fusion category is *weakly integral* if its dimension is an integer. It is *weakly group-theoretical* if it is categorically Morita equivalent to a nilpotent fusion category.

**Question.** *Is every weakly integral fusion category weakly group-theoretical?*

## What is known

- **Two primes.** Etingof, Nikshych and Ostrik prove in the same paper that every fusion category of dimension `p^a q^b`, with `p` and `q` prime, is solvable, and so weakly group-theoretical. This carries Burnside's theorem over from groups.
- **An equivalent form for simple categories.** A simple integral fusion category that is not weakly group-theoretical exists if and only if a non-pointed simple integral modular category exists. The overview below cites this as Theorem 5.8 of Z. Liu, S. Palcoux and Y. Ren, *Interpolated family of non-group-like simple integral fusion rings of Lie type*, https://arxiv.org/abs/2102.01663.
- **Older bounds.** J. Dong, *Classification of certain weakly integral fusion categories*, Chinese Annals of Mathematics B 47 (2026), 555–572, https://doi.org/10.1007/s11401-026-0019-6: according to the search excerpts, the answer is yes for weakly integral braided categories of dimension below 1800.

- **All weakly integral categories of small dimension.** By the abstract of the same paper of Dong (https://arxiv.org/abs/2103.04553), every weakly integral fusion category of dimension below 120 is solvable or group-theoretical. Etingof, Nikshych and Ostrik had the bound 84.
- **Small simple objects.** A braided weakly integral category whose simple objects have dimension at most 2 is solvable (https://arxiv.org/abs/1205.2394, from an excerpt).
- **A way to a counterexample.** In a weakly group-theoretical category the dimensions of the simple objects divide the dimension of the category, in the sense of Theorem 1.5 of Etingof, Nikshych and Ostrik. A weakly integral category without this property would settle the question.

A neighbouring question about the same objects: `every-fusion-category-is-pivotal`.

## Claimed bounds, human verification pending

S. Burciu, J. Dong and S. Palcoux, *Investigating the weakly group-theoretical problem for fusion categories*, overview of 7 December 2026, https://github.com/sebastienpalcoux/WGT-fusion-categories, still lists the question as open. It carries its own warning: "Prepared with GPT-6 Astra; human verification pending." So what follows are claims of that overview, not settled results:

- Every weakly integral fusion category of dimension below 5400 is weakly group-theoretical.
- Every weakly integral braided fusion category of dimension below 5400² = 29,160,000 is weakly group-theoretical.
- A non-pointed simple integral modular category has rank at least 45, and at least 217 if its dimension is odd.

The overview gives no proofs and refers to longer manuscripts in the same repository. We read only the overview.

## Was it settled since? The check of 16 December 2026

We found no proof and no counterexample. That is a weak statement, because the check was short:

- About seven web searches, read in excerpts: for a proof, for a counterexample, for the equivalent form, and by names of people who work on it.
- Two searches by title in OpenAI's public list of 783 preprints, as of that morning: nothing on this question.
- *Not done:* a search by author or abstract on arXiv itself. Apart from the overview, none of the papers above was read in full for this page, so its statements about them should be compared with the papers before anybody builds on them.

## Second check, 17 December 2026

Again no proof and no counterexample. Everything in this section was read as a title, an abstract or a search excerpt only, never as a full paper.

**Newer papers near the question, by their abstracts:**

- **Zhenyu Sun**, *Integral cores, small generators, and finite braid group images*, Zenodo, 13 December 2026, https://doi.org/10.5281/zenodo.25140702. It claims partial results for braided categories. Let `X` be a simple object of a complex braided fusion category and `M = FPdim(X)^2`. Then `X` generates a weakly group-theoretical subcategory if `M` is an integer below 49, or `M = 2^a p` with `p` an odd prime and `a` in {0, 1, 2, 3}, or `M` is square-free with at most three odd prime factors.
- **S. Burciu**, *An Ito-Michler type theorem and the prime class graph of weakly integral braided fusion categories*, https://arxiv.org/abs/2611.04942.
- **E. Li and Y. Ruan**, *Generalized property F for weakly group-theoretical modular fusion categories*, https://arxiv.org/abs/2610.05177. It assumes weak group-theoreticity and does not prove it.
- **M. Alekseyev, W. Bruns, J. Dong and S. Palcoux**, *Classifying integral Grothendieck rings up to rank 5 and beyond*, https://arxiv.org/abs/2507.07023.
- **H. He and Z. Liu**, *Simple Drinfeld Centers from ADE Composites of Fibonacci Categories*, https://arxiv.org/abs/2612.18465. These modular categories are simple but not weakly integral, so they are no counterexample.

**Searched:** three web searches; arXiv by abstract for "weakly group-theoretical" (14 papers); DataCite, which covers arXiv and Zenodo, with six queries for records since June 2025, all authors; OpenAI's public list of 783 preprints by title; the commit list of the repository of Burciu, Dong and Palcoux, whose newest commit was of 7 December 2026.

**Not searched:** hexagonmath.org directly, OpenAlex, MathOverflow, and the papers that cite Etingof, Nikshych and Ostrik one by one.

## Attempts

- 16 December 2026: stopped after the literature check, no road was tried.
- 17 December 2026: a second literature check, see above. No road was tried; not pursued.
