---
rg: 2
id: weakly-integral-is-weakly-group-theoretical
kind: claim
root: true
title: "Every weakly integral fusion category is weakly group-theoretical"
---

**OPEN, as far as we could find.** P. Etingof, D. Nikshych and V. Ostrik ask it as Question 2 in *Weakly group-theoretical and solvable fusion categories* (2008), https://arxiv.org/abs/0809.3031: "Does there exist a weakly integral fusion category which is not weakly group-theoretical?" The title of this page is the answer "no". This page records the question and a literature check of 16 December 2026. It contains no mathematics of ours.

## In plain words

A fusion category describes a finite world of particles that can fuse. Every such world has a size, a number that need not be a whole number. The worlds that are built from finite groups, step by step, have whole numbers as sizes. Is the converse true: if the size is a whole number, does the world come from finite groups?

## Precise statement

A fusion category over the complex numbers is *weakly integral* if its Frobenius-Perron dimension is a whole number. It is *nilpotent* if it can be reached from the category of vector spaces by finitely many extensions by finite groups. It is *weakly group-theoretical* if it is Morita equivalent to a nilpotent one. **Conjecture.** *Weakly integral implies weakly group-theoretical.*

## What is known

- **Small sizes:** no counterexample of dimension below 120, and none of dimension below 1800 among the braided ones (J. Dong, *Classification of certain weakly integral fusion categories*, https://arxiv.org/abs/2103.04553, abstract). Etingof, Nikshych and Ostrik had the bound 84.
- **Two prime factors:** a category of dimension `p^a q^b`, with primes `p` and `q`, is solvable, so it is weakly group-theoretical. This is the counterpart of Burnside's theorem, in the paper of Etingof, Nikshych and Ostrik. The exact statement is recalled and was not looked up.
- **A way to a counterexample:** in a weakly group-theoretical category the dimension of each simple object divides the dimension of the category, in the sense of their Theorem 1.5. A weakly integral category without this property would settle the question.
- **Small particles:** a braided weakly integral category whose simple objects have dimension at most 2 is solvable (https://arxiv.org/abs/1205.2394).
- **Simple integral modular categories:** one that is not pointed would be a counterexample. A search by computer found none of rank below 12 (https://arxiv.org/abs/2102.01663).

*How this was checked:* two web searches on 16 December 2026, read in excerpts, and one abstract. They found neither a proof nor a counterexample. None of the papers was read in full, so what is said about them here should be compared with the papers before anybody builds on it.

A neighbouring question about the same objects: `every-fusion-category-is-pivotal`.

## Attempts

- None. Nobody here has worked on it.
