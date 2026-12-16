---
rg: 2
id: one-fp-simple-group-contains-every-artin-group-proof
kind: route
title: Artin groups form a listable class with a uniform word problem, so the Boone--Higman theorem gives one host
target: one-fp-simple-group-contains-every-artin-group
requires:
  - every-artin-group-has-solvable-word-problem
  - common-decidable-hosts-iff-uniform-word-problem
  - boone-higman-conjecture
---

The Coxeter matrices on the sets `{1, ..., n}`, `n >= 1`, with labels in `{2, 3, ...} ∪ {∞}` can be listed by a program, and each one gives the standard finite presentation of its Artin group.
By `every-artin-group-has-solvable-word-problem` one algorithm decides, given such a matrix and a word, whether the word is trivial. So the word problem is uniformly solvable on this computably enumerable class of
finite presentations. Part 3 of `common-decidable-hosts-iff-uniform-word-problem`, with `boone-higman-conjecture` as its hypothesis, gives one finitely presented simple group that contains all
these groups, with embeddings that can be computed from the matrix. The Artin group on the empty set is trivial. ∎
