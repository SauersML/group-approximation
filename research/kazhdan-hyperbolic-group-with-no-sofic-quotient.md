---
rg: 2
id: kazhdan-hyperbolic-group-with-no-sofic-quotient
kind: claim
title: "Some nontrivial torsion-free word-hyperbolic group with property (T) has no nontrivial sofic quotient"
distinct_from:
  nonsofic-hyperbolic-group: "that asks for one nonsofic hyperbolic group; here every nontrivial quotient is nonsofic"
  kazhdan-hyperbolic-group-without-finite-quotients: "that excludes finite quotients only; this excludes all sofic quotients"
  hyperbolic-soficity-reduces-to-sofically-trivial-quotients: "that is an equivalence, proved before any example was known; this is the existence statement, with torsion-freeness and property (T)"
---

There is a nontrivial torsion-free word-hyperbolic group `Q` with property (T) such that every homomorphism from `Q` to a sofic group is
trivial. In particular every nontrivial quotient of `Q` is nonsofic, and `Q` has no nontrivial quotient that is finite, amenable or locally
embeddable into finite groups.

**Credit.** Without property (T) this is Corollary B of Sandhu and Thom, arXiv:2610.24836v1, https://arxiv.org/abs/2610.24836. They deduce it
from their Theorem A (`torsion-free-nonsofic-hyperbolic-group`) and a theorem of Kapovich and Wise. The route here uses Olshanskii's
quotient theorem instead, which gives property (T) at no extra cost.

By `hyperbolic-soficity-reduces-to-sofically-trivial-quotients`, a finite presentation of `Q` has positive permutation Cheeger constant, and
`Q` is permutation stable in the strict sense, because its only almost-actions are close to trivial ones.
