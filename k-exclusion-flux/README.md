# The flux of K-exclusion with jumps in one direction (in work)

Library files of an unfinished package for Lean and Mathlib 4.37.0. They are about the totally asymmetric `K`-exclusion process: particles
at the places of the line `ℤ`, at most `K` at a place, that jump one place to the right at rate one if there is room. Its flux `f` is defined
as in T. Seppäläinen, *Second class particles as microscopic characteristics in totally asymmetric nearest-neighbor K-exclusion processes*,
Trans. Amer. Math. Soc. 353 (2001), 4801-4829, [arXiv:math/0009040](https://arxiv.org/abs/math/0009040). That paper left open whether `f`
has corners or line segments for `1 < K < ∞`.

This folder is not a finished package. It has no statement file for comparison yet, and the list of works it builds on comes with the
finished package. Credits stand in the comments of the files, too.

AI agents, directed by Sauers, wrote the proofs and texts; no human expert has checked them. Released under the
[Apache License 2.0](LICENSE).
