---
rg: 2
id: infinite-locally-finite-subgroup-with-a-cheap-table
kind: claim
title: "Some finitely presented group has an infinite locally finite subgroup whose whole multiplication table can be checked with a bounded number of relators, up to commutators of relators"
refuted_by:
  - cheap-tables-have-virtually-cyclic-centralizers
---

**REFUTED** by `cheap-tables-have-virtually-cyclic-centralizers`, Theorem 2.

**Statement.** There are a finite presentation `G = <S | R>`, an infinite locally finite subgroup `H` of `G`, words `s(h)` for the elements `h` of `H`, and a constant `C`, such that for all `g, h` in `H` the word `s(g) s(h) s(gh)^-1` is a product of at most `C` conjugates of relators and their inverses, times a product of commutators of elements of the normal closure of `R`.

**Why it was wanted.** For an `H` without nontrivial finite-dimensional unitary representations it would have given a group that is not MF: see `non-mf-via-a-cheap-multiplication-table`. The refutation does not use this condition on representations.
