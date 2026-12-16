---
rg: 2
id: wise-and-wiegold-direct-power-predictions-clash-proof
kind: route
title: The generator numbers of direct powers never decrease, so they are eventually constant or tend to infinity
target: wise-and-wiegold-direct-power-predictions-clash
requires:
  - hyperbolic-group-without-finite-quotients
---

`G^n` is a quotient of `G^{n+1}`, so `d(G^n) <= d(G^{n+1})`. A sequence of
integers that never decreases is either eventually constant or tends to infinity,
and not both.

**Groups with a finite quotient.** Let `G` be finitely generated with a finite
quotient `Q ≠ 1`. Suppose `G^n` has `k` generators. Then so has `Q^n`. Read the
generators coordinate by coordinate: they give `n` tuples in `Q^k`. If
`n > |Q|^k`, two of these tuples are equal, at coordinates `i ≠ j`. The
projection of `Q^n` to the coordinates `i, j` then lies in the diagonal of
`Q × Q`, but it is onto, a contradiction. So `n <= |Q|^k`, and `d(G^n) → ∞`. This
argument is indicated in Bestvina's list.

**Part 2.** By the last paragraph, Wise's conjecture holds for every nontrivial
hyperbolic group that has a nontrivial finite quotient. So it holds for all
nontrivial hyperbolic groups if and only if `d(H^n) → ∞` for every nontrivial
hyperbolic `H` without nontrivial finite quotients. By the first paragraph this
says that `d(H^n)` is not eventually constant for any such `H`, that is, each such
`H` is a counterexample to the statement of Stewart and Wiegold.

**Part 1.** By `hyperbolic-group-without-finite-quotients` there is at least one
such `H`. If Wise's conjecture is true, then `H` refutes the statement of Stewart
and Wiegold by part 2. ∎
