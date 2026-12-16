---
rg: 2
id: some-properly-infinite-algebra-is-not-k1-injective
kind: claim
title: "The free product of two copies of the Cuntz algebra O_infinity is properly infinite, but its unitary group is not connected although K_1 is zero"
---

**ESTABLISHED (2026-12-16)** by `not-k1-injective-via-ravnanger-rordam-toyota`.

A unital C\*-algebra is *properly infinite* if its unit is equivalent to two orthogonal parts of itself. It is
*K_1-injective* if every unitary with trivial class in `K_1` can be joined to 1 by a path of unitaries. The full unital free
product `O_∞ * O_∞` is properly infinite and not `K_1`-injective. Its `K_1` is zero, so its unitary group is not connected. There
is also a nuclear example.

**What it means for other questions** (all from the paper).

- There is a C\*-algebra over the interval `[0, 1]` such that every fibre is properly infinite but the algebra is not.
- A pull-back of two properly infinite C\*-algebras need not be properly infinite.

**What it changes for us.** `stw99-problem-lxi-properly-infinite-k1-injective` is refuted, and so is
`properly-infinite-unstable-length-uniformly-bounded`, which is equivalent to it. We had split the problem in two ways into
two halves. In each case at least one half is false, and we do not know which:

- `o2-free-circle-halving-homotopy` and `toeplitz-defect-ideal-unitization-k1-injective`;
- `prime-quotient-minimal-k1-trivial-unitaries-are-null` and `properly-infinite-unitary-loops-detected-by-k1-suspension`.

**An open question.** Is `O_2 * O_2` `K_1`-injective? By `trivial-unit-class-lxi-iff-universal-halving-homotopy` this is the
first of these halves.
