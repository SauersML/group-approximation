# An amenable LERF group that is not permutation stable

A finitely generated group is *permutation stable* (P-stable) if permutations that almost satisfy its
relations are close to permutations that satisfy them exactly. It is *LERF* if every finitely
generated subgroup is an intersection of subgroups of finite index. O. Becker, A. Lubotzky and
A. Thom asked whether every amenable LERF group is P-stable. This package contains a Lean proof that
the answer is no, by an explicit group with three generators.

We do not claim that the group is finitely presented. So this does not answer the question of
Arzhantseva and Paunescu printed directly below Question 8.6, about finitely presented amenable
groups, and it says nothing about the Grigorchuk group.

**Status (16 December 2026).** The build is complete: commit 3c6690cff, Lean 4.37.0, run 49864010964 of
the workflow `Palomar package`. Lean accepted every file, and the theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. Lean's kernel then accepted the proofs of all 13 files other than
`Challenge.lean` a second time (Mathlib was not checked again). Later commits changed only text. The
registry's preflight has not been run. No further work on the package is planned.

## The question

O. Becker, A. Lubotzky, A. Thom, *Stability and invariant random subgroups*, Duke Math. J. 168 (2019),
2207-2234, arXiv:1801.08381v2, Question 8.6, p. 22 of the arXiv version:

> Is every amenable LERF group P-stable?

A partial result in the positive direction is known: A. Levit and A. Lubotzky (arXiv:1909.11842v2,
p. 4) repeat the question and prove that wreath products of two finitely generated abelian groups,
which are LERF, are permutation stable.

We found no earlier answer. Searched on 15 and 16 December 2026: arXiv and the web. Not searched:
MathSciNet, zbMATH, Google Scholar. No claim of priority is made.

## The statement

[`BltQuestion86/Challenge.lean`](BltQuestion86/Challenge.lean) states the result using only Mathlib and
the definitions in that file: there is a group that is finitely generated, amenable and LERF and is
not permutation stable. The groups of the paper are finitely generated, so this is part of the
statement. Differences from the printed text:

* Amenability is Foelner's condition; the paper does not spell out a definition.
* P-stability is stated with tuples of permutations of `Fin n`, as in Definition 3.4 and Lemma 3.12 of
  the paper, and for one presentation. Its negation therefore says that every presentation fails.
* `n = 0` is allowed, which changes nothing.

## The proof

1. The group consists of triples `(x, z, i)`: `x` is a finitely supported function from the integers to
   `F_2 x F_2`, `z` an eventually constant sequence over `F_2`, `i` an integer. The integer acts by
   shifting `x`, and the product adds a bilinear term to `z` (`Ext.lean`, `Arith.lean`, `Grp.lean`).
2. *Not P-stable.* Finite quotients of a simplified group give maps `ff k` that are multiplicative on any
   given finite set for large `k`, kill the generator `e` and do not kill a central element `gg 0`. In a
   true action on `n` points some `gg k` acts trivially and `gg 0 - gg k` is a commutator with `e`, so
   `gg 0` moves at most twice as many points as `e` (`Dist.lean`, `Unstable.lean`).
3. *LERF.* A finitely generated subgroup meets the centre in a finite group or contains all sequences that
   vanish below some `k` (`Dichotomy.lean`). This reduces the claim to quotients with a periodic form,
   which are finite extensions of subgroups of a lamplighter group (`Lamp.lean`). These are handled with
   modules over `F_2[X]` (`Poly.lean`) and Schreier's lemma (`Sep.lean`).
4. *Amenable.* Explicit Foelner sets (`Amen.lean`).

## Checking it

`comparator-blt-question-8-6.json` names the compared theorem. The workflow `Palomar package` builds the
package, prints the axioms of the compared theorem (only `propext`, `Classical.choice` and `Quot.sound`
are allowed), checks every proof again in Lean's kernel (Mathlib is not checked again) and, when the
commit message asks for it, runs the complete Palomar preflight.
`BltQuestion86/ModelTests.lean` tries every definition on known examples and is not part of the
statement.

## How it was made

Claude (Anthropic), working as Claude Code agents under the author's direction, found the argument in
December 2026 and wrote the Lean files and all text, this file included. Separate AI agents read the
argument and compared the formal statement with the paper. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
