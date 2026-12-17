# Packaging test

This folder tests the layout of a small stand-alone Lean package. Its statement
is a textbook exercise: a group in which every element is its own inverse is
commutative. It is not a research result and is not meant for registration.
No build of this test has finished: its only run was cancelled.

## The statement

[`KitTest/Challenge.lean`](KitTest/Challenge.lean) states it using only Mathlib
and the two definitions in that file.

## What this builds on

A standard first exercise in group theory, found in most textbooks. Lean 4 and Mathlib.

## The proof

If `g * g = 1` for all `g`, then `g⁻¹ = g`, so `a * b = (a * b)⁻¹ = b⁻¹ * a⁻¹ = b * a`.

## Checking it

`comparator-kit-test.json` names the compared theorem. The workflow
`Palomar package` builds the package, prints the axioms of the compared theorem
(only `propext`, `Classical.choice` and `Quot.sound` are allowed) and runs the
complete Palomar preflight. `KitTest/ModelTests.lean` tries both definitions on
known examples and is not part of the statement.

## How it was made

AI agents, directed by Sauers, wrote it. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
