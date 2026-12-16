# FILL: title of the result

FILL: one paragraph for a mathematician outside the project: the objects, the
question, the answer.

## The question

FILL: authors, title, arXiv number and version, section, question number, page:

> FILL: the question word for word

FILL: what was known before, with references, and the date of the literature
search. "No earlier answer was found" is the strongest claim allowed here.

## The statement

[`GkpCommuting/Challenge.lean`](GkpCommuting/Challenge.lean) states the result using only
Mathlib and the definitions in that file. FILL: the theorem in words, matching
the Lean line by line, then every difference from the printed question.

## The proof

FILL: the argument that `GkpCommuting/Solution.lean` really contains, step by step.

## Checking it

`comparator-gkp-commuting.json` names the compared theorem. The workflow
`Palomar package` builds the package, prints the axioms of the compared theorem
(only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the commit message asks for it, runs the
complete Palomar preflight. `GkpCommuting/ModelTests.lean` tries every definition on
known examples and is not part of the statement.

## How it was made

FILL: who directed the work and which AI systems did what. No human expert has
reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
