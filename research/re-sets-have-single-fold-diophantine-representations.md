---
rg: 2
id: re-sets-have-single-fold-diophantine-representations
kind: claim
title: "Every recursively enumerable set is given by an integer polynomial that has exactly one solution for each member and none for the others (OpenAI)"
---
**ESTABLISHED (literature import)** by `re-sets-single-fold-diophantine-via-openai`. The theorem is due to
OpenAI, [*Single-fold Diophantine representations*](https://github.com/openai/math/tree/main/preprints/Single-fold-Diophantine-representations-September-24-2026), 24 September 2026.

**In plain words.** Every list that a computer can write out is also described by an equation: a number belongs to the list if
the equation with this number put in has a solution. That was known (Davis, Putnam, Robinson, Matiyasevich). New is that the
equation can be chosen so that there is never more than one solution.

**History, as told in the paper.** Matiyasevich proved this in 1974 for equations in which exponentials may occur, and asked for
polynomials. This is the single-fold conjecture.

**Statement.** Natural numbers include `0`. For every `n >= 1` and every recursively enumerable set `S` of `n`-tuples of natural
numbers there are `m >= 1` and an integer polynomial `P(a, w)` in `n + m` variables such that, for every `n`-tuple `a`, the
number of `m`-tuples `w` of natural numbers with `P(a, w) = 0` is `1` if `a` is in `S`, and `0` if not.

Consequence (their Corollary 1.2): there are fixed `m` and `D` such that no algorithm decides, for integer polynomials in `m`
variables of degree at most `D` that are promised to have at most one solution in natural numbers, whether they have one.

**What it gives us.** Let `G` be a finitely generated group with a recursively enumerable set of relations, and number the words
in its generators in a computable way. Then there is an integer polynomial `P_G(a, w)` that has exactly one solution `w` if the
word with number `a` is trivial in `G`, and none otherwise. So a word that is trivial has one distinguished certificate of
triviality, in numbers. No bound on the size of the certificate is given.

**Not said.** Uniqueness is among natural numbers, not among integers or rational numbers. The paper gives no values for `m` and
`D`. For a polynomial promised to have exactly one solution the question is trivial.
