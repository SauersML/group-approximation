---
rg: 2
id: weak-normalization-implies-strong-in-type-systems
kind: claim
title: "If in a pure type system every legal expression has a normal form, then no computation in it runs forever (OpenAI)"
---
**ESTABLISHED (literature import)** by `weak-normalization-implies-strong-via-openai`. The theorem is due to
OpenAI, [*Weak and strong normalization in pure type systems*](https://github.com/openai/math/tree/main/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026), 25 September 2026.

**In plain words.** In a typed programming language, or in the logic of a proof checker, a computation step simplifies an expression. If
every expression can be brought to a final form by some clever order of steps, can one still run forever by choosing the steps
badly? In the large family of pure type systems the answer is no.

**Statement.** Let `P = (S, A, R)` be any pure type system: sorts `S`, axioms `A`, product rules `R`, not assumed functional. If every
legal expression of `P`, in every valid context, reduces to a normal form by some sequence of beta steps, then from every legal
expression every sequence of beta steps is finite. Steps inside type annotations are allowed.

**History, as told in the paper.** This is the conjecture of Barendregt, Geuvers and Klop for beta reduction, stated by Geuvers in his
thesis, where there is also a form with
eta reduction. It was known for several classes of systems without dependent types (Soerensen; Barthe, Hatcliff and Soerensen; Mull).

**What it gives us.** No page here depends on it yet. Our remark: the type theory of a proof checker such as Lean is not a pure
type system in this sense. It has, among other things, inductive types with computation steps of their own, so nothing follows for it
directly.

**Not said.** The statement is about the whole system: one expression with a normal form may still have an infinite computation if
the system is not weakly normalizing. Nothing is claimed for eta reduction.
