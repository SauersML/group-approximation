---
rg: 2
id: kl-counterexample-can-be-finitely-presented-simple
kind: claim
title: Any Kervaire--Laudenbach counterexample can be taken finitely presented and simple
distinct_from:
  kl-counterexample-can-be-two-generator-simple: that is established through Schupp's embedding and gives a simple but not finitely presented coefficient group; this asks for both properties at once.
  kl-counterexample-can-be-finitely-presented: that is established and gives finite presentation without simplicity; this asks for both properties at once.
  fp-simple-kl-failure-transfers-through-decidable-groups: that is the established transfer lemma this claim's route consumes; this is the existence statement.
---

**TRUE, but empty (2026-12-16):** no counterexample exists, by OpenAI's theorem on nonsingular systems; see `kl-fp-simple-counterexample-is-vacuous`. The text below was written while this was open.

If `kervaire-laudenbach-nonsingular-conjecture` fails, it fails over
a finitely presented simple group.

Such a group would be a finitely presented simple group that is neither
hyperlinear nor MF, and its word problem is solvable by Kuznetsov.

The only route recorded is
`kl-fp-simple-counterexample-via-decidable-counterexample-and-bh`: a
counterexample with solvable word problem, plus `boone-higman-conjecture` for
that one group.
