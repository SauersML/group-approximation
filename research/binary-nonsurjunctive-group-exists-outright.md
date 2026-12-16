---
rg: 2
id: binary-nonsurjunctive-group-exists-outright
kind: route
title: Some group fails surjunctivity over two symbols, so the implication holds
target: some-nonsurjunctive-group-gives-a-binary-one
requires:
  - one-host-fails-surjunctivity-at-every-alphabet-size
---
The target says: if some group fails surjunctivity at some finite alphabet, then some group fails it at two symbols. The premise
gives a group that fails it at every alphabet size, two included. So the conclusion holds, with no use of the hypothesis.

This does not turn a given strict automaton into a binary one. The question for one group,
`surjunctivity-failure-descends-to-binary-alphabet`, is not touched.
