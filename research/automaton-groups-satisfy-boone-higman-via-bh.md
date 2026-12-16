---
rg: 2
id: automaton-groups-satisfy-boone-higman-via-bh
kind: route
title: Automaton groups have solvable word problem
target: automaton-groups-satisfy-boone-higman
requires:
  - countable-decidable-groups-lie-in-b-a
---

`G` is finitely generated. A word of length `n` in the states of an invertible automaton with `m` states defines a
state of an automaton with at most `(2m)^n` states, and it is trivial iff every state reachable from it acts trivially
on the first letter. This can be checked. So the word problem is solvable. By `countable-decidable-groups-lie-in-b-a`
it embeds in a finitely presented simple group. ∎
