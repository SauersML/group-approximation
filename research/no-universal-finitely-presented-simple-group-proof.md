---
rg: 2
id: no-universal-finitely-presented-simple-group-proof
kind: route
title: A universal host for simple groups would be one for all groups with solvable word problem
target: no-universal-finitely-presented-simple-group
requires:
  - boone-higman-conjecture
  - common-decidable-hosts-iff-uniform-word-problem
  - simple-envelope-forces-solvable-word-problem
---

Suppose that a finitely generated group `H` with solvable word problem contains a copy of every finitely presented simple
group. Let `G` be a finitely presented group with solvable word problem. By `boone-higman-conjecture`, `G` embeds in a
finitely presented simple group `S`, and `S` embeds in `H`. So `H` contains every finitely presented group with solvable word
problem. This contradicts the corollary "No universal decidable host" (Boone--Rogers, Miller) of
`common-decidable-hosts-iff-uniform-word-problem`. A finitely presented simple group is finitely generated and has solvable
word problem (Kuznetsov, `simple-envelope-forces-solvable-word-problem`), so it is a special case of `H`. ∎
