---
rg: 2
id: strict-binary-automata-with-large-memory-exist
kind: claim
title: For every N some injective, non-surjective automaton on two symbols has no memory set with at most N elements
distinct_from:
  one-host-fails-surjunctivity-at-every-alphabet-size: that gives a strict binary automaton with no control of its memory; this makes the smallest memory as large as one wants.
  binary-four-plus-memory-automata-are-surjunctive: that is the statement refuted by this one with N = 3.
  binary-strict-pairs-need-a-memory-with-four-elements: that is a lower bound for the memories of every strict binary pair; this shows that there is no upper bound for the smallest memory.
---
**ESTABLISHED** by `strict-binary-automata-with-large-memory-exist-proof`.

There is a finitely presented torsion-free hyperbolic group `Gamma` with the following property. For every `N >= 1` some
injective, non-surjective cellular automaton on `{0,1}^Gamma`, linear over `F_2`, has only memory sets with more than `N`
elements.

This is cheap. The automaton is a fixed strict one composed with a reversible linear automaton whose support is large. It says
nothing about how *small* the memory of a strict binary automaton can be. In particular
`f2-support-three-one-sided-units-are-units` stays open.
