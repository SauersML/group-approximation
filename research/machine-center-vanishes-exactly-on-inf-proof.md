---
rg: 2
id: machine-center-vanishes-exactly-on-inf-proof
kind: route
title: Letters fix full basis vectors; universal halting drains every full configuration; divergence keeps one alive
target: machine-center-vanishes-exactly-on-inf
requires:
  - kms-minsky-machine-groups-simulate-their-machines
  - kms-group-with-stop-relations-simulates-all-words
  - clocked-search-machine-halts-universally-exactly-on-inf
  - pumped-divergent-minsky-word-lies-in-profinite-kernel
artifacts:
  - research/artifacts/sofic-fp-machine-center-amplifier-2026-09-12.md
---

The full proof is Section 2 of
`research/artifacts/sofic-fp-machine-center-amplifier-2026-09-12.md`.  The group
is `G_0(P(M_e))`, with the stop relations.

1. **Centrality.**  (Changed on 16 December 2026; the earlier argument used an embedding `T_0 -> T_1` that does not
   exist.)  A full configuration word is the element `x_(1,w)` of `T_0` for a word `w` that contains
   `A_0..A_(K+2)`.  By Step 1 (ii) and (iii) of
   [[kms-group-with-stop-relations-simulates-all-words-proof]] it commutes with `a_j, a_j', A_j`, because `w`
   contains `A_j`, and with `ã_j, ã_j', A_0`, because `w` contains `A_0`.  This uses only the relations
   G2, G5 and G6.  And `T_0` is abelian.  So it is central.
2. **INF.**  `M_e` is universally halting
   ([[clocked-search-machine-halts-universally-exactly-on-inf]]) and simple:
   at every nonzero command exactly one command applies.  So every full
   configuration, lifted to `P(M_e)`, reaches command `0`.  Its semigroup word
   is `0`, and by clause 2 of the stop-relation claim its group word is `1`.
3. **FIN.**  The pumped divergent configuration of
   [[pumped-divergent-minsky-word-lies-in-profinite-kernel]] is full.  Lemma C's
   divergent configuration has clock `0`, so the pumped input is `(c; 1, 0)`.
   Its word is `!= 1` and dies in every finite quotient.
