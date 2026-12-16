---
rg: 2
id: flow-tutte-five-flow-conjecture
kind: claim
root: true
title: Every bridgeless graph has a nowhere-zero 5-flow
---
**Statement (Tutte 1954).** Every finite graph without a bridge (loops and parallel edges allowed) has an integer flow whose values all lie in {±1, ±2, ±3, ±4}.

**Status, checked 2026-12-15: open.** Seymour's 6-flow theorem (1981) is still the best universal integer bound. A smallest counterexample is cubic, cyclically 6-edge-connected and of girth at least 11 (Kochol).

**What the graph has.** `flow-five-flow-sparse-three-bonds` proves the conjecture when all but a few 3-edge bonds have two edges lying in no other 3-edge bond. In a simple cubic graph every 3-edge bond at a vertex fails that condition, so the cubic case is untouched. `flow-fractional-tree-method-limit` shows that the cut condition behind the method fails on every smallest counterexample.
