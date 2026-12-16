---
rg: 2
id: flow-tutte-five-flow-conjecture
kind: claim
root: true
title: Every bridgeless graph has a nowhere-zero 5-flow
---
**Statement (Tutte 1954).** Every finite graph without a bridge (loops and parallel edges allowed) has an integer flow whose values all lie in {±1, ±2, ±3, ±4}.

**Status, checked 2026-12-15: open.** Seymour's 6-flow theorem (1981) is still the best universal integer bound. A smallest counterexample is cubic, cyclically 6-edge-connected (Kochol) and has girth at least 12 (Korcsok).

**What the graph has.** `flow-five-flow-sparse-three-bonds` proves the conjecture when almost every 3-edge bond has two edges lying in no other 3-edge bond. In a cubic graph every 3-edge bond at a vertex fails that condition, so the cubic case is untouched.
