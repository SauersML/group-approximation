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

## Attempts

1. **Tree packing with parity** (`flow-interval-boundaries-from-trees`). Gives values in {1, …, 4} for every boundary modulo 5 when each partition into r parts has at least (5r − 7)/3 crossing edges. *Breaks at:* the partition of a cubic graph into single vertices, as soon as n > 14. *Partial result:* `flow-five-flow-sparse-three-bonds`.
2. **Other weights in the same argument.** *Breaks at:* `flow-fractional-tree-method-limit`. On every smallest counterexample each choice of weights leaves a bond with 11 edges where the bound allows the outflow 35, which has the right parity and is divisible by 5.
3. **A better approximation lemma for all targets.** *Impossible:* `flow-approximation-exact-criterion`. For arguments that reach every real target the known lemma is exact, on every graph and for every choice of edge bounds. For cubic graphs it gives 6 − 12/(n + 2) at best. Arguments for finitely many targets are not excluded.
4. **Using that the target is deg/2, through more exchanges.** The nearest-point proof compares the optimum only with its changes along single edges. It is also optimal against every other integral change of the outflows. *Not finished:* no inequality was found that keeps all edges below 1/3 by a fixed amount. An edge with value exactly 1/3 is a tie between two optimal vectors, and comparing with changes at pairs of vertices at distance 2 and 3 in a tree-like neighbourhood did not exclude it (hand computation, one pattern).

*What would revive it:* a reason why deg/2 is not a worst target in a cubic graph with more than ten vertices. The Petersen graph shows that for ten vertices it can be one.

*Status of this last question (2026-12-16):* open. Work on it was stopped by a safety filter before anything was written down, and it is not continued here.
