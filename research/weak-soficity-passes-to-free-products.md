---
rg: 2
id: weak-soficity-passes-to-free-products
kind: claim
title: Every free product of weakly sofic groups is weakly sofic
distinct_from:
  closure-weakly-sofic-class-permanence: that proves closure under free products for a subclass that contains all sofic groups; this is the statement for all weakly sofic groups.
---

**OPEN.** If `A` and `B` are weakly sofic, then `A * B` is weakly sofic.

This is Conjecture 6.16(a) of Alekseev--Bradford, arXiv:2601.18742 (January 2026), for two factors. Finitely many factors follow by
induction, and any family because weak soficity is local. Holt--Rees, arXiv:1601.01836, report unsuccessful attempts. Two
searches on 2026-12-15 found no answer.

## Attempts

- **The subclass `S`.** [[closure-weakly-sofic-class-permanence]] proves the statement when `A` and `B` embed in quotients `P/M` of profinite
  groups by normal subgroups `M` that contain the closure of each of their finitely generated subgroups. This includes sofic groups and
  extensions of groups in `S` by residually finite or amenable quotients. If every weakly sofic group is in `S`, the statement follows.
- **Where that proof stops.** It passes through `F_p[H] x| H` for quotients `H` of `A * B`. If `H = P/M` and `m in M`, then `(1 - m) F_p[[P]]` is closed, so it
  contains `1 - c` for every `c` in the closure of `<m>`, also when `c` is not in `M`. So for general `M` the completed group ring gives no model of
  `F_p[H] x| H`. This is a limit of the method, not a counterexample.
