---
rg: 2
id: brin-2v-kazhdan-by-one-extra-swap
kind: route
title: "Use only one extra swap and linear internal test costs"
target: brin-2v-has-kazhdan-t
requires: ["two-tapes-linear-diagonal"]
artifacts:
  - research/artifacts/two-tapes-branches/fresh-T-check.md
---

**Older variant; no independent review file.** The main proof is `two-tapes-standalone-rigidity`, which grew out of this note.

Exact representation variant of tiny-geometry followed by disjoint copies of a proper swap. Freeze the local averaging measure before iterating; a small contraction coefficient alone would not control drift. Separate application only.
