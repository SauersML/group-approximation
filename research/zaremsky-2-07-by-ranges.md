---
rg: 2
id: zaremsky-2-07-by-ranges
kind: route
title: "Problem 2.7 answered per n: property (T), and so no Haagerup property, for large n, for n = 2 and for the values in between"
target: zaremsky-2-07-brin-thompson-nv-haagerup-or-t
requires:
  - brin-groups-nv-are-kazhdan-for-large-n
  - brin-2v-has-kazhdan-t
  - brin-groups-nv-are-kazhdan-from-three-tapes
---

Let `n ≥ 2`. The second required claim gives property (T) for `n = 2`, and the third gives it for `n ≥ 3`. The third is needed only for the finitely many `n ≥ 3` that the first does not cover. So every `nV` with `n ≥ 2` has property (T). It is infinite, so it does not have the Haagerup property. Both parts of the problem are decided for every `n`.

**What is decided by each claim alone.**
- The first decides both parts for all large `n`.
- The second decides both parts for `n = 2`, and the Haagerup part for every `n ≥ 2`, because the Haagerup property passes to subgroups and `2V ≤ nV`.

**Status of the inputs (2026-12-15).** The first is a theorem of a preprint. The second is a result of this repository: a written proof, checked by several AI agents, one of them blind; no human expert and no proof assistant has checked it yet. The third is a special case of `brin-all-finite-tapes-kazhdan`, a written proof of this repository, reviewed by AI agents only; no human expert and no proof assistant has checked it. The shorter route `zaremsky-2-07-by-all-kazhdan` uses that claim alone.
