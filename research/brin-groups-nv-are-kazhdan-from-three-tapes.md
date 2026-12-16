---
rg: 2
id: brin-groups-nv-are-kazhdan-from-three-tapes
kind: claim
title: "For every n at least 3 the Brin group nV has property (T)"
distinct_from:
  brin-groups-nv-are-kazhdan-for-large-n: "That is the theorem of Sauer and Schesler for all n above a bound that is not given; this asks for every n at least 3."
  brin-all-finite-tapes-kazhdan: "That includes n = 2 and has a written proof; this leaves out n = 2, so that the root problem can be answered range by range."
---

**Status (2026-12-15): written proof, reviewed by AI agents only; no human expert and no proof assistant has checked it; large n is due to Sauer and Schesler (preprint).** It is the case `n ≥ 3` of `brin-all-finite-tapes-kazhdan`, by the route
`brin-nv-kazhdan-from-three-via-all-tapes`.

For all large `n` this is Theorem 1.1 of Sauer--Schesler, arXiv:2610.09524v2 (`brin-groups-nv-are-kazhdan-for-large-n`). The proof there is by contradiction and gives no bound, so
the number of remaining `n` is not known from it.

**Reviews of the written proof.** Three independent reviews by AI agents of `brin-all-finite-tapes-kazhdan` found no gap. A fourth AI reviewer, who had seen no other review or note, read the write-up in
`research/artifacts/problem-papers/rigidity.tex` with its section "More coordinates", which covers `dV` for every `d ≥ 2`, and found no gap (`research-reviews/two-tapes-standalone-rigidity.md`).
One sentence for `d ≥ 3` was added to that text afterwards and was not reviewed again.

**Another way.** An effective version of the argument of Sauer--Schesler would leave an explicit finite list of `n`.

Property (T) of `2V` alone does not give it in any known way: property (T) does not pass to overgroups.
