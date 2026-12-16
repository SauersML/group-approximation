---
rg: 2
id: brin-groups-nv-are-kazhdan-from-three-tapes
kind: claim
title: "For every n at least 3 the Brin group nV has property (T)"
distinct_from:
  brin-groups-nv-are-kazhdan-for-large-n: "That is the theorem of Sauer and Schesler for all n above a bound that is not given; this asks for every n at least 3."
  brin-all-finite-tapes-kazhdan: "That includes n = 2 and has a written proof; this leaves out n = 2, so that the root problem can be answered range by range."
---

**Status (2026-12-15).** A written proof exists (below), but the route from it is left out here on purpose. With it, this graph would show the printed Problem 2.7 of Zaremsky as
solved through `zaremsky-2-07-by-ranges`, on proofs that no human expert and no proof assistant has checked. The route is one line and can be added when that step is wanted.

For all large `n` this is Theorem 1.1 of Sauer--Schesler, arXiv:2610.09524v2 (`brin-groups-nv-are-kazhdan-for-large-n`). So only finitely many `n` are in question, but their number is not known, because the proof there is by contradiction and gives no bound.

**Two ways to settle it.**
- The written proof `brin-all-finite-tapes-kazhdan` covers every `n ≥ 2`, so this claim is a special case of it. Three independent reviews by AI agents found no gap (2026-12-15); no human expert and
  no proof assistant has checked it.
- An effective version of the argument of Sauer--Schesler would leave an explicit finite list of `n`.

Property (T) of `2V` alone does not give it in any known way: property (T) does not pass to overgroups.
