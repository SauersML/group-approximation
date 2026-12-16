---
rg: 2
id: stw99-quasitrace-problem-for-cstar-simple-groups
kind: claim
title: The reduced C*-algebra of every C*-simple group has a unique quasitrace
root: true
distinct_from:
  stw99-problem-i-quasitraces-are-traces: that is the universal Kaplansky question; this is its instance for reduced group C*-algebras of C*-simple groups, where uniqueness of the trace (Breuillard--Kalantar--Kennedy--Ozawa) makes it a uniqueness statement.
artifacts:
  - research/artifacts/nuclear-99-problems-ingestion-2026-08-27.md
---

For every countable discrete C\*-simple group `G`, the unique tracial state of
`C*_r(G)` (Breuillard--Kalantar--Kennedy--Ozawa, Publ. IHÉS 126 (2017)) is its
unique bounded quasitrace.

Open in general (STW, footnote 152, attributed to Hannes Thiel).  It would follow from
a positive answer to Problem I, but the answer is no (OpenAI, 23 September 2026,
`some-bounded-2-quasitrace-is-not-a-trace`); that example has no tracial state, so it is not of the form
`C*_r(G)`, and the question here stays open.  It follows from strict comparison for `C*_r(G)` with respect to its trace
(`stw99-xc-implies-quasitrace-for-cstar-simple`).  For exact `G` Haagerup's
theorem gives it directly.
