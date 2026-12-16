---
rg: 2
id: amenable-amalgams-are-regular-mf
kind: claim
title: Amalgams of amenable groups have regular operator-MF realizations
distinct_from:
  amenable-amalgams-have-mf-full-cstar: that states MF of the full group C-star algebra; this records the regular character needed by later tensor synchronization.
  regular-mf-symmetric-doubles-are-regular-mf: that permits nonamenable but regularly MF identical factors; this treats arbitrary amenable factors.
---

If `G_1,G_2` are countable amenable groups and `H` is a common subgroup, then

```text
G_1 *_H G_2
```

is regularly operator-MF realized.  Shulman's amenable-amalgam theorem makes
the full group C-star algebra of this group MF.  The canonical map to the
reduced group C-star algebra pulls its regular trace back to the full algebra,
and the canonical group unitaries are injective there.  Thus the full MF
algebra itself carries the regular realization.

A stronger statement, with matrix models that have the regular traces, is in
`amenable-edge-graphs-of-rf-groups-are-mf-with-traces`.
