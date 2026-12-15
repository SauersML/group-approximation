---
rg: 2
id: subshift-lef-growth-linear-times-complexity-proof
kind: route
title: "Use positive shift delays and one recursively constructed no-return subword"
target: subshift-lef-growth-linear-times-complexity
requires: []
artifacts:
  - research/artifacts/total-collapse/lef-cylinders.md
  - research/artifacts/total-collapse/lef-final-audit.md
---

At least half the n-words have least period at least n/4 by counting first breaks of periodic continuations. For n greater than 64 each such word has a shorter long-period subword. Group tests into blocks of at most 64 letters, delay every excursion to the second coordinate, and compress on both sides by the shorter indicator. Every positive shift is too short for a return, so only the desired zero-degree term survives. Four recursive calls give linear cost. In a finite model one commutator selects the word, another the shift. All relators are short; the long products are taken only in the model. See the audit for the inverse sign in the second conjugation.
