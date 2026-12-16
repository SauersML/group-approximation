---
rg: 2
id: list-of-134-elements-has-an-error-floor
kind: claim
title: There is an explicit list of 134 elements of Brin's group 2V whose multiplication table cannot be scored with arbitrarily small error by traces of products of three matrices of weight 1, of any size
distinct_from:
  matrix-scores-fit-a-group-iff-hyperlinear: that says that every group without matrix imitation has some finite list with an error floor; this gives one explicit list.
  smallest-table-only-nonsofic-groups-fill: that is about filling a partial table by group elements; this is about scores tr(A_x B_y C_z) with bounded cubes, and uses that table.
  matrix-networks-have-an-error-floor: that asks for an explicit number; there is none here.
---
**Setting.** Fits, their error, and the bound `tr|M|^3 <= 1` (*weight 1*) are defined in `matrix-scores-fit-a-group-iff-hyperlinear`. Tables, and what it means that a group fills a table, are defined in `smallest-table-only-nonsofic-groups-fill`.

**Statement.**

1. Let a group `G` fill a finite table that no hyperlinear group fills. Let `S` be the set of all elements of `G` that occur in it as a row, a column or a symbol, their inverses, and `1`. Then there is `e_0 > 0` such that every fit of `S`, by matrices of every size, has an error above `e_0`.
2. The explicit table with 144 cells in `research/artifacts/brin_2v_table.py`, filled by Brin's group `2V`, gives such a set `S` with 134 elements.

**What it says.** A finite piece of a group can be out of reach for matrices of weight 1, however large they are, and one can write such a piece down. More weight helps; `tr|M|^3 <= 134` is always enough.

**Limits.** `e_0` is not computed. Everything that is special about `2V`, above all that it is not hyperlinear, is taken from the page on the table. The proofs of that fact pass to a limit and give no number as they stand; made explicit they would give an extremely small one. Numbers for longer lists in `2V` are `10^(-1773)` for 374 explicit elements (`list-of-374-elements-has-an-explicit-floor`) and `10^(-9)` for a list that is not constructed (`brin-2v-has-an-absolute-error-floor`). The number 134 is not optimised.
