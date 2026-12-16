---
rg: 2
id: smallest-table-only-nonsofic-groups-fill
kind: claim
title: The smallest partial multiplication table that some group fills but no sofic group fills has at least 13 and at most 144 cells
distinct_from:
  brin-2v-trivial-maps-to-matrix-ideal-quotients: that says that 2V has no imitation by matrices; this turns it into one explicit finite table and counts its cells.
  linear-system-of-232-equations-separates-quantum-models: that counts equations between commuting symmetries, for games; this counts cells of a multiplication table. Its proof is used here.
  nonimitable-groups-break-a-finite-law: that shows that there is always a finite reason; this asks how small the reason can be.
artifacts:
  - research/artifacts/brin_2v_table.py
  - research/artifacts/brin_2v_table_16_cells.py
---
**Definition.** A *table* is a finite partial Latin square: finite sets of rows, columns and symbols, and a set of filled cells `(r, c, s)`, such that two different cells agree in at most one of the three entries. Every row, column and symbol is used.
A group `G` *fills* the table if there are three injective maps from the rows, columns and symbols to `G` with `r c = s` for every filled cell. This is the convention of Dietrich and Wanless (arXiv:1705.02540).

**Statement.**

1. *No error term is needed.* A table is filled by some sofic group if and only if for every `eps > 0` there are an `n` and permutations of `n` points for all its rows, columns and symbols such that `r c = s` holds at all but `eps n` points for every filled cell, and two different rows, two different columns and two different symbols agree at no more than `eps n` points. The same holds for hyperlinear groups, unitary matrices, the normalized Hilbert--Schmidt distance, and the condition `|tr(u* v)| <= eps` for two different labels of one kind.
2. *At least 13.* Every table with at most 12 filled cells that is filled by some group is filled by a sofic group.
3. *At most 144.* There is an explicit table with 144 filled cells (34 rows, 39 columns, 53 symbols) that is filled by Brin's group `2V`, and every group that fills it contains a copy of `2V`. So no sofic and no hyperlinear group fills it.

**The scale.** For comparison, 7 is the smallest number of cells of a table that no group fills (Wanless and Webb, arXiv:1504.08101), and 12 is the smallest number for a table that some group but no finite group fills (Dietrich and Wanless).

**Trust.** Part 3 uses that `2V` is not hyperlinear, which is proved in Lean on this site, a presentation of `2V` that adapts the one of M. Quick (arXiv:1901.04409), with a proof that uses the page on 232 linear equations, the simplicity of `2V` (Brin), and a short program that checks the 144 cells in exact arithmetic and derives the relations from them. An AI referee confirmed both with code of their own. Part 2 uses the computer classification by Dietrich and Wanless and the theorem that HNN extensions of sofic groups over amenable subgroups are sofic. Part 1 is routine.

**Limits.** The bound 144 comes from a local search and is very probably not the best. A second table, with 176 cells, uses Quick's theorem as it is printed and no other page of this site except for the last step. The table contains a presentation of the whole group `2V`; a table that only forces one word to be trivial in all sofic groups may be much smaller.

**Search.** On 2026-12-16 we found no earlier question or result about the smallest table for sofic or hyperlinear groups, in five web searches and in the papers cited here. We could not look at the full list of papers that cite Dietrich and Wanless.
