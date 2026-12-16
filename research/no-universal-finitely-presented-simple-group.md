---
rg: 2
id: no-universal-finitely-presented-simple-group
kind: claim
title: No finitely presented simple group, and no finitely generated group with solvable word problem, contains a copy of every finitely presented simple group
distinct_from:
  common-decidable-hosts-iff-uniform-word-problem: that shows, following Boone and Rogers, that no such group contains every finitely presented group with solvable word problem; this says it for the smaller class of finitely presented simple groups.
  boone-higman-conjecture: that embeds each single group with solvable word problem in some finitely presented simple group; this says that one simple group does not suffice, even for the simple ones.
---

**Statement (given the OpenAI preprint's proof of the Boone--Higman conjecture).** No finitely generated group with solvable
word problem contains a copy of every finitely presented simple group. In particular there is no universal finitely presented
simple group.

**Where the question comes from.** M. Chiodo, *On torsion in finitely presented groups*,
[arXiv:1107.1489v4](https://arxiv.org/abs/1107.1489v4), remark after Theorem 3.10, read 2026-12-15: "It can be shown that
none of the following group properties admit a universal finitely presented group: finite, abelian, solvable, nilpotent
(simple, however, remains open)."

**Remark.** This follows at once from the Boone--Higman theorem and the known fact that no finitely generated group with
solvable word problem contains all finitely presented groups with solvable word problem (Boone--Rogers 1966; Miller,
*Decision problems for groups: survey and reflections*, Corollary 3.14, states it for finitely presented groups, and the same
proof works for finitely generated ones; see also Belk--Bleak--Matucci--Zaremsky,
[arXiv:2306.16356v3](https://arxiv.org/abs/2306.16356v3), pp. 8--9 and footnote 6). We did not find the statement for simple
groups in print.

**State of checking (2026-12-15).** It rests on the authors' proof in an unrefereed OpenAI preprint of 23 September 2026 (see
`boone-higman-conjecture`). That proof is not ours. It was checked here by AI referees only, and we have not built the
authors' Lean proof.
