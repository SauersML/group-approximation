---
rg: 2
id: balanced-trivial-presentations-split
kind: claim
title: A balanced presentation of the trivial group in which k relators use only k generators splits under Andrews–Curtis moves
distinct_from:
  andrews-curtis-conjecture: that says every balanced presentation of the trivial group can be trivialised; this only cuts some of them into smaller ones.
---

**Statement.** Let `X` and `Y` be finite disjoint sets, `R` a list of `|X|` words in `F(X)` and `S` a list of
`|Y|` words in `F(X ∪ Y)`. Suppose that `⟨X, Y | R, S⟩` presents the trivial group. Then:
1. `⟨X | R⟩` presents the trivial group;
2. the moves (AC1)–(AC3) of `andrews-curtis-conjecture`, without new generators, lead from `⟨X, Y | R, S⟩` to
   `⟨X, Y | R, S'⟩`, where `S'` is `S` with all letters of `X` deleted;
3. `⟨Y | S'⟩` presents the trivial group.

So the presentation splits into two balanced presentations of the trivial group on fewer generators. If both of them
can be trivialised by the moves, so can the given one.

**Smallest case.** If a generator occurs in only one relator, however often, then the moves turn that relator into
the generator or its inverse, and the other relators present the trivial group on the other generators.

**What it does not give.** It gives nothing for two generators when both relators use both letters. That includes
AK(3) and the other well-known candidates for a counterexample. It is not an invariant of the moves.

**Status (2026-12-16).** Proved in `balanced-trivial-presentations-split-proof`, given
`nonsingular-systems-over-groups-are-solvable`, a theorem of an unrefereed OpenAI preprint that is used here only
through its statement. **Not continued.** One web search on 2026-12-16 found no paper with this statement. That is not
a novelty check; the step is short and may be known.
