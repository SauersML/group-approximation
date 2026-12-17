---
rg: 2
id: simpson-iff-colimits-universal
kind: claim
title: "Simpson's conjecture for spaces holds if and only if colimits of non-unital strict infinity-categories are universal"
---

**Proved, granted the theorems of S. Henry that it quotes,** in `simpson-iff-colimits-universal-proof`. Written by an AI agent. A second one read the proof twice
and found it correct after repairs; a third one read the final text and found it correct. No human expert has checked it. The conjecture itself stays open.
Two web searches on 17 December 2026 found no source for this equivalence; that is not a full search, and we do not claim that it is new.

**Statement.** Let `M` be the homotopy theory of polygraphs without units in S. Henry's weak model structure (arXiv:1807.02627). The general Simpson
conjecture for spaces, his Conjecture 6.4.1, holds if and only if colimits in `M` are universal: pulling back along a map `C -> D` in `M`
preserves colimits of objects over `D`.

**In plain words.** Spaces can be glued from pieces, and something that lies over a glued space is glued from what lies over the pieces. The
conjecture is equivalent to this one rule for categories in which only the units are weak.

**What it does not do.** It does not prove the conjecture. It replaces a question about all closed chains of interchange laws
by one property, M. Mather's second cube theorem, which is needed only for path fibrations over objects with finitely many homotopy groups.

Main question: `general-simpson-conjecture-only-units-are-weak`.

## Attempts

- **Prove the rule by lifting piece by piece: breaks** (17 December 2026). See the main question, "Lift composites cell by cell".
