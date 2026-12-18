---
rg: 2
id: simpson-iff-colimits-universal
kind: claim
title: "The general Simpson conjecture for spaces holds if and only if colimits in Henry's homotopy theory of non-unital polygraphs are universal"
---

**Proved, granted the theorems of S. Henry that it quotes,** in `simpson-iff-colimits-universal-proof`. Written by an AI agent. A second and a
third one read it. After it had landed, the second one found a wrong reason for a true sentence in fact (a); it is corrected. No human expert has checked it. A written proof of 17 December 2026 says that `S^3 v S^3` has no model with strict compositions and weak units; the conjecture asks for one (`whitehead-products-vanish-with-strict-interchange`: AI proof, AI readers, no human check); it still counts as open here until the search for earlier work is finished. If it is right, colimits in `M` are not universal.
Two web searches on 17 December 2026 found no source for this equivalence; that is not a full search, and we do not claim that it is new.

**Statement.** Let `M` be the homotopy theory of polygraphs without units in S. Henry's weak model structure (arXiv:1807.02627). The general Simpson
conjecture for spaces, his Conjecture 6.4.1, holds if and only if colimits in `M` are universal: pulling back along a map `C -> D` in `M`
preserves colimits of objects over `D`.

**In plain words.** Spaces can be glued from pieces, and something that lies over a glued space is glued from what lies over the pieces. The
conjecture is equivalent to this one rule for categories in which only the units are weak.

**What it does not do.** It does not prove the conjecture. It shows that one property would be enough,
M. Mather's second cube theorem, and that it is needed only for path fibrations over objects with finitely many homotopy groups.

Main question: `general-simpson-conjecture-only-units-are-weak`.

## Attempts

- **Prove the rule by lifting piece by piece: breaks** (17 December 2026). See the main question, "Lift composites cell by cell".
