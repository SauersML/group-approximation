---
rg: 2
id: whitehead-products-vanish-with-strict-interchange
kind: claim
title: "If all compositions are strict and only the identities are weak, every Whitehead product of two classes in pi_3 is zero; this refutes Henry's general Simpson conjecture for spaces"
---

**Status.** **OPEN** until the search for earlier work is finished. A complete written proof exists, `research/artifacts/drafts-1217/whitehead-products-vanish-with-strict-interchange-draft.md`; it uses published theorems of S. Henry. It is an AI proof. Two AI readers, separately, found an earlier version correct; some parts of the present text come from them (section 7 of the proof). After that one step without a reason was found. The reason is now in the text, and both readers and a third one have checked it. No human expert has checked the proof, it is not in Lean, and the search for
earlier work is still running.

**Credit.** The diagram behind the proof, and its loop, are in print: Zhenyu Sun, *Counterexamples to homotopical pasting for positive polygraphs*, Zenodo 25218849, 15 December 2026, Theorem 1.2 and section 4.4. We found them separately, on 17 December. The crossing itself, one dimension lower, is due to S. Forest and S. Mimram (LICS 2019; Forest, arXiv:1903.00282, section 1.4). What is added here: the loop is a Whitehead product, and
the consequence for Henry's Conjecture 6.4.1. We have found neither in print so far.

**Statement.** Let `C` be a strict infinity-category without identities, whiskering included, that has weak units and weak inverses (a fibrant object of S. Henry's model structure for non-unital infinity-categories, arXiv:1807.02627, section 6). Let `Z(C)` be its space, the Street nerve. Then

    [alpha, beta] = 0  in  pi_5(Z(C))     for all  alpha, beta  in  pi_3(Z(C)).

**Consequence.** `S^3 v S^3` is not the space of any such `C`, nor is its 5-type. So Henry's Conjecture 6.4.1, the general Simpson conjecture for spaces, is false. So is the first conjecture in A.9 of S. Henry, arXiv:1711.00744, on a good geometric realization for polygraphs without units (section 5 of the proof).

**In plain words.** It was hoped that every shape can be described by arrows between arrows, with all rules as exact equations, if only "doing nothing" is allowed to be inexact. For the strongest form of this hope the answer is no. When two bars cross, one passes in front of the other. The exact rules make "in front" and "behind" equal, so nothing can
be linked any more. But there are spaces in which linking matters.

**What it does not say.**
- *The regular form*, where only diagrams that are balls have a strict composite, is a theorem of Henry and is not touched.
- Simpson's two conjectures of 1998 (arXiv:math/9810059) are not settled by this. Please never quote this page as "Simpson's conjecture is false".
- *Dimensions three and four.* The statement is empty for them. Joyal and Kock get all simply connected 3-types with weak units. Z. Sun, *Strict composition and weak units in dimension four*, Zenodo 25134091, 12 December 2026, states that weak 4-categories with a set of 4-arrows for each boundary have such models, where only cells of equal dimension are composed.

Question: `henry-general-simpson-conjecture-for-spaces`.
