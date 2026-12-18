---
rg: 2
id: whitehead-products-vanish-with-strict-interchange
kind: claim
title: "If all compositions are strict and only the identities are weak, every Whitehead product of two classes in pi_3 is zero; so S^3 v S^3 has no such model, although Henry's general Simpson conjecture for spaces asks for one"
---

**Status.** **OPEN** until the search for earlier work is finished. A complete written proof exists, `research/artifacts/drafts-1217/whitehead-products-vanish-with-strict-interchange-draft.md`; it uses published theorems of S. Henry. It is an AI proof. Two AI readers, separately, found an earlier version correct; some parts of the present text come from them (section 7 of the proof). After that one step without a reason was found. The reason is now in the text, and both readers and a third one have checked it. No human expert has checked the proof, as a whole it is not in Lean, and the search for
earlier work is still running.

**In Lean:** a second proof, with a cup product instead of the Whitehead product. It shows: the inclusion of semi-simplicial sets into the positive polygraphs, given by the orientals, is the left adjoint in a Quillen pair, and it is not a left Quillen equivalence (`conjecture641IsFalse` in `GroupApproximation/StrictCat/Poly/ConjectureFails.lean`, without further hypotheses). Conjecture 6.4.1, in its first form, asks for one. The definitions in Lean differ from the printed ones in four places. One is proved to make no difference: positive polygraphs are defined inside the categories without identities (`positivePolygraphsAgree`). The other three: Quillen equivalence is stated through the homotopy categories, fibrations of polygraphs through a different set of maps, and the orientals are R. Steiner's. That these three mean the same is cited from printed results, not proved in Lean. The second form, with regular polygraphs, is not treated in Lean. An AI reader compared the statement and its definitions with the printed ones; no human expert has checked it. Of the written proof itself, Lean has the equations of the two crossing bars (`GroupApproximation/StrictCat/TwoBars.lean`).

**Credit.** The diagram behind the proof, and its loop, are in print: Zhenyu Sun, *Counterexamples to homotopical pasting for positive polygraphs*, Zenodo 25218849, 15 December 2026, Theorem 1.2 and section 4.4. Sun also computes there what strict pasting does to the homotopy type of the diagram: the cofiber of the comparison with the homotopy pushout is the sphere of dimension 6 (Theorem 1.2), the strict category has sixth homology `Z` (section 4.4), and its Euler characteristic is 0, where the homotopy pushout would have -1 (section 5). Sun uses the diagram to answer another question: the strict category that is built freely on a positive polygraph need not be freely built as a weak one. Sun is working on neighbouring questions at the same time: weak units in dimension four (Zenodo 25134091, 12 December 2026), connected homotopy 3-types (Zenodo 25335608, 17 December 2026) and pasting in regular 4-polygraphs (Zenodo 25337574, 17 December 2026). The crossing itself, one dimension lower, is due to S. Forest and S. Mimram (LICS 2019; Forest, arXiv:1903.00282, section 1.4); S. Henry printed it in 2018, with credit to Forest (arXiv:1711.00744v2, 2.5.3). What is added here: the loop is a Whitehead product, and
the consequence for Henry's Conjecture 6.4.1. We have found neither in print so far.

**Statement.** Let `C` be a strict infinity-category without identities, whiskering included, that has weak units and weak inverses (a fibrant object of S. Henry's model structure for non-unital infinity-categories, arXiv:1807.02627, section 6). Let `Z(C)` be its space, the Street nerve. Then

    [alpha, beta] = 0  in  pi_5(Z(C))     for all  alpha, beta  in  pi_3(Z(C)).

**Consequence.** `S^3 v S^3` is not the space of any such `C`, nor is its 5-type. So the orientals do not induce a Quillen equivalence between semi-simplicial sets and polygraphs without units; Henry's Conjecture 6.4.1, the general Simpson conjecture for spaces, asks for one. There is also no geometric realization for polygraphs without units with the properties that the first conjecture in A.9 of S. Henry, arXiv:1711.00744, asks for (section 5 of the proof).

**In plain words.** It was hoped that every shape can be described by arrows between arrows, with all rules as exact equations, if only "doing nothing" is allowed to be inexact. For the strongest form of this hope the answer is no. When two bars cross, one passes in front of the other. The exact rules make "in front" and "behind" equal, so nothing can
be linked any more. But there are spaces in which linking matters.

**What it does not say.**
- *The regular form*, where only diagrams that are balls have a strict composite, is a theorem of Henry and is not touched.
- Simpson's two conjectures of 1998 (arXiv:math/9810059) are not settled by this. Please never quote this page as "Simpson's conjecture is false".
- *Strict categories with identities* give all homotopy types through the Street nerve, if one inverts all functors whose nerve is a weak equivalence (A. Gagna, arXiv:1612.04450v2, Theorem 5.6; an equivalence of homotopy categories). That is no contradiction. The statement here is about categories without given identities and about other weak equivalences, those of Henry's weak model structure. Its fibrant objects have units and inverses weakly inside the category.
- *Dimensions three and four.* The statement is empty for them. Joyal and Kock describe all simply connected 3-types with a weak unit at the object only, and Z. Sun states that every connected 3-type has a model with one object, in which only the unit at that object is weak (Zenodo 25335608, 17 December 2026). Z. Sun, *Strict composition and weak units in dimension four*, Zenodo 25134091, 12 December 2026, states that weak 4-categories with a set of 4-arrows for each boundary have models with weak units, where only cells of equal dimension are composed.

Question: `henry-general-simpson-conjecture-for-spaces`.
