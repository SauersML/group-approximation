---
rg: 2
id: henry-general-simpson-conjecture-for-spaces
kind: claim
title: "Question (S. Henry 2018, Conjecture 6.4.1): do strict infinity-categories in which only the units are weak describe all spaces?"
---

**A written proof says no:** `whitehead-products-vanish-with-strict-interchange`. AI readers found it correct; no human expert has checked it, and the search for earlier work is still running. A second proof is in Lean: the inclusion of semi-simplicial sets into the positive polygraphs is not a left Quillen equivalence, and the first form of the conjecture asks for one (`GeneralSimpson.conjecture641IsFalse`, `GroupApproximation/StrictCat/Poly/ConjectureFails.lean`); in three places its definitions are worded differently from the printed ones, and that they mean the same is cited, not proved in Lean. The diagram it uses is due to Zhenyu Sun (*Counterexamples to homotopical pasting for positive polygraphs*, 15 December 2026, Zenodo 25218849, [hexagon:2612.02211](https://hexagonmath.org/abs/2612.02211)). Sun also has the normal forms of its pastings and shows that its space is the freely glued one with one more cell, of dimension six. Sun's paper does not mention Conjecture 6.4.1. By a short argument of ours the failure of 6.4.1 follows from these results of Sun with two more steps: strict functors have to be turned into maps of spaces, and a cup product shows that the cell of dimension six is attached in a non-trivial way. Nobody else has read this argument yet.

**The question, in Henry's words** (*Regular polygraphs and the Simpson conjecture*, arXiv:1807.02627, 6.4.1): "(The General Simpson conjecture for infinity-groupoid) The inclusion of [semi-simplicial sets] into P+ induced by Street's orientals is a left Quillen equivalence, or equivalently, the inclusion of P^reg -> P+ is a left Quillen equivalence."
Here `P+` is the category of polygraphs without units. Henry writes that this is "probably" the strongest version one can hope for: all compositions are strict that are not themselves identities, whiskering included.

**The reason given there.** In every such category with weak units and inverses, the Whitehead product `pi_3 x pi_3 -> pi_5` vanishes. In `S^3 v S^3` it does not.

**What stays.**
- The *regular* form is a theorem (Henry 2018).
- Simpson's two conjectures of 1998 are not settled by this.
- *Open:* which spaces do have such a description?
