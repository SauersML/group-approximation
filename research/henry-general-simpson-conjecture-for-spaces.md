---
rg: 2
id: henry-general-simpson-conjecture-for-spaces
kind: claim
title: "Question (S. Henry 2018, Conjecture 6.4.1): do strict infinity-categories in which only the units are weak describe all spaces?"
---

**A written proof says no:** `whitehead-products-vanish-with-strict-interchange`. AI readers found it correct; no human expert has checked it, and the search for earlier work is still running. The statement about the nerve behind it is proved in Lean (`Simpson.nerveIsNotAnEquivalence`, `GroupApproximation/StrictCat/NotAnEquivalence.lean`); the step from there to the conjecture as printed uses theorems of Henry that are cited, not proved in Lean. The diagram it uses is due to Zhenyu Sun (Zenodo 25218849, 15 December 2026).

**The question, in Henry's words** (*Regular polygraphs and the Simpson conjecture*, arXiv:1807.02627, 6.4.1): "(The General Simpson conjecture for infinity-groupoid) The inclusion of [semi-simplicial sets] into P+ induced by Street's orientals is a left Quillen equivalence, or equivalently, the inclusion of P^reg -> P+ is a left Quillen equivalence."
Here `P+` is the category of polygraphs without units. Henry writes that this is "probably" the strongest version one can hope for: all compositions are strict that are not themselves identities, whiskering included.

**The reason given there.** In every such category with weak units and inverses, the Whitehead product `pi_3 x pi_3 -> pi_5` vanishes. In `S^3 v S^3` it does not.

**What stays.**
- The *regular* form is a theorem (Henry 2018).
- Simpson's two conjectures of 1998 are not settled by this.
- *Open:* which spaces do have such a description?
