---
rg: 2
id: unrestricted-wreath-of-sofic-groups-can-be-nonsofic
kind: claim
title: For some residually finite group G with property (T), the unrestricted wreath product of any nontrivial group by G is not hyperlinear
distinct_from:
  kun-thom-nonsofic-wreath: that is the restricted wreath product over a coset space; this is the full regular wreath product, all functions on the group.
  regular-wreath-over-sofic-group-permanence: that says that the restricted regular wreath product of sofic groups is sofic; this says that the unrestricted one need not be.
  amenable-quotient-preserves-metric-approximability: that is the positive result for extensions with amenable quotient, so for wreath products whose acting group is amenable; this shows that for soficity and hyperlinearity amenable cannot be weakened to residually finite.
---
**Notation.** `A ≀≀ G = A^G ⋊ G`, where `A^G` is the group of all functions `G -> A` and `(g·f)(x) = f(g^{-1}x)`.

**Statement.** Let `G` be the group of a Kun-Thom pair `Γ < G` (`kun-thom-nonsofic-wreath`, Theorem E). It is finitely generated, residually finite and has property (T).

1. For every nontrivial group `A`, the group `A ≀≀ G` is not hyperlinear, so not sofic. This includes `A = Z/2`.
2. Put `H = ⊕_{n >= 0} G` and `L = G ≀ Z` (restricted wreath product). Both are sofic, and `H ≀≀ L` is not hyperlinear.

**The question it answers, and a remark that it settles.**
- J. Brude and R. Sasyk, *Metric approximations of unrestricted wreath products when the acting group is amenable*, arXiv:2004.05735v4, Section 5, p. 9: for `H = ⊕_{n>=0} Q` and `G = Q ≀ Z`,
  "it is unknown in general whether H ≀≀ G is sofic when Q (and hence H and G) are sofic." It is not, for `Q` the Kun-Thom group.
- G. Arzhantseva, F. Berlai, M. Finn-Sell and L. Glebsky, *Unrestricted wreath products and sofic groups*, arXiv:1802.04688v1, prove that `A ≀≀ G` is sofic for `A` sofic and `G` amenable, and argue in Section 4.3 that
  amenability of `G` "cannot be easily relaxed to residual amenability" in their method. The statement itself fails for residually finite `G`, even for `A = Z/2`.

**Trust.** For `A` with an element of order 2, and in item 2, the nonsofic half rests only on Kun and Thom, arXiv:2608.06222v3. The rest uses `kazhdan-compression-pairs-normalize-all-tracial-models`, hence
the theorem of Liu and the normalization theorem of Thom. All are unrefereed preprints of 2026. The remaining argument is in `unrestricted-wreath-of-sofic-groups-can-be-nonsofic-proof`.
A second route, `unrestricted-wreath-via-quadratic-forms`, replaces these two theorems by `kun-thom-commutant-is-that-of-the-laurent-group` and does not use the theorem on internal commutants.

The nonsofic half that needs only Kun and Thom is stated by itself at `unrestricted-wreath-of-sofic-groups-nonsofic-part`.

**What it does not say.** Nothing about weakly sofic or linear sofic groups. It does not say which nonamenable `G` have this property. A free group
does not have it: for abelian or finite `A`, for example `A = Z/2`, the group `A^G` is amenable, and for free `G` an extension with amenable kernel and quotient `G` is a graph of groups with amenable edge groups, so it is sofic.

**Credit.** The remark that led to this claim was made by an agent that refereed a neighbouring claim. For large `A` the failure is immediate from Kun and Thom and the embedding theorem of Kaloujnine and Krasner: `(⊕ Z/2) ⋊ G` embeds in `(⊕ Z/2) ≀≀ G`. This already gives the nonsofic half of item 2. In the same way the group of K. Zeng, arXiv:2610.03424, Proposition 3.4, which is not hyperlinear, embeds in an unrestricted wreath product with a free abelian lamp group. What the
proof here adds is a one-line embedding that works for every nontrivial `A`.
