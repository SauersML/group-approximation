---
rg: 2
id: wise-large-powers-conjecture-with-torsion
kind: claim
title: "Wise's conjecture that all large powers of independent elements give virtually special quotients is false for hyperbolic groups with torsion as printed, and true for elements whose maximal elementary subgroups are cyclic"
---

**Conjecture 14.28** in D. Wise, *The structure of groups with a quasiconvex hierarchy* (manuscripts of 29 February and 29 October 2012): "Let `G` be a virtually special word-hyperbolic group. Let `g_1,...,g_r` be an independent set of elements. There exists `N_1,...,N_r` such that for any `n_i ≥ N_i` the group `Ḡ = G/⟨⟨g_1^{n_1},...,g_r^{n_r}⟩⟩` satisfies: (1) `Ḡ` is virtually torsion-free. (2) `Ḡ` is residually finite. (3) `Ḡ` virtually splits as a graph of groups. (4) `Ḡ` is virtually special." *Independent* means there: every `g_i` has infinite order, and nontrivial powers of `g_i` and `g_j`, `i ≠ j`, are not conjugate.

**Theorem.** (a) For every finitely presented group `Γ` there are a virtually special hyperbolic group `G`, with torsion, and an element `g ∈ G` of infinite order such that `G/⟨⟨g^n⟩⟩ ≅ Γ * Z/n` for every odd `n ≥ 1`. For example, let `Γ` be Thompson's group `V`. Then for all odd `n` the group `G/⟨⟨g^n⟩⟩` is not virtually torsion-free, not residually finite and not hyperbolic, so it is not virtually special. So the conjecture as printed is false for `r = 1`.

(b) The conjecture is true if `G` is non-elementary and `E(g_i)` is cyclic for all `i`, where `E(g_i)` is the maximal virtually cyclic subgroup that contains `g_i`. In particular it is true for all non-elementary torsion-free `G`.

**What goes wrong in (a).** `E(g) = Z/3 ⋊ ⟨g⟩`, and `⟨g^n⟩` is normal in `E(g)` only for even `n`. For odd `n` the relation `g^n = 1` kills the subgroup of order 3, and this can have any effect on `G`. If one asks that `⟨g_i^{n_i}⟩` is normal in `E(g_i)` for all `i`, this obstruction is absent; for `n_i` in the multiples of a suitable number the conclusion then follows from Wise's malnormal special quotient theorem. For all large `n_i` with this property, and elements for which `E(g_i)` is not cyclic, we do not know the answer.

The text around the conjecture seems to have torsion-free groups in mind (it uses that maximal cyclic subgroups form a malnormal family), but the hypothesis is not printed.

**What was known.** For torsion-free `G` (b) follows from Corollary 5.53 of the same manuscript and Agol's theorem. In his survey *The cubical route to understanding groups* (ICM 2014, after Problem 13.16) Wise says that the answer for cyclic subgroups in this kind of question is positive; torsion is not discussed there. We did not see the book version of 2021 (Annals of Mathematics Studies 209), where the conjecture may have been changed or commented on. We found no earlier counterexample (search of 2026-12-16).
