---
rg: 2
id: every-group-in-product-of-two-normal-free-subgroups
kind: claim
title: If products of two normal free subgroups were always sofic, every group would be sofic; the same for every property that passes to subgroups and holds for free groups
distinct_from:
  normal-rf-subgroups-product-can-be-nonsofic: that is one example, built from the pair of Kun and Thom, with an abelian intersection; here every group occurs, and the two normal subgroups are free.
  no-sofic-radical-and-no-hyperlinear-radical: that is the application to a printed question; this is the general statement, with no input about approximation.
---
**In one sentence.** Every group is a free factor of a group that is the product of two normal free subgroups. So if all such products are sofic, every group is sofic, and the same for every property that passes to subgroups and holds for free groups.

**Theorem (Hall and Hartley, 1965 or before).** Let `Q` be a group that is the normal closure of elements `s_i`, `i ∈ I`. Let `F` be the free group on `t_i`, `i ∈ I`, and let `P = Q * F`. Then `P = N_1 N_2` for two normal free subgroups `N_1` and `N_2`.
Explicitly, `N_1` and `N_2` are the kernels of the two homomorphisms `P -> Q` that are the identity on `Q` and send `t_i` to `1`, respectively to `s_i`.

If `Q` is finitely generated or finitely presented, then `P` can be chosen with the same property. If `Q` is simple, then `P = Q * Z` works, with any `s ≠ 1`.

**Corollary (normal products).** Let `C` be a property of groups that passes to subgroups and holds for all free groups. The following are equivalent.
0. Every group that is the product of two normal free subgroups has `C`.
1. If `N_1` and `N_2` are normal subgroups of a group and have `C`, then `N_1 N_2` has `C`.
2. Every group has a largest normal subgroup with `C`, that is, a normal subgroup with `C` that contains all others.
3. Every group has `C`.

If `Q` is countable, so is `P`. So the same holds inside the class of countable groups. This matters for MF and for the Haagerup property, which are often defined for countable groups only.

**Examples.** Residually finite, sofic, hyperlinear, MF, exact, the Haagerup property, left-orderable, torsion-free: all pass to subgroups and hold for free groups. So none of them has a radical in the sense of (2), as soon as one group without the property is known.
Amenability has a radical. This is no contradiction, since free groups of rank at least 2 are not amenable.

**Whose theorem it is.** The embedding is a theorem of P. Hall and B. Hartley. G. Baumslag, L. G. Kovács and B. H. Neumann, *On products of normal subgroups*, Acta Sci. Math. (Szeged) 26 (1965), 145-147, write on page 145: "A result similar to Theorem 2 can also be deduced from a theorem of HALL and HARTLEY (to appear) according to which every group is embeddable in a suitable product of two normal free subgroups." We have not seen the paper of Hall and Hartley. The proof here was found without knowing the theorem, and it may be the same as theirs. The explicit form in the theorem above (normal generators, finite presentation) and the corollary are easy additions, for which we claim no priority either.

**How hard it is.** Very easy: the proof is five lines and uses only the theorem of Kurosh on subgroups of free products.

**Lean** (on main since 15ddc6deb, no hypotheses). `GroupApproximation/Algebra/NormalFreeFactors.lean` (`exists_embedding`, `exists_embedding_of_isFinitelyPresented`) and `GroupApproximation/Sofic/NormalRadicals.lean`
(`FreeHereditary.forall_sup_free_iff`, `FreeHereditary.forall_sup_iff`, `FreeHereditary.forall_exists_isGreatest_iff`). There the kernel is embedded in a free group by an explicit map, in place of the theorem of Kurosh.

**What it does not say.** If `Q` is infinite and `I` is not empty, then `N_1` and `N_2` have infinite rank. We do not know what happens if both normal subgroups are required to be finitely generated.
