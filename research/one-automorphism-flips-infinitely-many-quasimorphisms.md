---
rg: 2
id: one-automorphism-flips-infinitely-many-quasimorphisms
kind: claim
title: "A finitely generated group with infinitely many independent quasimorphisms and one automorphism that changes the sign of all of them (Fournier-Facio and Wade, Question 6.10)"
distinct_from:
  tape-groups-multiply-bounded-classes: "That is the construction for a general group. This is its use for the lift of Thompson's group T and the printed question on automorphism-invariant quasimorphisms."
---

**What is ours and what is not.** There is a finitely generated group with an infinite-dimensional space of homogeneous quasimorphisms and one automorphism that changes the sign of all of them. Fournier-Facio and Wade had this with dimension `n` for each finite `n` (their Example 6.12, the groups `T~^n`). Without finite generation they had an example of infinite dimension, a free group of infinite rank (Example 6.11). Our group replaces their `n` copies of `T~` by one copy for each row of zeros and ones. Finitely presented and acylindrically hyperbolic groups stay open.

**The question.** F. Fournier-Facio and R. D. Wade, *Aut-invariant quasimorphisms on groups*, Transactions of the AMS 376 (2023), [arXiv:2211.00800v2](https://arxiv.org/abs/2211.00800v2), Question 6.10: "Let G be a finitely generated group with an infinite-dimensional space of homogeneous quasimorphisms. Is it possible that G admits no unbounded Aut-invariant quasimorphism?"

A *quasimorphism* is a function `q : G -> R` for which `q(gh) - q(g) - q(h)` is bounded. It is *homogeneous* if `q(g^n) = n q(g)`, and *Aut-invariant* if `q(a(g)) = q(g)` for every automorphism `a` of `G`.

**Theorem. Yes.** There is a finitely generated group `G` with an infinite-dimensional space of homogeneous quasimorphisms, and an automorphism `a` of `G` of order two, such that

    q(a(g)) = - q(g)     for all g in G and all homogeneous quasimorphisms q on G.

In particular every Aut-invariant quasimorphism on `G` is bounded.

**The group.** Let `T~` be the group of all lifts to the real line of the elements of Thompson's group `T`, which acts on the circle. The space of homogeneous quasimorphisms of `T~` is spanned by the rotation number `rot`. Turning the line around, `x -> -x`, gives an automorphism of `T~` that changes the sign of `rot`. Fournier-Facio and Wade use exactly this in their Example 6.12: the groups `T~^n` have no unbounded Aut-invariant quasimorphism, and the space of homogeneous quasimorphisms has dimension `n`. About infinite dimension they write: "it is unlikely that a similar argument will work in the case of Question 6.10." It does work, if one takes not `n` copies of `T~` but one copy for every two-sided infinite row of zeros and ones. Let `G = W(T~)` be the tape group of `tape-groups-multiply-bounded-classes`: its elements are rules that choose an element of `T~` after a look at finitely many places of such a row, together with shifts and reflections of the row. The homogeneous quasimorphisms on `G` are averages of `rot` over the rows, one for every invariant measure. The space of invariant measures has infinite dimension, and turning the line around changes the sign of all the averages at once.

**Not needed.** Any finitely generated perfect group `L` with `Q(L) = R r`, `r` not 0, and an automorphism that sends `r` to `-r` can take the place of `T~`.

**Search.** 16 December 2026: four web searches (three on quasimorphisms that are invariant under automorphisms, one on the citing literature), the text of the paper itself, and the index of this repository. We found no answer. MathSciNet and zbMATH were not searched.

**Status.** Proved in `one-automorphism-flips-infinitely-many-quasimorphisms-pf`. One AI agent of the project who had not seen it before was asked to find an error. It checked every step by hand and found none; its correction of the last sentence of this page was taken over. No human expert has read it.

**What stays open.** Can such a group be finitely presented? Is there one that is acylindrically hyperbolic? (Fournier-Facio and Wade ask in the same section whether every finitely generated acylindrically hyperbolic group has an infinite-dimensional space of Aut-invariant homogeneous quasimorphisms. The group here is not acylindrically hyperbolic: the rules whose values are integer translations form an infinite abelian normal subgroup.)
