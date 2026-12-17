---
rg: 2
id: isomorphism-relative-to-solvable-bs-decidable
kind: claim
title: "The isomorphism problem is decidable for torsion-free groups that are hyperbolic relative to solvable Baumslag-Solitar groups BS(1,n), including Z^2 and the Klein bottle group"
---

Let `𝒞` be the class of all groups that are trivial, infinite cyclic, or isomorphic to `BS(1,n) = ⟨a, t | tat⁻¹ = a^n⟩` for some `n ≠ 0`. So `BS(1,1) = Z²` and the Klein bottle group `BS(1,-1)` belong to `𝒞`.

**Theorem 1.** The class `𝒞` satisfies all hypotheses on peripheral subgroups in the theorem of Dahmani and Touikan (*Deciding isomorphy using Dehn fillings, the splitting case*, arXiv:1311.3937, Theorem 1.6):

1. it is hereditarily algorithmically tractable, and its groups are torsion-free;
2. its groups are residually finite;
3. its isomorphism problem is solvable;
4. congruences effectively separate the torsion in the outer automorphism groups;
5. the mixed Whitehead problem is effectively solvable.

**Theorem 2.** There is an algorithm that takes two finite presentations of torsion-free groups, each hyperbolic relative to some finite family of subgroups from `𝒞`, and decides whether the groups are isomorphic. The peripheral subgroups need not be given.

Route: `isomorphism-relative-to-solvable-bs-decidable-proof`.

## What it is good for

Dahmani and Touikan prove their hypotheses for finitely generated nilpotent groups and ask (Question 1.8) for other classes of which the same is true. Theorem 1 gives one that contains groups which are not polycyclic. The steps are explicit:

- *Congruence.* For `|n| ≥ 2` let `q = |n³ - 1|`, and let `m ≥ 1` satisfy `n^m ≡ 1` modulo `q(n-1)`. The subgroup `qZ[1/n] ⋊ mZ` of `BS(1,n) = Z[1/n] ⋊ Z` separates the torsion.
- *Mixed Whitehead problem.* It becomes a system of linear equations and congruences over the finitely generated abelian group `Z[1/n]^× × Z^k`.

An application to one-relator groups is `isomorphism-one-relator-solvable-bs-intersections`.

## What is ours and what is not

The reduction is the theorem of Dahmani and Touikan. We only check its hypotheses. *The rigid case was known:* Dahmani and Guirardel, *Recognizing a relatively hyperbolic group by its Dehn fillings*, arXiv:1506.03233, Theorem 7, solve the isomorphism problem for groups that are not elementary, do not split relative to the peripheral subgroups, and have residually finite, universally parabolic peripheral subgroups. The noncyclic groups in `𝒞` are of this kind, because a group that is not parabolic, not virtually cyclic and infinite contains a nonabelian free group. So what this page adds is the case with splittings. For single elements instead of tuples, orbits under the automorphisms of `BS(n,1)` were decided by Mitra, Roy and Ventura, arXiv:2508.04397, Theorem 4.2. Their proof works with finitely generated edge groups; that these are finitely generated here too, although `BS(1,n)` has infinitely generated subgroups for `|n| ≥ 2`, is a lemma of Guirardel and Levitt (arXiv:1212.1434, Lemma 3.7). Searched on 16 December 2026: the web; the text of arXiv:1311.3937, 1506.03233 and 2305.11274; the titles of the papers that cite the first two; the newest lists of arXiv; and this repository. Not searched: MathSciNet, zbMATH, MathOverflow, Google Scholar. We found no earlier treatment of `BS(1,n)` as peripheral subgroups in this problem when the groups split.
