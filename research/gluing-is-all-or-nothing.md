---
rg: 2
id: gluing-is-all-or-nothing
kind: claim
title: "A class of separable C*-algebras closed under subalgebras, quotients and finite sums that has the amalgamation property is commutative or contains every separable C*-algebra; the same proof works for countable groups and for Lie algebras, where the case of finite groups is due to Fitzpatrick and Wiegold"
distinct_from:
  holonomy-decides-fusion: "That is the test for one pair of groups. This says what follows for a class in which the test never fails."
  kirchberg-algebras-do-not-amalgamate: "That gives one pair for exact C*-algebras and carries it to simple algebras. This is about all classes of C*-algebras, groups and Lie algebras."
---

*This page explains and unifies. For finite groups the result is in substance due to P. Fitzpatrick and J. Wiegold (1981). The way of thinking, objects that act through an actor, is that of F. Borceux, G. Janelidze and G. M. Kelly (2005), who relate actors to gluing along kernels of split extensions. New, as far as we know, are the C*-algebras (4) and (4b), the Lie algebras (5), and the last step for countable groups in (3).*

**Slogan.** A class that can always glue is commutative or it is everything. (For groups and Lie algebras this needs a nonabelian member that is finite or solvable, or of finite dimension. "Everything" means the countable groups, the separable C*-algebras, the Lie algebras of countable dimension.)

A class `K` *can always glue* (has the amalgamation property) if for all `A`, `B` in `K` with a common part `X` there are injective homomorphisms from `A` and from `B` to one member of `K` that agree on `X`.

**What was known.** For varieties of groups this is Problem 6 in Hanna Neumann's book of 1967: can any variety always glue, except the abelian ones and the variety of all groups? It is open as far as we know. B. H. Neumann wrote in 1967 that all finite groups in a further example must be abelian, and Peter M. Neumann (unpublished, reported by Kovács and Newman, 1974, p. 422) showed that a further example must be pseudo-abelian, even if only normal common subgroups are glued. P. Fitzpatrick and J. Wiegold, *Embedding group amalgams*, Bull. Austral. Math. Soc. 24 (1981), 373-379, found the examples behind this: in every nonabelian variety that contains a finite nonabelian group there are finite groups `A_n`, `B_n` with a common normal elementary abelian subgroup on which they generate `SL_(2n)(p)`, or a full alternating or symmetric group. They conjecture that no nonabelian variety except that of all groups can glue, even in a much weaker sense. So for varieties the statement below is not new, and (2) and the first half of (3) are in substance theirs. What we add is the step from all finite groups to all countable groups, the C*-algebras (4), the Lie algebras (5), and one proof for all of them.

## One statement for groups, Lie algebras and C*-algebras

Every object `X` has an *actor* `[X]`: everything that can act on `X` from outside.

| | common part `X` | actor `[X]` | kernel of `X -> [X]` |
|---|---|---|---|
| groups | normal subgroup | `Aut(X)` | the centre of `X` |
| Lie algebras | ideal | the derivations of `X` | the centre of `X` |
| C*-algebras | closed ideal | the multiplier algebra `M(X)` | always 0, also for commutative `X` |

If `X` is normal in `A`, then `A` acts on `X`, so there is a homomorphism `A -> [X]`. For two objects `A`, `B` with the common normal part `X` let `D` be the part of `[X]` that the images of `A` and `B` generate together.

**(1)** Let `K` be closed under subobjects and quotients. *If `A` and `B` can be glued along `X` in `K`, then `D` is in `K`.* If `K` is also closed under finite products and the kernel of `X -> [X]` is trivial, then this is also enough.

For groups and Lie algebras with finite products, `X x| D` is in `K` as well. This matters if `X` is abelian.

## All or nothing

**(2) Finite groups** (in substance Fitzpatrick and Wiegold). Let `K` be a class of finite groups that is closed under subgroups, quotients and finite products. *`K` can always glue exactly if all groups in `K` are abelian or `K` contains every finite group.*

**(3) Groups.** Let `K` be a class of countable groups that is closed under subgroups, quotients, finite products and increasing unions, and that contains a nonabelian group which is finite or solvable. *If `K` can always glue, then `K` contains every countable group.*

**(4) C*-algebras.** Let `K` be a class of separable C*-algebras that is closed under C*-subalgebras, quotients and finite direct sums. *`K` can always glue only if all algebras in `K` are commutative or `K` contains every separable C*-algebra.* Unions are not needed here.

**(4b) C*-algebras, glued only along ideals.** *Let `K` be as in (4) and also closed under closures of increasing unions, and suppose that `K` can glue along all common closed ideals. Then `K` contains every separable C*-algebra, or there is an `n` such that all irreducible representations of all algebras in `K` have dimension at most `n`.* And for every `n` the class of all separable C*-algebras with this property can glue along all common closed ideals. So for ideals there is something between commutative and everything, and this is where it ends.

**(5) Lie algebras.** The same as (3) for Lie algebras of countable dimension over an algebraically closed field of characteristic 0, if `K` contains a finite-dimensional Lie algebra that is not abelian.

In (2), (3) and (5) it is enough that `K` can glue along common *normal* parts. In (4) this is not enough, by (4b).

## What it says about single classes

None of these classes can always glue (if two countable groups lie in a common group, they lie in a countable one, so (3) applies). For periodic groups, `p`-groups and solvable groups this is due to B. H. Neumann (1960), for nilpotent groups to J. Wiegold (1959); so the compendium of E. W. Kiss, L. Márki, P. Pröhle and W. Tholen, Studia Sci. Math. Hungar. 18 (1983), 79-141.

- finite `p`-groups, finite nilpotent groups, finite solvable groups, and every other class as in (2) between the abelian groups and all finite groups;
- locally finite groups, periodic groups, elementary amenable groups, amenable groups, groups without free subgroups of rank 2, solvable groups;
- exact C*-algebras, C*-algebras of type I, algebras whose irreducible representations have dimension at most `n`, for `n >= 2`;
- nuclear C*-algebras. They are not closed under subalgebras, but the proof gives two AF algebras with the common ideal `K(H)` that no exact algebra contains, glued along this ideal.

## Border

- *Groups like Tarski monsters.* If all finite and all solvable groups in `K` are abelian, but not all groups, nothing is proved. Such varieties exist (Olshanskii). This is what is left of Problem 6.
- *Classes that are not closed under quotients*: torsion-free groups, residually finite groups, quasidiagonal algebras. The first step already needs quotients.
- *Compact groups.* Here even "everything" cannot glue. The torus `T^2` is normal in `T^2 x| Z/4` and in `T^2 x| Z/6`, where the two finite groups generate `SL_2(Z)`. In a compact group the normalizer of a torus acts on it through a finite group. So no class of compact groups that contains these two can always glue.

## Open doors

- Which classes as in (2) can glue along all common *cyclic* subgroups? Finite `p`-groups can: a knot (`fuse-or-knot`) needs a common subgroup that is not cyclic. The proof of (2) glues only along products of cyclic groups, but never along a cyclic one.
- Associative algebras, where `[X]` is the algebra of multipliers.

## Credit

Hanna Neumann, *Varieties of groups*, 1967, Problem 6; B. H. Neumann, *Varieties of groups*, Bull. AMS 73 (1967), read in an excerpt; L. G. Kovács and M. F. Newman, *Hanna Neumann's problems on varieties of groups*, Lecture Notes in Math. 372 (1974), p. 422, read in the original. That locally finite groups cannot always glue is shown with finitary permutations in R. Grossberg and S. Shelah, *On universal locally finite groups*, Israel J. Math. 44 (1983), or is older (so Bartoš and Kubiś, [arXiv:2411.17889](https://arxiv.org/abs/2411.17889), Section 5.2). Step 3 of the proof uses the same normal subgroup. The word *actor* comes from category theory (Borceux, Janelidze and Kelly 2005; we know this and the next paper only as cited in [arXiv:2503.17326](https://arxiv.org/abs/2503.17326)). That among the varieties of non-associative algebras over an infinite field of characteristic not 2 only Lie algebras and abelian algebras have actors is in [arXiv:2002.05924](https://arxiv.org/abs/2002.05924). For lattices there are other answers: exactly three varieties can always glue, one of them the distributive lattices (A. Day and J. Jezek, 1984; not opened). That all groups, all finite groups, all C*-algebras and all Lie algebras can always glue is due to Schreier, B. H. Neumann, Blackadar and Shirshov. We read Fitzpatrick and Wiegold in the original. That `D` is a quotient of every group that contains `A` and `B` is a standard device (Higman 1964, Neumann and Wiegold 1962, Wiegold 1965). *(4)*: the step from `M_2` and `M_3` to `O_2`, which makes unions unnecessary, is due to a reader of this page. The pair `M_2`, `M_3` over `ℂ^2` is in C. Eagle, I. Farah, B. Hart, B. Kadets, V. Kalashnyk and M. Lupini, *Fraisse limits of C*-algebras*, [arXiv:1411.4066](https://arxiv.org/abs/1411.4066), where traces show that it cannot be glued in finite dimensions. *(5)*: for varieties of Lie algebras over an infinite field the result follows from two printed theorems together, Borceux, Janelidze and Kelly (Theory Appl. Categ. 14, 2005, Theorem 6.5) and García-Martínez, Tsishyn, Van der Linden and Vienne ([arXiv:2002.05924](https://arxiv.org/abs/2002.05924)). Two Heisenberg algebras that generate `sl_2` on a common plane are in [arXiv:2503.17326](https://arxiv.org/abs/2503.17326). In about 21 web searches we found no source for (4), for (5) in this form, and for the last step of (3).
