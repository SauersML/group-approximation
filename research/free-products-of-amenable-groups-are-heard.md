---
rg: 2
id: free-products-of-amenable-groups-are-heard
kind: claim
title: "Each free product of countably many residually finite amenable groups is heard exactly by finite permutations"
distinct_from:
  free-actions-of-free-products-strongly-converge: "That is about finite factors and random actions. Here the factors may be infinite, and the statement is about the existence of good finite sets."
  rings-and-sheets-glued-at-random-converge-strongly: "That treats the factors Z^d and says that one random gluing of large pieces works. Here all residually finite amenable factors are allowed, but in the proof the pieces grow slowly compared with the whole set."
---

For an action of a group `G` on a finite set `X`, `|z|_X` is the norm of `z` in `C[G]` on the functions on `X` with sum 0, and `|z|_G` is the norm on `l^2(G)`. A countable group `G` is *heard by finite permutations* if there are finite `G`-sets `X_n` with `|z|_{X_n} -> |z|_G` for all `z` in `C[G]` (in the literature: PPermF or PPF).

**Theorem.** Let `G_1, G_2, ...` be finitely or countably many countable groups, all amenable and residually finite. Then their free product is heard by finite permutations.

**Examples.** The free product of the lamplighter group and Grigorchuk's group; `A * Z/2` for each countable residually finite amenable group `A`. All subgroups of such free products are heard, too.

**The idea.** Replace each factor by a large finite quotient, and glue free actions of these quotients at random. Amenability is what makes the finite quotients good.

**Known before.** For finite factors this is a theorem of M. Barbieri and U. Jezernik (arXiv:2602.11905). For the factors `Z^d` it follows from the theorem of L. Louder and M. Magee on limit groups. With finite unitary images in the place of permutations it follows from D. Gao, S. Kunnawalkam Elayavalli, A. Manzoor and G. Patchell (arXiv:2603.24502, Corollary 1.2), for finitely many factors. The proof puts together two known theorems, and experts may well know the result. In two short searches on 16 December 2026 we found no statement for permutations.

**Status.** Proof in `free-products-of-amenable-groups-are-heard-proof`. It rests on `free-actions-of-free-products-strongly-converge`, and so on the preprint of Barbieri and Jezernik, whose proof we did not check, and on a theorem of P. Skoufranis and G. Pisier. One independent AI reader followed every step and found the theorem and the proof correct after small repairs ([review](../research-reviews/free-products-of-amenable-groups-are-heard-proof.md)); the repaired text was not read again. No human expert has checked it.
