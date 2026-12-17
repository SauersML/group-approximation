---
rg: 2
id: bi-orderable-groups-are-hyperlinear
kind: claim
title: "Every bi-orderable group is hyperlinear, or even sofic (open)"
distinct_from:
  locally-indicable-group-that-is-not-hyperlinear: "That settles the weaker condition 'every nontrivial finitely generated subgroup maps onto Z' in the negative. This is the question for orders that are invariant from both sides."
  bi-orderable-group-that-is-not-mf: "That is the answer for errors in the operator norm. This is the question for errors on average, by matrices or by permutations."
  orderable-nonsofic-iff-order-realizable-forbidden-table: "That restates the question through finite tables. This page collects the question and the attempts."
---

**OPEN.** A group is *bi-orderable* if it has a total order with `a < b => xay < xby`. Is every bi-orderable group hyperlinear? Is every one sofic?

**Known.** Residually torsion-free nilpotent groups are sofic. A bi-orderable group can fail to be MF (`bi-orderable-group-that-is-not-mf`) and to be locally embeddable into amenable groups (`lodha-moore-group-is-bi-orderable-and-not-lea`). Some large classes can be imitated (`semialgebraic-germ-groups-are-sofic`, `exponential-germ-groups-are-hyperlinear`). More in `notes/ORDERS-AND-IMITATION.md`. Searches on 16 December 2026 (arXiv and the web, search excerpts) found no answer.

## Attempts

All of 16 December 2026. The arguments in this section have not been read by a second person, except where a page is named.

**1. Yes, by climbing along the convex subgroups.** *Tried:* for `g != 1` let `C-(g)` be the largest convex subgroup without `g` and `C+(g)` the smallest one with `g`. The quotient `C+(g)/C-(g)` embeds in the real numbers. Let `K` be the group of all `h in G` that normalize every convex subgroup, and `K_0 <= K` the group of those that act trivially on every `C+(g)/C-(g)`. So `K/K_0` is abelian, `[K_0,C+(g)] <= C-(g)`, and `G/K` acts faithfully on the ordered set of convex subgroups. One would like to go from `K_0` to `K` to `G`. The step from `K_0` to `K` is no problem.

*Breaks at the top.* `G/K` can be any countable group `L` that is left-orderable, even if `G` is sofic. Let `F` be a countable free group, `F -> L` onto with kernel `N`, and `G = Z^(L) x| F`, where `Z^(L)` are the functions `L -> Z` with finite support. Order `Z^(L)` by the sign at the smallest point of the support, for a left order of `L`, and `F` by its lower central series. Then `G` is bi-ordered, the convex subgroups in `Z^(L)` belong to the final segments of `L`, all others are normal, and `G/K = F/N = L`. And `G` is sofic: let `N` be the union of finitely generated subgroups `N_1 <= N_2 <= ...`. Every finite piece of the multiplication table of `G` occurs in `Z^(F/N_i) x| F` for large `i`, and this group is residually finite, because `N_i` is an intersection of subgroups of finite index in `F` (M. Hall). For `L` take the group of `locally-indicable-group-that-is-not-hyperlinear`. So one cannot ask that `G/K` be hyperlinear.

*Breaks at the bottom.* If `G = K_0` and the convex subgroups form a sequence that descends to 1, `G` is residually nilpotent. Nothing follows for a convex subgroup `C != 1` below infinitely many others. This first limit is a real border: see 4.

*Each half of a two-sided order alone is too weak.* (i) Torsion-free quotients without invariance: a locally indicable group has a left order for which all `C+(g)/C-(g)` embed in the real numbers (Conrad), and it need not be hyperlinear. (ii) Invariance without torsion-free quotients: let `E_g` be Deligne's extension of `Sp(2g,Z)` by `Z`, `g >= 5`, which is not sofic ([arXiv:2612.24298](https://arxiv.org/abs/2612.24298)). For an odd prime `p` the preimages of the congruence subgroups modulo `p, p^2, p^3, ...` form a descending central series of the first of them, which is torsion-free, has finite index in `E_g`, and so is not sofic. They intersect in the central `Z`. So the series reaches 1 one step after the first limit; all its quotients but the last are finite. *Revived by:* an argument that uses both halves beyond the first limit.

**2. Yes, by a division ring.** *Tried:* the Mal'cev-Neumann series with coefficients in a field `k` and well-ordered support in `G` form a division ring that contains `k[G]`; embed what `k[G]` generates in it into an ultraproduct of matrix algebras. *Breaks at once:* in characteristic 0, `k[G]` embeds in a division ring for every locally indicable `G` (Jaikin-Zapirain and Lopez-Alvarez, [arXiv:1810.12135](https://arxiv.org/abs/1810.12135)), and one of these groups is not hyperlinear. So one has to use the valuation with values in `G`. But its graded ring is `k[G]` again, and the series with support in `[1,g)` form a space of finite dimension for all `g` only if `G` is cyclic. There is nothing finite to cut off. *Revived by:* finite pieces that come from something else than intervals of the order.

**3. No, by copies of a perfect group.** *Tried:* `nonhyperlinear-by-copies-of-a-perfect-group`. *Breaks:* a two-sided order forces `c = 1`, with the exchange of inside and outside, and also without it as soon as there are three rooms. Both proofs are in `locally-indicable-group-that-is-not-hyperlinear`. If one gives up the exchange and lets the letters that carry a room move other rooms, the conclusion becomes false: the group of `bi-orderable-group-that-is-not-mf` without its letter `t` has the rest, with a central `c` of infinite order, and it is sofic. *Revived by:* a test in which only half of the pairs of rooms behave well. An order allows this: rooms `u_1 > u_2 > ...`, where the letter for room `k` moves the rooms before it. We found no estimate that survives the loss of this half.

**4. No, by a central extension.** *Tried:* a central extension of a bi-orderable group by a torsion-free abelian group is bi-orderable. By `central-extension-residual-is-schur-obstruction-image`, part 2, every hyperlinear `Q` has a subgroup `B(Q) <= H_2(Q;Z)` such that a central extension of `Q` is hyperlinear exactly if its class is trivial on `B(Q)`. So a bi-orderable group of this kind that is not hyperlinear exists if and only if `B(Q)` is not a torsion group for some hyperlinear bi-orderable `Q`. `B(Q)` is invisible in all amenable quotients of `Q`. To find such classes, replace in 1 (ii) the prime `p` by a variable `s`: matrices in `Sp(2g,Z[s])` that become 1 for `s = 0`, with a real number for `s`.

*Breaks at a path.* As `s` goes from 0 to its value, every such matrix moves along a path that begins at 1. So the group lifts to the universal cover of the real symplectic group, and the extension is a direct product.

*Repaired by denominators.* Allow denominators that are 1 for `s = 0`. A pole now cuts the path. The preimage `E` of this group in the universal cover is bi-orderable, and its central element `z` lies in every normal subgroup that is not contained in `<z>`. So `z` is invisible in all proper quotients, although `E/<z>` is residually finite and residually torsion-free nilpotent. This is `bi-orderable-group-with-invisible-centre`, with a proof that a second reader has checked.

*Breaks again:* the proof that Deligne's extension is not sofic uses property (T), for which no bi-orderable group has room: it has no infinite subgroup with (T). In the other direction, no quotient of `E` helps to show that `E` is sofic.

**What is left.** The group `E` of 4 is a test for both answers. Is it hyperlinear? Is it sofic? The smallest case is `bi-orderable-haagerup-group-with-invisible-centre`, the same construction for `2 x 2` matrices. That group also has the Haagerup property. It is sofic (hyperlinear) if the lifts of all `SL(2,Z[1/N])` to the universal cover of `SL(2,R)` are; for these see `sl2-z-1-p-universal-cover-quotients-are-sofic`.
