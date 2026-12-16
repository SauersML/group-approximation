---
rg: 2
id: action-densities-of-well-known-groups
kind: claim
title: The densities of almost actions and of true actions on finite sets for free groups, surface groups, amenable groups, SL_3(Z) and F_m x Z
distinct_from:
  almost-action-density-bounds-permutation-stability: that defines the densities and computes them for free and finite groups only.
  free-by-cyclic-groups-have-many-almost-actions: that gives lower bounds for a class of groups; this is a table of exact values for some well-known groups.
---

**Setting.** b(G) and t(G) are the densities of almost actions and of true actions of G on d points: the numbers of these actions are (d!)^{1 + b(G)} and (d!)^{1 + t(G)}, roughly (`almost-action-density-bounds-permutation-stability`). b_free(G) and t_free(G) count only the nearly free ones, that is, b_mu and t_mu of `total-action-counts-can-hide-instability` for the function mu that is 1 on the relations and 0 elsewhere. The value -infinity means that there are none.

**Theorem.** The following values hold.

| group | b | t | b_free | t_free | flexibly stable? |
|---|---|---|---|---|---|
| finite group Q | -1/\|Q\| | -1/\|Q\| | -1/\|Q\| | -1/\|Q\| | yes |
| free group F_n, n >= 1 | n - 1 | n - 1 | n - 1 | n - 1 | yes |
| Z^2 | 0 | 0 | 0 | 0 | yes |
| BS(1,2) = < a, t : t a t^-1 = a^2 > | 0 | 0 | 0 | 0 | yes |
| any infinite amenable residually finite group, finitely generated | 0 | 0 | 0 | 0 | depends on the group |
| infinite amenable group without finite quotients, finitely generated | 0 | -1 | 0 | -infinity | no |
| surface group of genus g >= 2 | 2g - 2 | 2g - 2 | 2g - 2 | 2g - 2 | yes |
| SL_3(Z) | 0 | 0 | 0 | 0 | not known |
| F_m x Z, m >= 2 | m - 1 | m - 1 | 0 | 0 | no |

**How to read it.** In every row b_free(G) is the first L2-Betti number minus the 0-th one: -1/|Q|, n - 1, 0, 0, 0, 0, 2g - 2, 0, 0. The table does not prove that this is a rule. For infinite groups the bound b >= first L2-Betti number is known to us for some classes only (`free-by-cyclic-groups-have-many-almost-actions`).

**What the table shows about the method.** In the row of groups without finite quotients the count finds the instability. In the row "amenable residually finite" it cannot decide: some of these groups are stable, others are not, and all four numbers are 0. (Counting near each invariant random subgroup does decide for amenable groups: `equal-action-counts-do-not-give-stability`.) For SL_3(Z) the numbers agree, and they even agree near every limit, although SL_3(Z) is known not to be strictly stable (Becker and Lubotzky, https://arxiv.org/abs/1809.00632). The last row shows that agreement proves nothing in general.

**The row F_m x Z.** Ioana, https://arxiv.org/abs/1909.00282, showed that F_m x Z^k is not flexibly stable for m >= 2 and k >= 1, and that already the nearly free almost actions are not close to true ones (Theorem D). Both pairs of numbers agree in this row. So an unstable group can pass the test by the total count and the test by the nearly free count.

**Sources used.** Z^2: Arzhantseva and Paunescu. BS(1,2): Becker, Lubotzky and Thom, https://arxiv.org/abs/1801.08381. Surface groups: the count of homomorphisms by Frobenius, Mednykh, and Liebeck and Shalev; flexible stability by Lazarovich, Levit and Minsky, https://arxiv.org/abs/1901.07182; fixed points of random actions by Magee and Puder, https://arxiv.org/abs/2003.05892. SL_3(Z): Stuck and Zimmer. The statements used from Ioana, from Lazarovich, Levit and Minsky, and from Becker, Lubotzky and Thom were compared with the arXiv texts by the reviewer; the others are quoted from memory or from abstracts. That flexible stability of SL_3(Z) is open is stated in https://arxiv.org/abs/2211.15249 (2022); two searches found nothing newer.

**What it says about soficity.** Nothing.

Route: `action-densities-of-well-known-groups-proof`.
