---
rg: 2
id: sandhu-thom-groups-contain-kazhdan-free-factors
kind: claim
title: The nonsofic hyperbolic group of Sandhu and Thom is a free product of a free group and a smaller nonsofic group, which has property (T) for almost every choice of the bijections in the construction
distinct_from:
  torsion-free-nonsofic-hyperbolic-group: that is the theorem of Sandhu and Thom; this is about the structure of their group.
  kazhdan-hyperbolic-group-with-no-sofic-quotient: that gets a nonsofic hyperbolic Kazhdan group as an abstract quotient, with no nontrivial sofic quotient; here, for almost every choice of the bijections, the Kazhdan group is a free factor of the group of Sandhu and Thom itself.
  reduced-mf-kazhdan-subgroup-gate: that covers the criteria of Kun--Thom and of expander matchings, which assume property (T); the proof of Sandhu and Thom does not use property (T), and this finds it in their group for almost every choice of the bijections.
---

Notation as in Harjas Sandhu and Andreas Thom, *An example of a non-sofic hyperbolic group*, https://arxiv.org/abs/2610.24836v1. The complex `K` and the group `G = pi_1(K)` depend on a choice of bijections

    J(x) -> Z/s_x x Z/t_x,   i -> (alpha_x(i), beta_x(i)),     x in F_q^5,                              (their formula (4))

which their paper leaves free. Here `q = 9*10^22 + 1` and `r = 10^6`.

**Statement.**

1. For every choice of the bijections, `G` is isomorphic to `H * F_k`, where `k = q^5 + 2r - 3` and `H` is a torsion-free word-hyperbolic group that is not sofic. In particular `G` does not have property (T).
2. If the bijections are chosen independently and uniformly at random, `H` has property (T) with probability more than `1 - 10^(-10^20)`.
3. For every choice, `G` is isomorphic to a proper subgroup of itself, and it has an infinite strictly descending chain of nonsofic subgroups.

**Credit.** The splitting in part 1 is the argument of S. Douglas and N. Mghirbi, *Non-soficity of OpenAI's torsion-free hyperbolic group*, https://github.com/Apsiape/hyperbolic-group-not-sofic, version 1.2.1, Proposition 6.4, who prove it for OpenAI's group. For that group K. Ersoy, https://arxiv.org/abs/2610.42140v1,
Proposition 5.11, notes that the free factor is not sofic and proves part 3; the arguments are the same here. Ersoy, Section 5.6, leaves part 3 undecided for the group of Sandhu and Thom. We found no earlier statement of part 2, or of parts 1 and 3 for this group.

**Consequence for reduced group C-star algebras.** For almost all choices, if `C*_r(G)` is MF, then `C*_r(H)` is MF and `H` is an infinite Kazhdan group. So these groups do not avoid the open question
`infinite-kazhdan-group-with-mf-reduced-cstar`, although the proof that they are not sofic does not mention property (T).

**Limits.** For special choices of the bijections we do not know whether `H` has property (T), or whether it has an infinite subgroup with property (T). For OpenAI's torsion-free hyperbolic group that is not residually finite, we do not know whether the free factor found by
Douglas and Mghirbi has property (T). Nothing is said about the hyperbolic groups in `direct-finiteness-fails-in-every-positive-char`, which are built in another way. Everything rests on the preprint of Sandhu and Thom, which is not refereed as far as we know.
