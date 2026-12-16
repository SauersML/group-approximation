---
rg: 2
id: mf-reduced-passes-to-uniformly-exact-limits
kind: claim
title: MF of the reduced C-star algebra passes to marked limits of groups with a common modulus of uniform exactness
distinct_from:
  mf-permanence-never-creates-kazhdan-subgroups: that says what such limits cannot contain; this is the positive permanence statement.
---

Let `UE(k)` be the class of groups that have the function `k : N -> N` as a modulus of uniform exactness, in the sense of Ozawa,
*Uniform amenability at infinity*, https://arxiv.org/abs/2604.22412v4, Definition 27.

**Statement.** Let `(G_n, phi_n) -> (G, phi)` be a convergent sequence of marked groups of rank `d`, with all `G_n` in `UE(k)` for one `k`.

1. If `C*_r(G_n)` is MF for infinitely many `n`, then `C*_r(G)` is MF.
2. If `G` is nonsofic, then `G_n` is nonsofic for all large `n`.

Part 2 needs no exactness; it is the standard fact that sofic groups are closed under marked limits. It is recorded here because of its consequence: if part 1 gives
a nonsofic `G` with MF reduced algebra, then infinitely many `G_n` were nonsofic with MF reduced algebra already.

**Source.** The analytic input is Ozawa's Proposition D: such a sequence converges strongly. Ozawa's preprint does not mention MF. The step from strong convergence to MF is the standard
diagonal argument, compare Rainone and Schafhauser, https://arxiv.org/abs/1601.06090v2, Proposition 3.2(2). That `C*_r(G)` is MF for a limit group `G` already
follows from Louder and Magee, https://arxiv.org/abs/2210.08953, Theorem 1.1. We found no earlier statement of part 1 in this generality. By Theorem A and Corollary C of Ozawa's preprint, free groups are
uniformly exact, limit groups have the same modulus as free groups, and the class of all uniformly exact groups is closed under extensions,
free products, finite graph products and finite-index overgroups. Ozawa's paper is an unrefereed preprint of 2026, and part 1 rests on it.
