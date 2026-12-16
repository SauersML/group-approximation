---
rg: 2
id: op-deligne-tower-rokhlin-zero-or-infinite
kind: claim
title: For each m, either Deligne's order-m extensions of Sp(2g,Z) are Rokhlin-maximal in every genus, or their Rokhlin suprema tend to zero and every free ergodic action of the limit group has zero Rokhlin entropy
distinct_from:
  deligne-cover-hyperlinearity-is-monotone-in-genus: that compares genera for hyperlinearity and similar properties, through one block; this is about Rokhlin entropy, uses the second, commuting block, and gives a zero-or-infinity dichotomy for the limit.
  rokhlin-supremum-dichotomy-with-centralized-self-copies: that is the general vanishing theorem for unbounded commuting finite subgroups; this supplies such subgroups in the symplectic tower, avoiding the central kernel, and adds a rate in the genus.
  rokhlin-supremum-of-torsion-products-is-zero-or-infinite: that treats products with a torsion-rich amenable group; item 2 here applies it to finite extensions of sofic groups.
  amenable-by-maximal-groups-have-positive-rokhlin-entropy: that records, for amenable kernels and maximal quotients, that positive entropy for the whole class is equivalent to maximality, and that a failure gives a product with supremum zero; item 2 here is the same argument for finite kernels and sofic quotients.
  op-section-action-direct-product-entropy: that is the exact relative entropy formula for one finite extension; item 1 here is a consequence of it.
  rokhlin-maximality-ascends-finite-normal-extensions: that is the open ascent; this shows that a failure would be total for a slightly larger group, and proves neither side.
---

**Setting.** `h_sup(G)` is the supremum of the finite Rokhlin entropies of free ergodic p.m.p. actions of a countably infinite group `G`;
`G` is *Rokhlin-maximal* if `h_sup(G) = ∞`. `E_g` is the inverse image of `Sp(2g,Z)` in the universal cover of `Sp(2g,R)`, with infinite
cyclic kernel `<z_g>`, and `E_g(m) = E_g/<z_g^m>` for `m >= 1`. The block inclusions give `E_1(m) < E_2(m) < ...`, and all `z_g` have the same
image `z` (`deligne-cover-hyperlinearity-is-monotone-in-genus`). Let `E_∞(m)` be the union. It is a central extension of
`Sp(∞,Z) = ∪_g Sp(2g,Z)` by `<z> ≅ Z/m`. The group `Sp(∞,Z)` is a union of residually finite groups, so it is sofic and Rokhlin-maximal.

**Statement.**

1. **Finite kernels divide the supremum.** If `N` is a finite normal subgroup of a countably infinite group `W`, then
   `|N| h_sup(W) <= h_sup(W/N)`. Equality holds if `W = Q × N`.
2. **Finite extensions of sofic groups.** Let `W` be countably infinite, `N` a finite normal subgroup and `Q = W/N` sofic. Let
   `P = C_2 wr Z`. Then `W × P` is an extension of the sofic group `Q × P` by the finite group `N`, and `h_sup(W × P)` is `∞` if `W` is
   Rokhlin-maximal and `0` if it is not.
3. **The tower.** Let `m >= 1`. The following are equivalent.
   - (a) `E_g(m)` is Rokhlin-maximal for every `g >= 1`.
   - (b) `E_∞(m)` is Rokhlin-maximal.
   - (c) Some free ergodic p.m.p. action of `E_∞(m)` has positive Rokhlin entropy.

   If they fail, then `h_sup(E_∞(m)) = 0`, and `h_sup(E_g(m))` tends to `0` exponentially in `g`. For odd `m` and every `g_0` and `j`,
   `h_sup(E_(g_0+j)(m)) <= 4^(-j) h_sup(E_(g_0)(m))`.
4. **What a finite extension of a sofic group cannot contain.** Let `W`, `N`, `Q` be as in item 2.
   - A subgroup of `W` without a nontrivial finite normal subgroup is sofic.
   - If `N` is a `p`-group and `k` a field of characteristic `p`, then `k[W]` is stably finite.

**What it means.** Below, a *finite extension of a sofic group* is a group `W` as in item 2: the kernel `N` is finite and the quotient is sofic.
- **What forces entropy zero in `tester-host-has-zero-rokhlin-entropy`.** There are two steps. A strict automaton (injective, not surjective)
  makes `h_sup` finite. Commuting finite subgroups of unbounded order then make it zero. By item 2 the second step passes to finite
  extensions of sofic groups without any loss. So the whole question is the first step: whether a finite extension of a sofic group can
  fail to be Rokhlin-maximal at all, for example by carrying a strict automaton. This is open.
- **It is enough to find positive entropy.** All finite extensions of sofic groups are Rokhlin-maximal exactly when each of them has a free
  ergodic action of positive Rokhlin entropy.
- **A failure would be total.** If `W` in item 2 is not Rokhlin-maximal, then by item 2 and `op-section-action-direct-product-entropy` the
  Bernoulli shifts of `Q × P` with bases `K^N`, `H(K) < ∞`, have entropy zero relative to the section action attached to
  `W × P -> Q × P`, although their own entropy is `|N| H(K)`. This would
  refute `seward-direct-product-relative-rokhlin-entropy-conjecture` over a sofic group. If (a), (b) and (c) of item 3
  fail for some `m`, the same holds for the Bernoulli shifts of `Sp(∞,Z)` and the section action attached to `E_∞(m) -> Sp(∞,Z)`.
- **These examples do not embed.** The strict automata behind `tester-host-has-zero-rokhlin-entropy` come from the torsion-free nonsofic
  groups `G_p` of `direct-finiteness-fails-in-every-positive-char`. By item 4 no finite extension of a sofic group contains `G_p`.
- **Linear automata on `E_g(m)`.** If `m = p^a` or `m = 2p^a` for a prime `p`, then `E_g(m)` has no strict linear automaton over a finite
  field of characteristic `p`.

**What is known about (a).** It holds for `m = 1` and `m = 2`, since `Sp(2g,Z)` and `E_g(2)` are residually finite (for `E_g(2)`,
see the proof of item 4). For `m >= 3` it is open.
If Thom's unrefereed preprint https://arxiv.org/abs/2612.24298 is right, `E_g(m)` is not sofic for `g >= 5` and `m >= 3`
(`thom-deligne-extensions-nonsofic-in-genus-at-least-5`), so soficity cannot prove it. The theorem does not depend on the preprint.

**What does not follow.** Neither side of the dichotomy is proved for any `m >= 3`. Nothing here shows that `h_sup` is finite for a nonsofic group.

**Credit.** The vanishing step is Seward's (Theorem 1.11 of https://arxiv.org/abs/1501.03367). No priority is claimed.
