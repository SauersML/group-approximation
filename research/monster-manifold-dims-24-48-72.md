---
rg: 2
id: monster-manifold-dims-24-48-72
kind: claim
title: "If H^1, H^2 and H^3 with coefficients Z_(7) vanish, a closed connected string manifold of dimension 24n, n = 1, 2, 3, with Witten genus Δ^n j_n has no non-trivial smooth action of the monster"
---

**In plain words.** The monster was hoped to act on a family of curved spaces of dimension 24, 48, 72 and so on, whose vibrations are counted by functions close to the `j`-function. In the first three of these dimensions it cannot, if the space has no holes of dimension 1, 2 and 3 that the prime 7 sees. The reason is a subgroup of order `7^5`. In dimensions this small, an action of it would force a certain whole number, read off from the function `j_n`, to be divisible by 7, and it is not.

**Theorem 1.** Let `n = 1, 2` or `3`. Let `M` be a closed connected string manifold of dimension `24n` with Witten genus `W(M) = Δ^n j_n` and `H^i(M; Z_(7)) = 0` for `i = 1, 2, 3` (for example `M` 3-connected). Then every smooth action of the monster on `M` is trivial.

Here `j_n = nT_n(j - 744) = q^{-n} + O(q)`.

**The question.** S. K. Devalapurkar, *The Ando-Hopkins-Rezk orientation is surjective*, [arXiv:1911.10534](https://arxiv.org/abs/1911.10534), version 3 of 17 April 2020, page 17. Proposition 6.8 gives, for every `n`, a closed string manifold `M^{24n}` with Witten genus `Δ^n j_n`. Remark 6.9: "it seems reasonable to conjecture that the 24n-dimensional string manifold M^{24n} admits an action of the monster group by diffeomorphisms." We saw no assumption of connectedness or connectivity there, and the manifold is not pinned down beyond its Witten genus.

**What this says about it.** For `n = 2` and `3` no connected manifold that satisfies the condition at 7 can serve. Such manifolds exist: by surgery every string bordism class in these dimensions has a 7-connected representative. Surgery need not respect an action, so this does not remove the condition, and the theorem says nothing about the other manifolds with this Witten genus.

**The case `n = 1`** is Hirzebruch's question. There K. Gettig, [arXiv:2611.28449](https://arxiv.org/abs/2611.28449) (November 2026), proves more: no condition at 7, and spin instead of string. See `moonshine-problem-12-monster-manifold`.

**Novelty.** For `n = 2, 3` we found no earlier answer (searched 2026-12-17; not searched: MathSciNet, zbMATH, MathOverflow).

## What is not covered

* `M` with `H^1`, `H^2` or `H^3` at 7 not zero, unless the following is assumed instead: (S) the equivariant class `p_1(TM)` in `H_P^4(M; Z_(7))` is zero, for the subgroup `P = 7^{1+4}` of the monster. Without (S), and with `p = 7`, the class of degree `2p+2` in `H^*(BString; F_p)` that does not come from `BSO` need not extend. Using `BSO` alone only gives `W(M)` modulo a larger ideal, which contains `E_{p+1}`; at `p = 7` that says nothing here.
* `n >= 4`. At `p = 7`, `m = 48 = p^2 - 1`, the class `v_2` enters, and `v_2` is a unit times `Δ^4` modulo `(7, E_6)`. The Witten genus alone gives no condition any more.
* Disconnected `M`.

**Proof.** See `monster-manifold-dims-24-48-72-proof`.
