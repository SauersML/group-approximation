---
rg: 2
id: thompson-f-t-v-are-not-permutation-stable-proof
kind: route
title: "A sofic group that is stable in permutations is residually finite"
target: thompson-f-t-v-are-not-permutation-stable
requires:
  - thompson-v-is-sofic
  - thompson-f-is-not-residually-finite
  - elek-szabo-sofic-permanence
---

**General fact** (Arzhantseva--Păunescu, Theorem 7.2). Let `G` be a finitely presented sofic group that is weakly and flexibly stable in permutations. Then `G` is
residually finite.

*Proof.* Take permutations `(s_k)` on `X_k` from a sofic approximation of `G`: relators move a fraction of points tending to 0, and every word that is nontrivial in
`G` moves a fraction tending to 1. By stability there are homomorphisms `h_k` from `G` to `Sym(Y_k)`, with `X_k` in `Y_k` and `|Y_k|/|X_k| -> 1`, that agree with `(s_k)`
on the generators at a fraction of points tending to 1. For a fixed word `w`, the permutation `h_k(w)` agrees with `s_k(w)` on a fraction tending to 1, since
only boundedly many letters are used. If `w` is nontrivial in `G`, then `h_k(w)` moves a point for large `k`. So finite quotients of `G` separate
its elements from 1.

**Application.** `F`, `T` and `V` are finitely presented, and they are sofic (`thompson-v-is-sofic`; soficity passes to subgroups). None is residually finite: `F` by
`thompson-f-is-not-residually-finite`, and `T` and `V` contain `F`. So the sofic approximations of `F`, `T` and `V` are the required permutations.
