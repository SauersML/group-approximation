---
rg: 2
id: thompson-f-t-v-are-not-permutation-stable
kind: claim
title: "Thompson's groups F, T and V are not permutation stable, not even weakly or flexibly"
distinct_from:
  thompson-v-sofic-iff-not-permutation-stable: "that is an equivalence for V, proved before soficity was known; this is the resulting unconditional statement for all three groups"
---

None of `F`, `T`, `V` is stable in permutations. More precisely, let `G` be one of them, with a finite presentation. There are permutations `(s_k)` of finite
sets `X_k`, one for each generator, such that all relators move a fraction of points tending to 0, and such that no homomorphisms from `G` to
`Sym(Y_k)`, with `X_k` contained in `Y_k` and `|Y_k|/|X_k| -> 1`, agree with `(s_k)` on a fraction of points tending to 1. Moreover `(s_k)` can be chosen so that
every nontrivial element of `G` moves a fraction of points tending to 1. So the weak and the flexible forms of stability fail too. The condition
`|Y_k|/|X_k| -> 1` can be dropped, so very flexible stability fails as well.

**Credit.** Chaudkhari, Juschenko and Muliarchyk, arXiv:2610.25415v1, Corollary 1.2, https://arxiv.org/abs/2610.25415: `F`, `T`, `V` are not permutation
stable, by their soficity and Theorem 7.2 of Arzhantseva and Păunescu (arXiv:1410.2626). For the flexible forms the principle is in Becker and Lubotzky, arXiv:1809.00632, Section 4.4. For `F` this answers an open problem on p. 3 of the paper of Arzhantseva and Păunescu (arXiv v2); see
`thompson-f-relator-system-stable-in-permutations`.
