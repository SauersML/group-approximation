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

**General fact.** Let `G` be a finitely presented sofic group. Suppose that for every sofic approximation `(s_k)` of `G` on finite sets `X_k` there are homomorphisms `h_k` from `G` to `Sym(Y_k)`, with `X_k` contained in `Y_k`, that agree with
`(s_k)` on the generators at a fraction of the points of `X_k` tending to 1. Then `G` is residually finite. No condition on `|Y_k|` is needed. Weak stability, flexible stability and very flexible stability each imply the hypothesis.

*Source.* For weak stability this is Theorem 7.2(ii) of Arzhantseva and Păunescu, arXiv:1410.2626. For the flexible and very flexible forms see Becker and Lubotzky, arXiv:1809.00632, Section 4.4.

*Proof.* Let `w` be a word of length `L` that is nontrivial in `G`. In a sofic approximation `s_k(w)` moves a fraction of points tending to 1. Let `h_k` agree with `s_k` on each generator outside a fraction `r_k` of `X_k`. Then the same holds for the inverses of
the generators, since the inverses agree on the image of the agreement set, which has the same size. So `h_k(w)` and `s_k(w)` agree outside a fraction at most `L r_k` of the points. As `r_k` tends to 0, `h_k(w)` moves a point for large `k`. So finite quotients of `G` separate its elements from 1.

**Application.** `F`, `T` and `V` are finitely presented, and they are sofic (`thompson-v-is-sofic`; soficity passes to subgroups by `elek-szabo-sofic-permanence`). None is residually finite: `F` by
`thompson-f-is-not-residually-finite`, and `T` and `V` contain `F`. So the hypothesis of the general fact fails for each of them. In fact every sofic approximation is a witness: if `w` is a nontrivial element of `F` that dies in every finite quotient of `F`, of length `L` in the generators of `G`, then `h(w) = 1`
for every homomorphism `h` from `G` to a finite group, so `r_k` is at least `(1 - o(1))/L` for every choice of `h_k`.
