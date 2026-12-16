---
rg: 2
id: finitely-presented-sofic-mf-group-without-traces-proof
kind: route
title: A double of an ascending HNN extension of a Kazhdan group is a free wreath product over a sofic action
target: finitely-presented-sofic-mf-group-without-traces
requires: [ascending-hnn-action-iff-iterated-cosets, symmetric-double-weak-mf, kazhdan-asymptotic-commutant-transport]
---

Let `alpha(v,A) = (2v,A)`, an injective endomorphism of `Gamma` whose image has index 8, and `V = <Gamma, t | t g t^-1 = alpha(g)>`.

**Finite presentation.** `Gamma` is finitely presented. The relations for `t` and for `s` are only needed for a finite generating set of `Gamma`.

**Two descriptions.** By its presentation `P` is the amalgam of `V` and `Gamma x <s>` over `Gamma`. This is the free wreath product `(free product over V/Gamma of Z) x| V`: `s` is only
required to commute with the stabilizer `Gamma` of its coset, so the conjugates of `s` by `V` are free generators indexed by `V/Gamma`. Put `t_1 = t` and `t_2 = t s^-1`. In terms of `Gamma, t_1, t_2` the relation `s g = g s` says `t_2 g t_2^-1 = t_1 g t_1^-1 = alpha(g)`. So
`P = <Gamma, t_1, t_2 | t_i g t_i^-1 = alpha(g)> = V *_Gamma V`.

**`V` is residually finite.** Send `(v,A)` to the affine map `x -> Ax + v` of `Q^3` and `t` to `x -> 2x`. The relations hold. Every element of `V` is `t^-m g t^n` with `g` in `Gamma` and `m, n >= 0`; its linear part has determinant
`8^(n-m)`, so if it maps to `1`, then `m = n`, `g` acts trivially, and `g = 1`. So `V` is a finitely generated linear group over `Q`, hence residually finite, and so sofic.

**Sofic.** For every `m >= 1` the action of `Gamma` on `Gamma/alpha^m(Gamma)` is an action on a finite set, hence sofic, through its finite image acting on itself. By the first requirement the action of `V` on `V/Gamma` is sofic. A free wreath product of a sofic group by a sofic action of a sofic group is sofic
(Gao, Kunnawalkam Elayavalli and Patchell, arXiv:2401.04945v3, Theorem 3.7). So `P` is sofic.

**MF.** `P` is the double of the residually finite group `V` over `Gamma`. Apply the second requirement.

**Not MF with traces.** `Gamma` has property (T). Let `u_n : P -> U(d_n)` be asymptotically multiplicative in operator norm. As `s` commutes with `Gamma`, the matrices `u_n(s)` commute asymptotically with `u_n(g)` for every `g` in `Gamma`. Conjugation by
`t` maps `Gamma` into itself. By the third requirement the matrices `u_n(t) u_n(s) u_n(t)^*`, which differ from `u_n(t s t^-1)` by an operator-norm null sequence, commute asymptotically with `u_n(g)`, for every `g` in `Gamma`, in the normalized Hilbert--Schmidt norm. So `||u_n([g, t s t^-1]) - 1||_2 -> 0`, and
`tr u_n([g, t s t^-1]) -> 1`, since `||U - 1||_2^2 = 2 - 2 Re tr U`.

It remains to see that `[e, t s t^-1]` is not `1` for `e` in `Z^3` outside `2Z^3`. If `e` commutes with `t s t^-1`, then `t^-1 e t` commutes with `s`. In the amalgam of `V` and `Gamma x <s>` over `Gamma`, an element of `V` that commutes with `s` lies in
`Gamma`, by the normal form. But `t^-1 e t` maps to the translation by `e/2`, which is not the image of an element of `Gamma`, because `e/2` is not in `Z^3`. So `P` is not MF with traces.
