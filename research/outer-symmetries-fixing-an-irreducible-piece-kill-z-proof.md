---
rg: 2
id: outer-symmetries-fixing-an-irreducible-piece-kill-z-proof
kind: route
title: "Implement each symmetry by a unitary, put the unitaries into the identity among the relators, and watch the scalars cancel"
target: outer-symmetries-fixing-an-irreducible-piece-kill-z
requires: []
---

Notation as in the claim.

**`z` is central.** Conjugation by `z` is the product of the automorphisms `a_(w_j) a_(r_j)^(e_j) a_(w_j)^(-1)`. This is `a_w` for the word on the left side of the identity, so it is the identity map.

**The theorem.** For each `x` choose a unitary `U_x` with `U_x π(n) U_x^* = π(a_x(n))` for all `n`. For a word `w` let `U_w` be the product, so `U_w π(n) U_w^* = π(a_w(n))`. For a relator `r` both `U_r` and `π(n_r)` carry `π(n)` to `π(n_r n n_r^(-1))`. By Schur's lemma, which holds for irreducible unitary representations of any dimension, `U_r = λ_r π(n_r)` with a number `λ_r` of absolute value 1.

Put the unitaries into the identity:

    1 = ∏_j U_(w_j) U_(r_j)^(e_j) U_(w_j)^*  =  ( ∏_j λ_(r_j)^(e_j) ) · ∏_j π( a_(w_j)(n_(r_j))^(e_j) )  =  ( ∏_j λ_(r_j)^(e_j) ) · π(z).

Every relator has total exponent 0, so the product of the numbers is 1. Hence `π(z) = 1`. QED
