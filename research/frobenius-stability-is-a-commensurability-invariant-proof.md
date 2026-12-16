---
rg: 2
id: frobenius-stability-is-a-commensurability-invariant-proof
kind: route
title: Induce an exact representation from the subgroup, or induce the almost representation, and use the dilation criterion
target: frobenius-stability-is-a-commensurability-invariant
requires: [schatten-stability-always-has-a-linear-rate]
---
We use the equivalence of (a) and (d) in `schatten-stability-always-has-a-linear-rate`. Fix finite
presentations `Gamma = <S | R>` and `Lambda = <S' | R'>`; a subgroup of finite index in a finitely
presented group is finitely presented, and so is an overgroup of finite index. Stability does not
depend on the finite presentation (Garcia Morales--Glebsky, IEJA 31 (2022), Remark 2.3). Let `t_1 = 1, t_2, ..., t_d` represent the left cosets, so
that `Gamma` is the disjoint union of the `t_i Lambda`. For `g in Gamma` and `i` let `j = g.i` and
`lambda(g,i) in Lambda` be given by `g t_i = t_j lambda(g,i)`. The letter `C` denotes constants that
depend only on these data, on `d` and on `p`; `C_g` may also depend on `g`. All norms are `|| . ||_p`.

**General remark.** Let `phi : S -> U(k)` have defect `delta`. For each `g in Gamma` fix a word `w_g`
in `S` for `g`, with `w_1` empty, and put `phi^(g) = phi(w_g)`. For given `g, h` the
word `w_g w_h w_(gh)^(-1)` is a product of a fixed number of conjugates of relators and their
inverses. So `||phi^(g) phi^(h) - phi^(gh)|| <= C_(g,h) delta`. In the same way
`||phi(s) - phi^(s)|| <= C delta` for `s in S`. The same holds for `Lambda`.

**From `Lambda` to `Gamma`.** Let `Lambda` be stable. Let `phi : S -> U(k)` have defect
`delta <= eta`, with `eta <= 1` to be chosen. By the remark, the restriction of `phi^` to `S'` has
defect at most `C delta` with respect to `R'`. If `eta` is small enough, there is a homomorphism
`sigma : Lambda -> U(k)` with `||sigma(s') - phi^(s')|| <= 1` for `s' in S'`. So
`||sigma(lambda) - phi^(lambda)|| <= C_lambda` for each `lambda in Lambda`.

Let `Psi` be the representation of `Gamma` on `C^d (x) C^k` induced from `sigma`:
`Psi(g)(e_i (x) v) = e_(g.i) (x) sigma(lambda(g,i)) v`. Let

    W : C^k -> C^d (x) C^k,    W v = d^(-1/2) sum_i e_i (x) phi^(t_i)^(-1) v.

This is an isometry. For `s in S`, with `j = s.i` and `lambda = lambda(s,i)`,

    (Psi(s) W - W phi(s)) v
        = d^(-1/2) sum_i e_j (x) ( sigma(lambda) phi^(t_i)^(-1) - phi^(t_j)^(-1) phi(s) ) v,

because `i -> j` is a permutation. Here `t_j lambda = s t_i`, so `phi^(t_j) phi^(lambda)` and
`phi(s) phi^(t_i)` differ by at most `C delta`. So `phi^(lambda) phi^(t_i)^(-1)` and
`phi^(t_j)^(-1) phi(s)` differ by at most `C delta`. With `||sigma(lambda) - phi^(lambda)|| <= C`
this shows `||Psi(s) W - W phi(s)|| <= C`. This is condition (d) for `Gamma`. So `Gamma` is stable.

**From `Gamma` to `Lambda`.** Let `Gamma` be stable. Let `phi : S' -> U(k)` have defect
`delta <= eta` with respect to `R'`. Define `phi^` on `Lambda` as in the remark, and for
`g in Gamma` define a unitary on `C^d (x) C^k` by

    Phi(g)(e_i (x) v) = e_(g.i) (x) phi^(lambda(g,i)) v.

As `lambda(gh, i) = lambda(g, h.i) lambda(h, i)`, the remark gives
`||Phi(g) Phi(h) - Phi(gh)|| <= C_(g,h) delta`, and `Phi(1) = 1`. So the restriction of `Phi` to `S`
has defect at most `C delta` with respect to `R`. If `eta` is small enough, there is a homomorphism
`Psi : Gamma -> U(dk)` with `||Psi(s) - Phi(s)|| <= 1` for `s in S`. So
`||Psi(s') - Phi(s')|| <= C` for `s' in S'`. Let `W v = e_1 (x) v`. For `s' in S'` we have
`s' t_1 = t_1 s'`, so `Phi(s') W = W phi^(s')`, which differs from `W phi(s')` by at most `C delta`. So
`||Psi(s') W - W phi(s')|| <= C`. The restriction of `Psi` to `Lambda` and `W` satisfy condition (d)
for `Lambda`. So `Lambda` is stable. QED
