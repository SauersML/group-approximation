---
rg: 2
id: deep-trivial-root-words-commute-boundedly-proof
kind: route
title: Split the ring at q; use van der Kallen's centrality where q is invertible and a Gauss decomposition where q is nilpotent
target: deep-trivial-root-words-commute-boundedly
requires: []
---

**Convention.** For words `u, v` in the letters `X_ij(t)`, `t in qR`, write `u ~ v` if `u v^(-1)` is a product of boundedly many conjugates of Steinberg relators over `qR` and their inverses. *Bounded* means bounded by a number that depends only on `d` and `L`. The relation `~` may be used boundedly many times in a row and inside bounded words. Trivially `X_ij(0) ~ 1` and `X_ij(t)^(-1) ~ X_ij(-t)`. All words below have bounded length.

## 1. Splitting the ring

By assumption `q^m R = q^(2m) R`, so `q^m = q^(2m) b` with `b in R`. Put `e = q^m b`. Then `e^2 = q^(2m) b^2 = e` and `q^m e = q^m`. Let `R_1 = (1-e)R` and `R_2 = eR`, rings with identities `1-e` and `e`; one of them may be zero. Then `R = R_1 x R_2`. In `R_1` the element `q` is nilpotent, because `q^m (1-e) = 0`. In `R_2` it is a unit, because `q^m b e = e`. So `eR = 0 x R_2` is contained in `q^k R` for all `k`, and `q^k R = q^k R_1 x R_2`. For `R = Z/M` and an integer `q` one can take `R_i = Z/M_i`, where `M = M_1 M_2`, every prime factor of `M_1` divides `q`, and `gcd(M_2,q) = 1`. In the same way `R_i = O/M_i O` for `R = O/MO` and an integer `q`.

**(1.1)** If `a in (1-e)qR` and `b in eR`, then `[X_ij(a), X_kl(b)] ~ 1` for all roots `(i,j)`, `(k,l)`.

If the roots are not opposite, this is a relation, because `ab = 0` and `X(0) ~ 1`. Let `(k,l) = (j,i)`. Choose `p` different from `i, j`. As `be = b`, we have `X_ji(b) ~ [X_jp(b), X_pi(e)]`. By the first case `X_ij(a)` commutes with `X_jp(b)` and with `X_pi(e)`, up to `~`.

Let `w` be as in the statement. Split each letter, `X_ij(t) ~ X_ij((1-e)t) X_ij(et)`, and sort by (1.1). This gives `w ~ w_1 w_2`, where `w_1` has letters with parameters in `q^(2(d-1)) R_1 x 0` and `w_2` has letters with parameters in `0 x R_2`, both of length at most `L`. The matrix values of `w_1` and `w_2` lie in `SL_d(R_1) x 1` and `1 x SL_d(R_2)`, so both are 1. Splitting `t = t_1 + t_2` in the same way and using (1.1), it is enough to show

`[w_1, X_kl(t_1)] ~ 1` for `t_1 in q^2 R_1`, and `[w_2, X_kl(t_2)] ~ 1` for `t_2 in R_2`.

## 2. The part where q is a unit

Relations with parameters in `0 x R_2` are the Steinberg relations of the ring with identity `R_2`. We may assume `R_2 != 0`, since otherwise all these parameters are 0. Suppose that no bound for `[w_2, X_kl(t_2)]` exists for some `L`. Then for every `v` there are a nonzero commutative ring `A_v`, a word `w_v` of length at most `L` over `A_v` with matrix value 1, and a root element, such that the commutator needs more than `v` relators. Take a nonprincipal ultrafilter and the ultraproduct `A` of the rings `A_v`. On a large set the lengths, signs and root indices are constant, so we get a word `w` over `A` with matrix value 1 and a root element over `A`. By van der Kallen, *Another presentation for Steinberg groups*, Indag. Math. 39 (1977), 304--312, Section 2.6, Corollary 1, the kernel of `St_d(A) -> SL_d(A)` is central for every commutative ring `A` and `d >= 4`. (The place is quoted from Thom, arXiv:2612.24298, proof of Lemma 4.1. Agent `ref-thom-3` opened the paper on 2026-12-15 and read this corollary and its short deduction from Theorem 1 of the paper; the proof of Theorem 1 was not checked. The prover and the reviewer of this route did not open the paper. The introduction of Voronetsky, *Centrality of K_2-functor revisited*, J. Pure Appl. Algebra 225:4 (2021), https://arxiv.org/abs/2004.08551, was opened. It states van der Kallen's theorem in the form that `St(n,K)` is a crossed module over `GL(n,K)` for every commutative ring `K` and `n >= 4`; the kernel of a crossed module is central.) So the commutator is a product of some finite number `b` of conjugates of relators over `A`. Choose representatives of the finitely many parameters that occur. The finitely many identities in `A` that make each relator a relator, and those used in the free cancellation, hold on a large set. So on a large set `b` relators are enough, a contradiction for `v > b`. This is the argument of Lemma 4.1 in Thom, arXiv:2612.24298; it is repeated here so that nothing depends on that preprint.

## 3. The part where q is nilpotent

From now on all parameters are in `R_1`, that is, in the ideal `(1-e)R`, and `q`, `q^2` as parameters stand for `(1-e)q`, `(1-e)q^2`, which lie in `qR`. In `R_1` the element `q` is nilpotent. Put `J = q^2 R_1`. For `a, b in qR_1` the element `u = 1 + ab` is a unit of `R_1`.

**3.1. Linear action.** Let `p` be different from `i, j`. The relations give, for `a, s, t in qR_1`,

`X_ij(a) X_ip(s) X_jp(t) X_ij(a)^(-1) ~ X_ip(s + at) X_jp(t)`,
`X_ij(a) X_pi(s) X_pj(t) X_ij(a)^(-1) ~ X_pi(s) X_pj(t - sa)`.

So `X_ij(a)` and `X_ji(b)` act on the pair of parameters `(s,t)` in rows `i, j` of column `p` by left multiplication with their matrices, and on the pair in columns `i, j` of row `p` by right multiplication with the inverse matrices. They commute with `X_kl` if `{k,l}` and `{i,j}` are disjoint.

**3.2. Torus elements.** For `a, b in qR_1` and `u = 1 + ab` put

`h_ij(a,b) = X_ji(-b/u) X_ij(a) X_ji(b) X_ij(-a/u)`.

Its matrix value is diagonal, with `u` in place `i`, `1/u` in place `j` and 1 elsewhere. By definition

**(3.1)** `X_ij(a) X_ji(b) ~ X_ji(b/u) h_ij(a,b) X_ij(a/u)`.

**(3.2)** Let `h = h_ij(a,b)` have matrix value `diag(c_1, ..., c_d)`. Then `h X_kl(t) h^(-1) ~ X_kl(c_k c_l^(-1) t)` if `(k,l)` is not `(i,j)` or `(j,i)` and `t in qR_1`, and also if `(k,l)` is `(i,j)` or `(j,i)` and `t in J`.

The first case follows from 3.1. For the second case let `t = qs` with `s in qR_1` and `p` different from `i, j`. Then `X_ij(t) ~ [X_ip(q), X_pj(s)]`, and by the first case conjugation with `h` turns this into `[X_ip(uq), X_pj(us)] ~ X_ij(u^2 t)`. In the same way `X_ji(t) ~ [X_jp(q), X_pi(s)]` becomes `X_ji(u^(-2) t)`. As the scalars are units, (3.2) also describes conjugation with `h^(-1)`, and, for `t in J`, with bounded products of such elements for any pairs `(i,j)`.

**3.3. Normal forms.** A product of boundedly many letters `X_kl(t)` with `k < l` and `t in J` is `~` a product with exactly one letter for each pair `k < l`, in any order of the pairs fixed in advance, with parameters in `J`. This is the usual collection process in the unitriangular group; it is the same computation for indeterminate parameters, so the number of steps is bounded. If the matrix value of such a normal form is 1, all its parameters are 0, by induction on `l - k`, because the entry `(k,l)` is the parameter of `(k,l)` plus a polynomial without constant term in the parameters of pairs with smaller difference. The same holds for `k > l`.

**3.4. Gauss decomposition.** Write `h_i(a,b) = h_(i,i+1)(a,b)`.

**(3.3)** Every word of bounded length in the letters `X_(i+1,i)(t)` and `X_kl(t)`, `k < l`, with all `t in J`, is `~ n^- h n^+`, where `n^-` is a bounded product of letters `X_kl(t)` with `k > l`, `t in J`, `h` is a bounded product of elements `h_i(a,b)` with `a, b in J`, and `n^+` is a normal form as in 3.3 for the pairs `k < l`.

Induction on the length; the empty word is clear. The order of the pairs in 3.3 may be chosen anew in each step. Let the word be `n^- h n^+` followed by one more letter. If the letter is `X_kl(t)` with `k < l`, use 3.3. Let the letter be `X_(i+1,i)(t)`. Write `n^+ ~ v X_(i,i+1)(a)`, where `v` is a product of letters `X_kl` with `k < l` and `(k,l) != (i,i+1)`. With `u = 1 + at`, `t' = t/u`, `a' = a/u`, (3.1) gives

`n^+ X_(i+1,i)(t) ~ v X_(i+1,i)(t') h_i(a,t) X_(i,i+1)(a')`.

- Moving `X_(i+1,i)(t')` to the left through `v` changes `v` to a product `v'` of letters of the same kind. New letters appear only for `X_il`, `l > i+1`, namely `X_(i+1,l)`, and for `X_(k,i+1)`, `k < i`, namely `X_ki`.
- By the first case of (3.2), `v' h_i(a,t) ~ h_i(a,t) v''` with `v''` of the same kind.
- By (3.2), `h X_(i+1,i)(t') ~ X_(i+1,i)(t'') h` with `t'' in J`. The second case of (3.2) is needed here, and it applies because `t' in J`.

So the new word is `~ (n^- X_(i+1,i)(t'')) (h h_i(a,t)) (v'' X_(i,i+1)(a'))`, and the last factor is brought to normal form.

**3.5. Deep letters.** A letter `X_kl(t)` with `t in q^(2(d-1)) R_1` is `~` a bounded product of letters as in (3.3). This is clear for `k < l`. If `k > l` and `m = k - l <= d - 1`, write `t = q^(2(m-1)) s` with `s in J`. Then

`X_kl(t) ~ [X_(k,k-1)(q^2), [X_(k-1,k-2)(q^2), ... [X_(l+2,l+1)(q^2), X_(l+1,l)(s)] ... ]]`.

**3.6. End of the proof.** By 3.5 and (3.3), `w_1 ~ n^- h n^+`. Its matrix value is 1. So the matrix of `n^- h` is lower triangular and equal to the inverse of the matrix of `n^+`, which is upper unitriangular. Hence `n^+` has matrix 1, and then `n^-` and `h` have matrix 1 as well, because one is unitriangular and the other diagonal. By 3.3, `n^+ ~ 1` and `n^- ~ 1`, so `w_1 ~ h`. Now `h` is a bounded product of elements `h_i(a,b)`, and the product of their diagonal matrices is 1. Applying (3.2) to one factor after the other gives `h X_kl(t) h^(-1) ~ X_kl(t)` for `t in J` and all `k != l`. This is `[w_1, X_kl(t)] ~ 1`. QED
