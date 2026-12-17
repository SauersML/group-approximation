---
rg: 2
id: long-doubling-chains-keep-their-mark-in-matrices-proof
kind: route
title: "Cut the closed chain along the free group on two letters that don't touch, map both sides to amenable groups in which these letters generate the same lamplighter group Z wr Z, and glue"
target: long-doubling-chains-keep-their-mark-in-matrices
requires:
  - amenable-amalgams-have-mf-full-cstar
---

Notation as in the claim. Write `x = c_1`, and let `p` and `q` be the exponent sums of `a` and `b` in `v`. So `p` isn't 0.

## Part 1: finite-dimensional unitary representations

The image of a finitely generated group in `U(n)` is residually finite (Mal'cev), so finite quotients are enough. In a finite quotient each `c_i` with `i >= 1` is conjugate to its square, so its order is odd. The order of `a = c_0` is that of `b = c_L`. Suppose that `b` isn't 1, and let `r` be the smallest prime factor of its order. Conjugation by `c_(L-1)` squares `b`, and 2 isn't 1 modulo `r`. So the order of `c_(L-1)` has a common prime factor with the order of 2 modulo `r`, which divides `r - 1`. So it has a prime factor smaller than `r`. Go down the chain in the same way: the order of `c_0` has a prime factor smaller than `r`. But it is the order of `b`, a contradiction. So `b = 1` and `a = 1`. Then `c_1 = c_1^2`, so `c_1 = 1`, and so on.

## Part 2: a quotient that is MF

`E_L(v)` is the pushout of

`V = < c_1, ..., c_L | c_i c_(i+1) c_i^-1 = c_(i+1)^2 for 1 <= i < L >` and `V' = < a, s, b, x | a x a^-1 = x^2, s a s^-1 = b, s b s^-1 = v >`

over the free group on `x` and `b`: put the two presentations together. We give homomorphisms of `V` and `V'` to solvable groups. In both of them `x` and `b` generate a copy of `Z wr Z`, with `b` as the lamp at 0 and `x` as the shift. So `E_L(v)` maps to the amalgam of the two images over `Z wr Z`. The images are finitely generated, hence countable, and amenable, and they embed into the amalgam. By `amenable-amalgams-have-mf-full-cstar` the amalgam is an MF group. The image of `a` in the second group isn't 1.

**First side.** Let `P_1 = <c_1, c_2>` be the group `BS(1,2)`. For `i = 2, ..., L-1` let `c_i` act on `Z[1/2]` by multiplication by 2, induce this module from `<c_i>` to `P_(i-1)`, let `P_i` be the semidirect product of `P_(i-1)` with it, and let `c_(i+1)` be the number 1 in the summand of the coset `<c_i>`. Then `c_i c_(i+1) c_i^-1 = c_(i+1)^2`, and all `P_i` are solvable. No nonzero power of `x` is a power of `c_(L-1)`: for `L = 3` these two are the generators of `BS(1,2)`, and for `L > 3` the element `c_(L-1)` lies in the newest module, while `x` lies in `P_1`. So the powers of `x` lie in different cosets of `<c_(L-1)>`, the elements `x^k b x^-k` are independent, and `<x, b> = Z wr Z` as claimed.

**Second side.**

1. Let `K = Q^2` with the basis `w_1, w_2`. In `K` the letter `a` stands for `w_1` and `b` for `w_2`. Let `f` be the linear map with `f(w_1) = w_2` and `f(w_2) = p w_1 + q w_2`. Its determinant is `-p`, which isn't 0. Let `B` be the semidirect product of `K` with `<s>`, where `s` acts by `f`. In `B` we have `s a s^-1 = b` and `s b s^-1 = v(a,b)`.
2. Let `c` be the homomorphism from `K` to the positive real numbers with `c(a) = 2` and `c(b) = 1`. Let `M` be the direct sum of copies `R_j` of the real line, `j` in `Z`, where `s` takes `R_j` to `R_(j+1)` and `k` in `K` multiplies `R_j` by `c(f^-j(k))`. This is an action of `B`. Let `x` be the number 1 in `R_0`. In the semidirect product `M B` we have `a x a^-1 = x^2` and `b x b^-1 = x`.
3. Let `N_0 = Q w_1 + Q[R]`, where `Q[R]` has the basis `d_t`, `t` real, and identify `w_2` with `d_0`. So `K`, as a vector space, lies in `N_0`; write `W` for this copy. Let `u` in `R_0` move `d_t` to `d_(t+u)`, let `R_j` act trivially for `j` not 0, let `k` in `K` move `d_t` to `d_(c(k)t)`, and let all of them fix `w_1`. This is an action of `M K`, and `K` fixes `W` pointwise.
4. Let `N` be the group of all sequences `(n_j)`, `j` in `Z`, in `N_0`. Let `g` in `M K` act in place `j` as `s^-j g s^j`, and let `s` shift the places by one. This is an action of `M B`. For `w` in `W` let `i(w)` be the sequence with `f^-j(w)` in place `j`. Then `s i(w) = i(f(w))`, and `K` fixes `i(w)`.
5. The element `x` fixes `i(w_1)`: in a place `j` other than 0 it acts by an element of `R_(-j)`, that is, trivially, and in place 0 it fixes `w_1`. In place 0 the sequence `x^k i(w_2)` has the entry `d_k`. So the elements `x^k i(w_2)`, `k` in `Z`, are independent.
6. Map `V'` to the semidirect product of `N` with `M B` by `s -> s`, `x -> x`, and `k -> i(k) k` for `k = a, b`. Since `K` is abelian and fixes `i(W)`, the rule `k -> i(k) k` is a homomorphism on `K`, and by step 4 it is compatible with `s`. So `s a s^-1 = b` and `s b s^-1 = v` hold. By step 5 the element `i(a)` commutes with `x^2`, so `a x a^-1 = x^2` holds too.
7. The image of `b` is `i(w_2) b`. As `b` commutes with `x`, conjugation by `x^k` gives `(x^k i(w_2)) b`, and `b` fixes `x^k i(w_2)`. So these conjugates commute with one another, and they are independent by step 5. No nonzero power of `x` lies in the group that they generate, because the part of its elements in `M B` is a power of `b`. So `<x, b> = Z wr Z`, with `b` as the lamp and `x` as the shift.
8. The image of `a` is `i(w_1) a`, which isn't 1. The group is solvable. ∎
