---
rg: 2
id: nested-centralizers-lift-through-finite-kernels-proof
kind: route
title: Crossed homomorphisms from a finitely generated group to a finite group form a finite set
target: nested-centralizers-lift-through-finite-kernels
requires: []
---

## 1. The algebraic part

Put `A_n = t^(-n) A t^n` for `n >= 0`. From `t A t^(-1) <= A` we get `A_n <= A_(n+1)`. Let `B` be the union of the `A_n`. For `a` in `B` put `f(a) = z a z^(-1) a^(-1)`. By hypothesis `f(a)` is in `N`. Moreover

`f(ab) = z a b z^(-1) b^(-1) a^(-1) = f(a) * a f(b) a^(-1)`,

so `f` is a crossed homomorphism from `B` to `N`, where `B` acts on `N` by conjugation. We must show that `f` is the constant `1`. It is `1` on `A_0 = A`.

Let `Z_n` be the set of crossed homomorphisms from `A_n` to `N`. It is finite, since a crossed homomorphism is determined by its values on a finite generating set of `A_n`. Let `1` also denote the constant map. For `u` in `Z_n` define `T u` in `Z_(n+1)` by `(T u)(x) = t^(-1) u(t x t^(-1)) t`. This makes sense since `t A_(n+1) t^(-1) = A_n` and `N` is normal, and
`T` is a bijection from `Z_n` to `Z_(n+1)` with `T 1 = 1`. It commutes with restriction: for `u` in `Z_(n+1)`, the restriction of `T u` from `A_(n+2)` to `A_(n+1)` is `T` of the restriction of `u` from `A_(n+1)` to `A_n`.

Define `R : Z_0 -> Z_0` by `R u =` the restriction of `T u` to `A_0`. Put `u_n = T^(-n)(f restricted to A_n)` in `Z_0`. Since `f` on `A_n` is the restriction of `f` on `A_(n+1)`, and `T^(-n)` commutes with restriction, `u_n = R u_(n+1)`. So every `u_n` lies in the intersection `Z'` of the sets `R^k(Z_0)`, `k >= 0`. As `Z_0` is finite, `R` maps `Z'` onto `Z'`, so `R` is injective on `Z'`. Also `R 1 = 1`, so `1` is in `Z'`.

Now `u_0 = 1`. If `u_n = 1`, then `R u_(n+1) = 1 = R 1` with both `u_(n+1)` and `1` in `Z'`, so `u_(n+1) = 1`. By induction all `u_n` are `1`, so `f = 1` on every `A_n`. This proves the algebraic part.

## 2. The statement

Bars denote images in `G/N`. `Pbar` and `Abar` have property (T), and `Abar` is infranormal in `Pbar`, since compressors go to compressors. Let `s` be a sofic representation of `G/N` in a universal sofic group `S`; its restriction to `Pbar` is a sofic representation of `Pbar`. Kun and Thom, https://arxiv.org/abs/2608.06222, Theorem 4.1, states: *if `Gamma` is
infranormal in `H`, both with property (T), and `s : H -> S` is a sofic representation, then the centralizer of `s(Gamma)` in `S` is normalized by `s(H)`.* Intersecting with the image of `G/N`, on which `s` is injective, we find that `Pbar` normalizes the centralizer of `Abar` in `G/N`.

Let `z` be in `C_G(A)` and let `t` be a compressor. Then `zbar` centralizes `Abar`, and so does `tbar^n zbar tbar^(-n)`. Hence `zbar` centralizes `tbar^(-n) Abar tbar^n` for every `n >= 0`. Since `A` has property (T) it is finitely generated. By the algebraic part `z` centralizes `t^(-1) A t`. So `C_G(A) <= C_G(t^(-1) A t)`. The reverse inclusion holds since `A <= t^(-1) A t`. So
`C_G(A) = C_G(t^(-1) A t) = t^(-1) C_G(A) t`: the compressor `t` normalizes `C_G(A)`. The compressors generate `P`. QED
