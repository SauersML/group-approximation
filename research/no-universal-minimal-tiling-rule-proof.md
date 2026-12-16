---
rg: 2
id: no-universal-minimal-tiling-rule-proof
kind: route
title: The images of a minimal computable action can be listed with all their words; build a minimal subshift that is not on the list
target: no-universal-minimal-tiling-rule
requires: []
---

`G` acts on functions on `G` by `(g x)(k) = x(g^-1 k)`, and on functions on `G x N` by `(g x)(k, n) = x(g^-1 k, n)`. The shift `σ` acts on `{0,1}^Z` by `(σ s)(n) = s(n - 1)`. A *clopen* set in `{0,1}^(G x N)` is a finite union of cylinders. If `A` is a finite word, `A^m` is the word `A A ... A` (`m` times), and `|A|` is its length.

## 1. Theorem 2

Let `G` be a finitely generated group with decidable word problem, `t` in `G`, and `M` a minimal computable action of `G` on a space of dimension zero. So we may assume that `M` is a closed invariant set in `{0,1}^(G x N)` and that a program lists cylinders whose union is the complement of `M`.

*One can decide whether a clopen set `V` meets `M`.* If it does not, then finitely many of the listed cylinders cover `V`, and a program finds this out. If it does, then finitely many translates of `V` by elements of `G` cover `M`, because `M` is minimal and compact. Then the complement of the union of these translates is a clopen set that does not meet `M`, and a program finds this out too.

*The maps.* For a clopen set `D` and `u` in `M` let `f_D(u)` be the point of `{0,1}^Z` with the value 1 at `n` if `t^-n u` is in `D`, and 0 otherwise. Then `f_D(t u) = σ f_D(u)`. Every continuous map `f: M -> {0,1}^Z` with `f(t u) = σ f(u)` is some `f_D`: choose `D` such that for `u` in `M`: `f(u)(0) = 1` if and only if `u` is in `D`. Let `W(D)` be the set of all finite words that occur in the points `f_D(u)`, `u` in `M`. One can decide whether a word is in `W(D)`, because this asks whether a certain clopen set meets `M`. Let `D_1, D_2, ...` be a computable list of all clopen sets.

*The construction.* We build words `A_i`, `B_i` in the letters 0 and 1, different and of the same length. Let `A_1 = 0` and `B_1 = 1`. If `A = A_i` and `B = B_i` are given, decide whether `A^13` is in `W(D_i)`.

```text
If A^13 is not in W(D_i):    A_(i+1) = A A B B A A^13 A,    B_(i+1) = A A B B A A^13 B.
If A^13 is in W(D_i):        A_(i+1) = A A B B A A,         B_(i+1) = A A B B A B.
```

Let `S` be the set of all `x` in `{0,1}^Z` that are, for every `i`, a product of words `A_i` and `B_i`, infinite in both directions. This set is closed and invariant under `σ`. It is not empty: `A_(i+1)` and `B_(i+1)` are products of words `A_i` and `B_i`, so `S` is the common part of a decreasing sequence of compact sets that are not empty. And a program can list cylinders whose union is the complement. So `S` is a computable subshift.

*`S` is minimal.* Let `v` be a word that occurs in a point of `S`, and choose `i` such that `|A_i|` is at least the length of `v`. Then `v` occurs in one of the words `A_i A_i`, `A_i B_i`, `B_i B_i`, `B_i A_i`. All four occur in `A_i A_i B_i B_i A_i`, so in `A_(i+1)` and in `B_(i+1)`, and one of these two occurs in every point of `S`. So `v` occurs in every point of `S`.

*`S` is not an image of `M`.* Suppose that `f` is a continuous map from `M` onto `S` with `f(t u) = σ f(u)`. Then `f = f_D` with `D = D_i` for some `i`, and `W(D_i)` is the set of all words that occur in points of `S`. Let `A = A_i`, `B = B_i`.

If `A^13` is not in `W(D_i)`, then it occurs in `A_(i+1)` and in `B_(i+1)`, and so in points of `S`. This is a contradiction.

If `A^13` is in `W(D_i)`, then it occurs in a point `x` of `S`. This `x` is a product of the words `A A B B A A` and `A A B B A B`, which have the length `6 |A|`. A word of length `13 |A|` in `x` contains one of them completely. But in `A^13` any two letters at distance `|A|` are equal, so this holds in the word `A A B B A A` or `A A B B A B` too. So its second and its third part are equal, that is, `A = B`. This is a contradiction. ∎

## 2. Corollary for groups with a homomorphism onto Z

Let `π: G -> Z` be a homomorphism onto `Z`, and `t` in `G` with `π(t) = 1`. If `S` is a minimal computable subshift of `Z`, then the set `π*S` of all functions `g -> s(π(g))`, `s` in `S`, is a minimal computable subshift of `G`. The map `π*S -> S`, `x -> (x(t^n))_n`, is onto and carries `t` to `σ`. So if `M` covers `π*S`, there is a map from `M` onto `S` that carries `t` to `σ`. By Theorem 2 this is not possible for all `S`.

## 3. Theorem 1

*Dimension 1.* A minimal SFT on `Z` is one finite orbit: an SFT on `Z` that is not empty contains a periodic point, and its orbit is closed. A finite orbit with `n` points covers only finite orbits with at most `n` points. But for every `n` there is a minimal SFT on `Z` with `n` points.

*Dimension at least 2.* Let `d >= 2` and let `M` be a minimal computable action of `Z^d` on a space of dimension zero. (A minimal SFT is one.) Let `t` be the first basis vector, and let `S` be as in Theorem 2, for `G = Z^d`, `M` and `t`. By a theorem of B. Durand and A. Romashchenko (*The expressiveness of quasiperiodic and minimal shifts of finite type*, https://arxiv.org/abs/1802.01461v5, Theorem 7(a) and Definition 1) there is a minimal SFT `B` on `Z^2` and a map `p` of its colours to `{0, 1}` such that for every `x` in `B` the colour `p(x(i, j))` does not depend on `j`, the sequence `(p(x(i, 0)))_i` is in `S`, and every point of `S` is obtained in this way.

Let `B'` be the set of all colourings `(i_1, ..., i_d) -> x(i_1, i_2)` of `Z^d`, `x` in `B`. This is an SFT on `Z^d`: add to the rules of `B` that the colour does not change in the directions 3 to `d`. It is minimal, since `B` is. The map from `B'` to `S` that takes `x` to `(p(x(i, 0)))_i` is continuous, onto, and carries `t` to `σ`.

Now let `1 <= k <= d`, and suppose that there is a continuous map from `M` onto `B'` that respects the actions of the first `k` basis vectors. Then it respects `t`, and together with `B' -> S` it gives a continuous map from `M` onto `S` that carries `t` to `σ`. This contradicts the choice of `S`. For `k = d` this says that `M` does not cover `B'`. ∎

## Remark

Minimality of `M` is used only to decide whether a clopen set meets `M`. So Theorem 2 holds for every computable `M` on a space of dimension zero for which a program can decide this, with the same proof.
