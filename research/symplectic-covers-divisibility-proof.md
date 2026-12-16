---
rg: 2
id: symplectic-covers-divisibility-proof
kind: route
title: Finite cyclic radicals carry the order of z squared, and k diagonal blocks multiply the class of the cover by k
target: symplectic-covers-are-ordered-by-divisibility
requires:
  - imitation-order-carries-the-sofic-radical
  - central-extensions-sofic-iff-virtually-split
  - deligne-covers-of-sp2g-z-have-finite-residual-2z
  - deligne-cover-hyperlinearity-is-monotone-in-genus
---

We write `z` for the generator of the centre in each genus; the block embeddings respect it (`deligne-cover-hyperlinearity-is-monotone-in-genus`, item 1). We allow `m = oo` for `E_g` itself, with `z^oo = 1` read as no relation.

**Part 1.** Let `g` be finite. By Thom, end of Section 5.2, every homomorphism from `E_g` to a sofic group is trivial on `z^2`, and `E_g/<z^2> = E_(g,2)` is residually finite. A homomorphism from `E_(g,m)` to a sofic group can be composed with `E_g -> E_(g,m)`, so it is trivial on `z^2`. The quotient `E_(g,m)/<z^2>` is `E_(g,1)` or `E_(g,2)`, so it is residually finite. So `<z^2>` is the sofic radical, for `1 <= m <= oo`. (For `m >= 3` this is also item 2 of `central-extensions-sofic-iff-virtually-split` together with `deligne-covers-of-sp2g-z-have-finite-residual-2z`.)

Let `g = oo`. A homomorphism from `E_(oo,m)` to a sofic group is trivial on `z^2`, by restriction to some finite genus. The quotient by `<z^2>` is the union of the groups `E_(g,1)` or `E_(g,2)`, which are residually finite by the case of finite `g`. A union of an ascending chain of sofic groups is sofic. So the radical is `<z^2>`.

**An upper bound for all genera.** For every `h >= 1`, also `h = oo`, and `1 <= n <= oo`, the sofic radical of `E_(h,n)` is contained in `<z^2>`. For `2 <= h < oo` the quotient by `<z^2>` is `E_(h,1)` or `E_(h,2)`, which are residually finite by Deligne's theorem. For `h = oo` it is an ascending union of such groups. For `h = 1` the group `E_(1,n)` is a central extension of the virtually free group `SL(2,Z)`, so it has a subgroup of finite index that is the product of a free group and a cyclic group, and it is sofic.

**Parts 2 and 5.** Let `E_(g,m) <= E_(h,n)` with `g >= 5`. By Theorem 2, part 2, of `imitation-order-carries-the-sofic-radical` each element `!= 1` of the first radical survives in a homomorphism to an ultrapower of the second radical `C`. Let `n` be finite, so `C` is a cyclic group whose order divides `n'`, and it is equal to its ultrapower. If the first radical is infinite cyclic with generator `r`, then the `n'`-th power of `r` cannot survive. So `m` is finite. Let `p^k` with `k >= 1` be a power of a prime that divides `m'`, and let `r` in the first radical have order `p^k`. As `r^(p^(k-1))` survives, the image of
`r` has order `p^k`, so `p^k` divides `n'`. Hence `m'` divides `n'`. If `n = oo` and `m` is finite with `m >= 3`, then the first radical contains an element `!= 1` of finite order, while `C` is trivial or infinite cyclic, so its ultrapower is torsion-free. So this is impossible.

**Part 3.** Let `k = n/m`. The group `Sp(2gk,R)` contains `k` commuting copies of `Sp(2g,R)`, as blocks. Let `f_1, ..., f_k` be the embeddings of the universal cover of `Sp(2g,R)` into the one of `Sp(2gk,R)` that lift them. Each is conjugate to a composition of standard block embeddings by an element that permutes the symplectic planes; this element lies in the connected group `Sp(2gk,R)`, and conjugation fixes the centre. So `f_j(z) = z` for all `j`. The images of `f_i` and `f_j` commute for `i != j`: commutators of elements of the two images lie in the discrete
centre, depend continuously on the elements, and are `1` at the identity. So `f(e) = f_1(e) ... f_k(e)` is a homomorphism. It covers the diagonal embedding, which maps `Sp(2g,Z)` to `Sp(2gk,Z)`. So it maps `E_g` to `E_(gk)`, and `f(z) = z^k`. If `f(e)` is in `<z^n>`, then `e` maps to `1` in `Sp(2g,Z)`, so `e = z^j`, and `n` divides `kj`, so `m` divides `j`. Hence `f` induces an injective homomorphism from `E_(g,m)` to `E_(gk,n)`.

**Part 4.** "Only if" is part 2. Let `m'` divide `n'`.

- *If `m` divides `n`:* every finite subset of `E_(oo,m)` lies in some `E_(g,m)`, which is a subgroup of `E_(gn/m,n)` and so of `E_(oo,n)`. So `E_(oo,m) <=_1 E_(oo,n)`.
- *Otherwise* `m` is even and `n` is odd. (If `m` is odd, then `m = m'` divides `n'`, which divides `n`. If both are even, then `m = 2m'` divides `2n' = n`.) So `m = 2m'`, where `m'` divides `n`, and `m'` is odd. An element of `<z>` that is trivial in `E_(oo,2)` and in `E_(oo,m')` is trivial in `E_(oo,m)`. So `E_(oo,m)` is a subgroup of `E_(oo,2) x E_(oo,m')`. The first factor `K` is sofic, since it is the union of the groups `E_(g,2)`, which are residually finite by Deligne's theorem. For a sofic group `K` and any group `L`, `K x L <=_1 L`: if `s : K -> Sym(V)` is a permutation model, let `(a, l)` act on
  `V` by `s(a)` with the label `l` at every point. If `a != 1`, almost all points are moved, and if `a = 1` and `l != 1`, the label is not `1` at any point that is fixed. (Take `s(1) = 1`.) So `E_(oo,m) <=_1 E_(oo,m')`, and `E_(oo,m') <=_1 E_(oo,n)` by the first case. QED
