---
rg: 2
id: countable-ultraproduct-images-obey-finite-counting-proof
kind: route
title: "If preimages of finite sets can always be made smaller, an endless list of equations avoids every element of a countable group"
target: countable-ultraproduct-images-obey-finite-counting
requires: []
---

Notation. `C(b)` is the centralizer of `b`. An *image* is a homomorphic image of an ultraproduct of groups with respect to an ultrafilter that is not countably complete, for example of a nonprincipal ultraproduct of a countable family of groups. "Countable" includes finite. For a group `G` and `k >= 1`, a *word map* `w : G^k -> G^k` is given by `k` words in `k` unknowns with coefficients in `G`. Compositions of word maps are word maps. If `w` is a word map and `c in G^k`, then `wc` is the word map `v -> w(v) c`, with the product in each of the `k` places.

## 1. Two lemmas

**Lemma 1 (known).** Let `G` be an image, and let `w_0, w_1, w_2, ...` be word maps from `G^k` to `G^k`. Then there are `h_0, h_1, h_2, ... in G^k` with `h_n = w_n(h_(n+1))` for all `n >= 0`.

Compare the *Higman-complete* groups of Herfort and Hojka: there `k = 1`, and each word has one coefficient. For ultraproducts this case is a lemma of Corson ([arXiv:2503.09228](https://arxiv.org/abs/2503.09228)); the proof is the same.

*Proof.* Let `P` be the ultraproduct of the groups `G_i`, `i in I`, with respect to `U`, and let `f : P -> G` be onto. Since `U` is not countably complete, there are sets `A_0, A_1, A_2, ...` in `U`, each contained in the one before, with empty intersection. (If `V_0, V_1, ...` are in `U` and their intersection `V` is not, let `A_n` be the intersection of `V_0, ..., V_n` without `V`.) Choose preimages in `P` of the coefficients of all `w_n`, and functions on `I` that represent them. This gives word maps `w_(n,i)` of `G_i`. Let `y_n(i) = 1` if `i` is not in `A_n`, and `y_n(i) = w_(n,i)(y_(n+1)(i))` if `i` is in `A_n`. This is a definition, because every `i` lies in only finitely many `A_n`. Let `y_n in P^k` be the class of this function. Since `A_n` is in `U`, the elements `h_n = f(y_n)` are as claimed. QED

**Lemma 2.** Let `G` be a countable group, `k >= 1`, and `T` a set of word maps from `G^k` to `G^k` such that every point has only finitely many preimages under each `w in T`. Suppose that for every finite nonempty set `F` in `G^k` there is a `w in T` with

    |w^-1(F)| < |F|.

Then `G` is not an image.

*Proof.* Let `g_0, g_1, g_2, ...` be a list of all elements of `G^k`. We choose word maps `w_0, w_1, w_2, ...` in `T`, one after the other, such that for every `i` some composition `u_i = w_0 w_1 ... w_(n_i - 1)`, `n_i >= 1`, does not take the value `g_i`. Suppose that this is done for all numbers less than `i`, and let `u` be the composition of all maps chosen so far. (For `i = 0` start with any map in `T`.) The set `F = u^-1(g_i)` is finite, because `u` is a composition of maps with finite fibres. If `F` is empty, take `u_i = u`. If not, choose `w in T` with `|w^-1(F)| < |F|` as the next map. Now the composition is `uw`, and `(uw)^-1(g_i) = w^-1(F)` has fewer elements than `F`. After finitely many steps no preimage of `g_i` is left. If the sequence of maps ends, because nothing more has to be done, continue it with any maps in `T`.

If `G` were an image, there would be `h_0, h_1, ...` as in Lemma 1. Then `h_0 = u_i(h_(n_i))`, so `h_0` is not `g_i`. This holds for all `i`, a contradiction. QED

## 2. The counting law

**Theorem 1.** Let `G` be a countable image and `k >= 1`. Let `w_1, ..., w_r` be word maps from `G^k` to `G^k`, and `l_1, ..., l_r > 0` real numbers such that

    s(x) = l_1 |w_1^-1(x)| + ... + l_r |w_r^-1(x)| <= 1      for all x in G^k.

Then `l_1 + ... + l_r <= 1`. If `l_1 + ... + l_r = 1`, then `s(x) = 1` for all `x in G^k`.

For a finite group this is clear: the sum of `s(x)` over all `x` is `(l_1 + ... + l_r) |G^k|`.

*Proof.* Let `l` be the sum of the `l_j`. Suppose that the theorem is false. Then `l > 1`, or `l = 1` and there is a `g in G^k` with `s(g) < 1`. Each point has at most `1/l_j` preimages under `w_j`. Let `T` be the set of all word maps `w_j c`, `j = 1, ..., r`, `c in G^k`. They have finite fibres too. We check the condition of Lemma 2. Let `F` be finite and not empty. If `l > 1`, let `c = 1`. If `l = 1`, choose `f in F` and let `c = g^-1 f`; then `F c^-1` contains `f f^-1 g = g`. We have `(w_j c)^-1(F) = w_j^-1(F c^-1)`, so

    l_1 |(w_1 c)^-1(F)| + ... + l_r |(w_r c)^-1(F)| = sum of s(x) over all x in F c^-1.

In both cases this is less than `l |F|`: if `l > 1`, it is at most `|F|`; if `l = 1`, it is less than `|F|`, because `s(g) < 1`. So there is a `j` with `|(w_j c)^-1(F)| < |F|`. By Lemma 2, `G` is not an image, a contradiction. QED

## 3. Consequences

Let `G` be a countable image.

**(3.1)** *Every injective word map from `G^k` to `G^k` is bijective.* This is Theorem 1 for `r = 1`, `l_1 = 1`.

**(3.2) The class inequality.** *Let `b_1, ..., b_r` be elements of `G`, all different from 1, no two of them conjugate, with finite centralizers. Then*

    1/|C(b_1)| + ... + 1/|C(b_r)| < 1.

Let `k = 1`, `w_j(v) = v^-1 b_j v` and `l_j = 1/|C(b_j)|`. If `x` is conjugate to `b_j`, then `w_j^-1(x)` is a coset of `C(b_j)`, and `x` is not conjugate to the others. So `s(x) = 1` if `x` is conjugate to one of the `b_j`, and `s(x) = 0` otherwise. In particular `s(1) = 0`. So by Theorem 1 the sum is not greater than 1 and not equal to 1.

For a finite group the sum over all conjugacy classes of elements different from 1 is `1 - 1/|G|`.

**(3.3) Free Burnside groups.** *Let `m >= 2`, and let `N` be divisible by an odd number `n >= 665`. The free Burnside group `B(m,N)` with `m` generators (`m` may be infinite) and exponent `N` is not an image.*

`B(m,N)` maps onto `B(2,n)`, and images of images are images. So let `B = B(2,n)`. By a theorem of Adian the centralizer of every element of `B` different from 1 is cyclic of order `n`. The quotient of `B` by its commutator subgroup is the direct product of two cyclic groups of order `n`. For each of its `n^2 - 1` elements different from 1 choose a preimage in `B`. No two of these are conjugate, and none is 1. The sum in (3.2) for these elements is `(n^2 - 1)/n >= 1`. So `B` is not an image. QED

**(3.4) Prime exponent.** *Let `p` be a prime, and `G` an infinite countable group of exponent `p` in which the centralizer of every element different from 1 has order `p`. If `G` is an image, then `G` has exactly `p` conjugacy classes: those of `1, x, x^2, ..., x^(p-1)`, for any `x != 1`.*

First, `x` and `x^i` are not conjugate for `1 < i < p`. Suppose `g x g^-1 = x^i`. Then `x = g^p x g^-p = x^(i^p)`, so `i^p = 1` modulo `p`, and so `i = 1` modulo `p`, because `i^p = i` modulo `p`. So the map that takes the class of `x` to the class of `x^i` is, for `i = 2, ..., p-1`, without fixed points on the classes of elements different from 1. So the number of these classes is infinite or a multiple of `p - 1`. By (3.2) it is less than `p`. So it is `p - 1`. QED

For example, let `G` be infinite, of exponent `p`, and such that all subgroups different from 1 and `G` have order `p` (the groups of Olshanskii, "Tarski monsters"). Then all centralizers in question have order `p`: if `C(x) = G`, take `y` outside the group generated by `x`; then `G` is generated by the commuting elements `x` and `y` of order `p`, so it is finite.

**(3.5) The bound 1 is right.** *For every `n >= 2` there is a countable infinite image in which the sum in (3.2) over all classes with finite centralizers is `1 - 1/n`.* Let `H` be the cyclic group of order `n`, generated by a primitive `n`-th root of unity `z`, let `Z[z]` be the ring generated by `z`, and `Q[z]` its field of fractions. `H` acts on both by multiplication. Let `G = Q[z] x| H`. The ultrapower `*Z` of the group `Z` with respect to a nonprincipal ultrafilter on the natural numbers has a homomorphism onto `Q`: the elements of `*Z` that are divisible by all natural numbers form a subgroup that is divisible, torsion-free and not 0 (it contains the class of the sequence `n!`), and a divisible subgroup is a direct summand. As `Z[z]` is a finitely generated free abelian group, `*(Z[z]) = Z[z] ⊗ *Z` maps onto `Z[z] ⊗ Q = Q[z]`, and this map commutes with `H`. So `*(Z[z] x| H) = *(Z[z]) x| H` maps onto `G`. An element of `G` in `Q[z]` has an infinite centralizer. Let `h in H`, `h != 1`. Since `1 - h` is invertible in the field `Q[z]`, all elements `(a,h)`, `a in Q[z]`, are conjugate to `(0,h)`, and the centralizer of `(0,h)` is `H`. So there are `n - 1` classes, each with a centralizer of order `n`.

**(3.6) Countability is needed.** The additive group of the `p`-adic integers is compact, so it is an image (Bergman). The map `x -> px` is injective and not onto.

**(3.7) What the law does not see.** Every locally finite group satisfies Theorem 1, whether it is an image or not: let `K` be a finite subgroup that contains all coefficients of the `w_j`. The `w_j` map `K^k` to itself, and the sum over all `x in K^k` of `s(x)`, with preimages counted in `K^k` only, is `(l_1 + ... + l_r) |K^k|`. If `s(x) < 1` for some `x`, choose `K` such that it contains the entries of `x`. For example, the direct sum of the cyclic groups of order `p`, one for each prime `p`, is not an image (Corson), and the law does not show it. So the law is a test for groups that are not locally finite. (Remark of the reader.)
