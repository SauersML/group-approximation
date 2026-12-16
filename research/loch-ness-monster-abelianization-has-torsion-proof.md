---
rg: 2
id: loch-ness-monster-abelianization-has-torsion-proof
kind: route
title: "Patterns with values in a free group, and solutions of a^2 b^2 c^2 d^2 = 1 for which abcd needs many commutators"
target: loch-ness-monster-abelianization-has-torsion
requires:
  - loch-ness-monster-group-maps-onto-every-finite-group
---

This continues the proof pages `loch-ness-monster-group-has-index-two-subgroups-proof`, called [I2], and `loch-ness-monster-group-maps-onto-every-finite-group-proof`, called [FQ]. We use their arguments, not only their theorems. `L` is the surface of infinite genus with one end, `p` a point of `L`, `L* = L - {p}`, `H = Map(L*)`; as in [I2] all mapping classes preserve the orientation. `F` is the free group with basis `s_1, s_2`. In a group, `cl(x)` is the smallest number of commutators whose product is `x`, and infinite if there is none. We write `[y,z] = y z y^-1 z^-1`.

**Plan.** If `a_1^2 a_2^2 a_3^2 a_4^2 = 1` in some group, then `x = a_1 a_2 a_3 a_4` satisfies `2[x] = 0` in the abelianization. In the free group `F` such an `x` is a product of commutators, but there is no bound for their number (section 1). We put such solutions into the rings `B_k` of [I2], with worse and worse `x` for growing `k`. The infinite product `xi` still satisfies `2[xi] = 0`. To see that `[xi]` is not 0, we construct for each ring a map `Q : H -> F` that respects products up to a bounded number of commutators (sections 2 and 3). If `xi` were a product of `N` commutators, then so would be each `x`, up to a constant factor (section 4).

## 1. Free groups

**Lemma 1.** *For every `n` there are `a_1, ..., a_4 in F` with `a_1^2 a_2^2 a_3^2 a_4^2 = 1` and `cl(a_1 a_2 a_3 a_4) > n`.*

*Proof.* Suppose that `cl(a_1 a_2 a_3 a_4) <= n` for all solutions in `F`. Then the following first-order sentence is true in `F`:

    for all x_1,...,x_4 with x_1^2 x_2^2 x_3^2 x_4^2 = 1 there are y_1, z_1, ..., y_n, z_n
    with x_1 x_2 x_3 x_4 = [y_1,z_1] [y_2,z_2] ... [y_n,z_n].

Let `D = < x_1,...,x_4 | x_1^2 x_2^2 x_3^2 x_4^2 >`. This is the fundamental group of the closed non-orientable surface with Euler characteristic -2. It is elementarily equivalent to `F`: the same first-order sentences are true in both (Guirardel, Levitt and Sklinos, *Towers and the first-order theory of hyperbolic groups*, [arXiv:2007.14148](https://arxiv.org/abs/2007.14148), Example 7.5: this holds for all closed surfaces with Euler characteristic at most -2). So the sentence is true in `D`. For the generators of `D` it says that `x_1 x_2 x_3 x_4` is in `[D,D]`. But the abelianization of `D` is `Z^4 / Z(2,2,2,2)`, and `(1,1,1,1)` is not 0 there. A contradiction. QED

*Remark on the source.* This uses the solution of Tarski's problem by Sela, and by Kharlampovich and Myasnikov, as a black box. The lemma also follows from Theorems 2 and 3 of Kharlampovich and Myasnikov, *Implicit function theorem over free groups*, J. Algebra 290 (2005), [arXiv:math/0312509v2](https://arxiv.org/abs/math/0312509v2). But there the non-orientable case, which we need, is only sketched (section 7.5). The lemma gives no explicit solutions, and we do not know a direct proof.

*The lemma is not new.* Bartholdi, Fialkovski and Ivanov, *On commutator length in free groups*, [arXiv:1504.04261v5](https://arxiv.org/abs/1504.04261v5), section 1.2, state that there are `w_n in [F,F]` with `cl(w_n)` unbounded and `cl(w_n^2)` bounded, and that equivalently the infinite product of copies of `F` has an element of order 2 in its abelianization. They credit this to Kharlampovich and Myasnikov, *Implicit function theorem over free groups and genus problem* (2001), Theorem 3, which we have not opened. In section 3.2 they show `cl(w^2) <= 2` for `w = a_1 a_2 a_3 a_4` and every solution of our equation, and they give an explicit word of length 64 with `cl(w) = 3` and `cl(w^2) = 2`.

Each such `x = a_1 a_2 a_3 a_4` is in `[F,F]`, since `2x = 0` in `F/[F,F] = Z^2`.

**Lemma 2.** *Let `c in [F,F]` be a product of `r` conjugates of elements of `{s_1, s_1^-1, s_2, s_2^-1}`. Then `cl(c) <= 2r`.*

*Proof.* A conjugate of a letter `w` is `w` times one commutator. Moving the commutators to the right, where they are replaced by conjugates, we get `c = w_1 ... w_r c'` with letters `w_i` and `cl(c') <= r`. The word `w_1 ... w_r` is in `[F,F]`, so each letter occurs as often as its inverse. If it is not empty, some cyclic conjugate has the form `w A w^-1 B = [w,A] A B`. By induction `cl(w_1 ... w_r) <= r`. QED

## 2. Four quasi-lines in one ring

Fix `k` and let `B = B_k`, `Gamma`, `v` be as in [I2]. Choose pseudo-Anosov elements `phi_0, ..., phi_3` of `Map(B)` that are pairwise non-commensurable in `Gamma`, with `E(phi_i) = <phi_i> x K`, as in section 1 of [FQ]. Let `A_i = E(phi_i) v` and let `AA` be the set of all `h A_i`, `h in H`, `0 <= i <= 3`. As in [FQ] we have projections `pi_W(X)` and a number `theta` with (S1), (S2), (S3), at most 6 bad `W` for a triple (Lemma 3 of [I2]), and the total order `->` on `M(X,Z)`, the finite set of all `W` different from `X, Z` with `d_W(X,Z) > 2 theta` (Lemmas A and B of [FQ]).

**Numbers.** Let `R >= 2 theta` be at least as large as all `d_W(A_i,A_j)`, `i != j`, `W` different from both. For `i != j` put `S_(i,j) = pi_(A_i)(A_j)`. Let `C` be such that `K` moves the points of `A_1, A_2, A_3` by at most `C`. Let `R'` be at least as large as `R + C` and as all `diam(S_(i,j) u S_(i,l))`. Choose `m > 0` such that for `i = 1, 2, 3`

- (a) `diam( S_(i,j) u phi_i^m S_(i,l) ) > R` for all `j, l` different from `i`;
- (b) `phi_i^(2m)` moves each point of `A_i` by more than `2R' + 6C`.

**Values.** Put `s_3 = 1 in F`. Let `W in H A_i`, `i = 1, 2, 3`, and let `S, T` be subsets of `W`. Put

- `r_W(S,T) = s_i` if there are `h in H` and `j, l != i` with `W = h A_i`, `S = h S_(i,j)`, `T = h phi_i^m S_(i,l)`;
- `r_W(S,T) = s_i^-1` if this holds for `(T,S)` in place of `(S,T)`;
- `r_W(S,T) = 1` otherwise, and for all `W in H A_0`.

The first two cases exclude each other. For suppose that `S = h S_(i,j)`, `T = h phi_i^m S_(i,l)` and `T = h' S_(i,j')`, `S = h' phi_i^m S_(i,l')`. Then `h^-1 h'` preserves `A_i` and acts on it as `phi_i^s kappa` with `kappa in K`, and

    phi_i^(s+m) kappa S_(i,l') = S_(i,j),   phi_i^(s-m) kappa S_(i,j') = S_(i,l).

By the choice of `R'` and `C` there is a point of `A_i` that `phi_i^(s+m)` moves by at most `R' + C`, and a point that `phi_i^(s-m)` moves by at most `R' + C`. Every point of `A_i` has the form `phi_i^t kappa' v` with `kappa' in K`, and `K` commutes with `phi_i`; so a power of `phi_i` moves all points of `A_i` by the same amount up to `2C`. So both elements move every point by at most `R' + 3C`, and `phi_i^(2m)` moves every point by at most `2R' + 6C`, against (b).

We have `r_W(T,S) = r_W(S,T)^-1` and `r_(hW)(hS,hT) = r_W(S,T)`. If one of the first two cases holds, then `diam(S u T) > R >= 2 theta`.

**The map `Q`.** For `X != Z` in `H A_0` let `P(X,Z) in F` be the product of all `r_W(pi_W(X), pi_W(Z))`, `W in M(X,Z)`, in the order of `M(X,Z)`; and `P(X,X) = 1`. Let `Q(h) = P(A_0, hA_0)`. Then `P(hX,hZ) = P(X,Z)` and `P(Z,X) = P(X,Z)^-1`, so `Q(h^-1) = Q(h)^-1`.

Let `C_r` be the set of all products of at most `r` conjugates of `s_1, s_1^-1, s_2, s_2^-1` in `F`. It is invariant under conjugation and inversion, and `C_r C_t` is contained in `C_(r+t)`.

**Lemma 3.** *`Q(ab)` lies in `Q(a) Q(b) C_18` for all `a, b in H`.*

*Proof.* We show that `P(X,Z)` lies in `P(X,Y) P(Y,Z) C_18` for `X, Y, Z in H A_0`, and apply it to `A_0, aA_0, abA_0`. If two of the three are equal, there is no error. Otherwise leave out the values of the at most 6 bad `W` in each of the three products. Leaving out one factor `r` changes a product `u r v = u v (v^-1 r v)` by a conjugate of `r`. So each of the three products changes by an element of `C_6`. The products that remain are `alpha beta` for `(X,Y)`, `beta^-1 zeta` for `(Y,Z)` and `alpha zeta` for `(X,Z)`; this is the proof of Lemma D of [FQ], which uses only that the values lie in a group, that they are inverted when `S` and `T` are exchanged, and that they are 1 if `diam(S u T) <= 2 theta`. So `P(X,Y) P(Y,Z)` lies in `alpha zeta C_12` and `P(X,Z)` in `alpha zeta C_6`. QED

**Lemma 4.** *If `h` is a product of `N >= 1` commutators in `H` and `Q(h)` is in `[F,F]`, then `cl(Q(h)) <= 145 N`.*

*Proof.* By Lemma 3 `Q([y,z])` lies in `[Q(y),Q(z)] C_54`, since three multiplications are used. For a product of `N` commutators there are `N - 1` further multiplications. So `Q(h)` is a product of `N` commutators and an element of `C_(54N + 18(N-1))`, which is contained in `C_(72N)`. This element is in `[F,F]`, because `Q(h)` is. By Lemma 2 its commutator length is at most `144 N`. QED

## 3. `Q` recovers the elements of a free group in the ring

Let `f : F -> Map(B)` be the homomorphism with

    f(s_1) = phi_1^m phi_3^m,   f(s_2) = phi_2^m phi_3^m.

Extend the elements `f(x)` by the identity to `L*`.

**Lemma 5.** *Let `x in F`, and let `e in H` be the identity on `B`. Then `Q(f(x) e) = x`.*

*Proof.* `e` acts trivially on `C(B)`, so `e A_0 = A_0` and `Q(f(x)e) = Q(f(x))`. Let `x != 1`. Write `x` as a reduced word in `s_1, s_2`, insert `f(s_1)` and `f(s_2)`, and cancel. At a place `s_i s_j^-1`, `i != j`, the factors `phi_3^m phi_3^-m` cancel, and nothing else cancels. So

    f(x) = phi_(i_1)^(e_1 m) phi_(i_2)^(e_2 m) ... phi_(i_l)^(e_l m),   e_j = 1 or -1,   i_j != i_(j+1),

and `x = s_(i_1)^(e_1) ... s_(i_l)^(e_l)` with `s_3 = 1`. Put `i_0 = i_(l+1) = 0`, let `u_j` be the product of the first `j` factors of `f(x)`, `X_j = u_j A_(i_j)` for `0 <= j <= l`, and `X_(l+1) = f(x) A_0`. As in Lemma 5 of [I2], with `q = i_j` and `e = e_j`, for `1 <= j <= l`

    (X_j, X_(j+1)) = u_j (A_(i_j), A_(i_(j+1))),
    pi_(X_j)(X_(j-1)) = u_(j-1) S_(q, i_(j-1)),   pi_(X_j)(X_(j+1)) = u_(j-1) phi_q^(e m) S_(q, i_(j+1)).

The diameter of the union of the last two sets is larger than `R`, by (a). For `e = -1` this is seen after applying `phi_q^m`. So the induction in Lemma 5 of [I2] works: the `X_i` with `i < j` have the same projection to `X_j` as `X_(j-1)`, and those with `i > j` the same as `X_(j+1)`. It starts because neighbours `X_j, X_(j+1)` lie in different orbits. It also shows that all `X_j` are different, in particular `X_0 != X_(l+1)`, so that the order on `M(X_0, X_(l+1))` is defined. This gives:

- `X_j` is in `M(X_0, X_(l+1))` for `1 <= j <= l`, and its value is `s_q` for `e = 1`. For `e = -1` it is `s_q^-1`: with `h = u_(j-1) phi_q^-m` the two sets are `h phi_q^m S_(q, i_(j-1))` and `h S_(q, i_(j+1))`.
- `X_1 -> X_2 -> ... -> X_l`, directly from the definition of the order.
- Every other `W in M(X_0, X_(l+1))` satisfies `d_W(X_0, X_(l+1)) = d_W(X_j, X_(j+1)) <= R` for some `j`, so its value is 1.

So the product is `s_(i_1)^(e_1) ... s_(i_l)^(e_l) = x`. QED

## 4. The element of order 2

For every `k >= 1` we now have `f_k : F -> Map(B_k)` and `Q^k : H -> F` with Lemmas 3, 4, 5. The numbers 18 and 145 do not depend on `k`. By Lemma 1 choose `a_(1,k), ..., a_(4,k) in F` with

    a_(1,k)^2 a_(2,k)^2 a_(3,k)^2 a_(4,k)^2 = 1,   x_k = a_(1,k) a_(2,k) a_(3,k) a_(4,k),   cl(x_k) > 145 k.

Let `I` be an infinite set of positive integers. The rings are disjoint and leave every compact set, so the product `alpha_i` of all `f_k(a_(i,k))`, `k in I`, is a homeomorphism of `L*`. Let `xi_I = alpha_1 alpha_2 alpha_3 alpha_4`; it is the product of all `f_k(x_k)`, `k in I`. Since `alpha_1^2 alpha_2^2 alpha_3^2 alpha_4^2 = 1`, we have `2 [xi_I] = 0` in the abelianization of `H`, and also in that of `Map(L)`.

**Lemma 6.** *Let `I_1, ..., I_t`, `t >= 1`, be different infinite sets of positive integers, any two with finite intersection, and let `g in H` have compact support in `L`. Then the image of `xi_(I_1) ... xi_(I_t) g` in `Map(L)` is not a product of commutators.*

*Proof.* Suppose that it is a product of `N >= 1` commutators. The kernel of `H -> Map(L)` consists of pushes of `p` around loops, and they have compact support in `L`. So for some such push `g'` the element `h = xi_(I_1) ... xi_(I_t) g g'` is a product of `N` commutators in `H`. Now `N`, `g` and `g'` are fixed. Choose `k in I_1`, `k >= N`, outside `I_2, ..., I_t`, and so large that `g` and `g'` are the identity on `B_k`. Then `h = f_k(x_k) e` with `e` the identity on `B_k`. By Lemma 5 `Q^k(h) = x_k`, which is in `[F,F]`. By Lemma 4 `cl(x_k) <= 145 N <= 145 k`, a contradiction. QED

The order of the choices matters. In `Map(L)` a single `f_k(x_k)` is a product of a bounded number of commutators, with a bound that does not depend on `k`, because a compact part of `L` can be moved off itself again and again. Only the infinite product is not a product of commutators.

So `[xi_I]` has order exactly 2 in the abelianization of `Map(L)`. There are `2^(aleph_0)` infinite sets of integers such that any two have finite intersection. By Lemma 6 with `g = 1` the classes `[xi_I]` of these sets are linearly independent over the field with two elements. And no nontrivial finite sum of them is the class of a mapping class with compact support. The same proof, without `g'`, works for `L*`. QED

## 5. A stronger statement

Let `F^oo` be the product of countably many copies of `F`, one for each `k >= 1`, and let `KK` be the kernel of the natural map from the abelianization of `F^oo` to the product of the abelianizations of the factors. So `KK` is the group of all sequences `(x_k)` with `x_k in [F,F]`, modulo the sequences for which `cl(x_k)` is bounded. Let `f : F^oo -> Map(L)` map `(x_k)` to the infinite product of all `f_k(x_k)`. This is a homomorphism, since the rings are disjoint.

**Proposition.** *`f` induces an injective homomorphism from `KK` to the abelianization of `Map(L)`. Only 0 in its image is the class of a mapping class with compact support. `KK` contains all elements of finite order of the abelianization of `F^oo`.*

*Proof.* Let all `x_k` be in `[F,F]`, let `g in H` have compact support in `L`, and suppose that `f(x) g` is a product of `N >= 1` commutators in `Map(L)`. As in Lemma 6 there is a push `g'` such that the product of all `f_k(x_k)`, times `g g'`, is a product of `N` commutators in `H`. For all `k` above some `k_0` the elements `g` and `g'` are the identity on `B_k`. For these `k` Lemma 5 gives the value `x_k` for `Q^k`, and `cl(x_k) <= 145 N` by Lemma 4. The finitely many numbers `cl(x_k)`, `k <= k_0`, are finite. So `cl(x_k)` is bounded, and `x` is a product of finitely many commutators in `F^oo`. With `g = 1` this is injectivity; in general it is the second statement. The last statement holds because the product of the groups `F/[F,F] = Z^2` has no elements of finite order. QED

This was suggested by another agent of the project after the review of sections 1 to 4, and checked by the author of this page. The reader of the review has not seen it.
