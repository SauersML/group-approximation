---
rg: 2
id: fp-group-isomorphic-to-its-direct-square-proof
kind: route
title: "In the group ring of a solvable matrix group set one central involution to -1; a second one then splits the ring into two copies of itself, and Steinberg groups turn this into groups"
target: fp-group-isomorphic-to-its-direct-square
requires: []
---

Notation: `[g,h] = g h g^-1 h^-1`. Rings are associative with 1. `A = Z[1/2]`. Vectors in `A^2` are rows. The proof is complete; it uses only standard facts about presentations and that finitely generated nilpotent groups are finitely presented.

**Plan.** Section 1: any group `K` with two central elements `y, z` of order 2 and two symmetries gives a ring `R` with `R = R x R`. Section 2: a group `K` of this kind. Section 3: this `K` is finitely presented, so `R` is. Section 4: from rings to groups.

## 1. The ring

**Lemma 1.** Let `K` be a group and `y, z in K` two central elements with `y^2 = z^2 = 1`, `z != 1`. Suppose that

- (a) there is an automorphism `s` of `K` with `s(z) = z` and `s(y) = yz`;
- (b) there is an isomorphism `d` from `K/<y>` to `K` that takes the image of `z` to `z`.

Let `k` be a commutative ring, not zero, in which 2 is invertible, and let `R = k[K]/(z + 1)`. Then `R` is not zero, and `R` is isomorphic to `R x R` as a `k`-algebra.

*Proof.* `k[K]` is a free module over `k[<z>]`, with a set of representatives of `K/<z>` as a basis. So `R` is a free `k`-module with this basis, and `R != 0`.

In `R` the element `y` is central with `y^2 = 1`, and 2 is invertible. So `e = (1+y)/2` is a central idempotent, and `R = Re x R(1-e) = R/(y-1) x R/(y+1)`.

*First factor.* `R/(y-1) = k[K]/(z+1, y-1) = k[K/<y>]/(z+1)`. By (b) this is isomorphic to `k[K]/(z+1) = R`.

*Second factor.* The automorphism `s` of `k[K]` takes the ideal `(z+1, y-1)` to `(z+1, yz-1)`. Modulo `z = -1` the element `yz - 1` is `-(y+1)`. So this ideal is `(z+1, y+1)`, and `s` gives an isomorphism from `R/(y-1)` to `R/(y+1)`. By the first step both are isomorphic to `R`. QED

## 2. The group K

Let `Gamma` be the group of all matrices of size 5, written in blocks of sizes 1, 1, 1, 2,

    [ 1   a    c    w ]
    [ 0  2^i   b    v']        a, b, c in A,   v, v', w in A^2,   i, j in Z,
    [ 0   0   2^j   v ]
    [ 0   0    0    I ]

where `I` is the identity matrix of size 2. With a last block of size 1, and with all units of `A` on the diagonal, this is a well-known group of Abels (*An example of a finitely presented solvable group*, in: Homological Group Theory, LMS Lecture Note Ser. 36, 1979, 205-211; see also his LNM 1261, 1987). Larger blocks, and a `GL_n` acting on the centre from the last block, are used in the same way by Cornulier ([arXiv:math/0502140](https://arxiv.org/abs/math/0502140)).

Write `x12(a), x13(c), x14(w), x23(b), x24(v'), x34(v)` for the matrices with ones on the diagonal and one further block as shown, and `s0 = diag(1,2,1,1,1)`, `t0 = diag(1,1,2,1,1)`. Each `x..` is an injective homomorphism from `A` or `A^2`. `x14(A^2)` is central in `Gamma`: the first column of every `g in Gamma` is the first unit vector, and the last two rows of `g` are `(0,0,0,I)`, so `g x14(w) = g + E w = x14(w) g`, where `E w` is the matrix with the only block `w` in the upper right corner.

For `h in GL_2(A)` conjugation by `diag(1,1,1,h^-1)` is an automorphism of `Gamma`. It fixes `x12, x13, x23, s0, t0`, and it multiplies the vectors `w, v', v` by `h` from the right.

Let `K = Gamma / x14(Z^2)`, and let `z, y` be the images of `x14(1/2, 0)` and `x14(0, 1/2)`. They are central, have order 2, and `z != 1`.

*(a)* Take `h` with rows `(1,0)` and `(1,1)`. It takes `(w1,w2)` to `(w1+w2, w2)`, and `Z^2` to itself. So it gives an automorphism `s` of `K` with `s(z) = z`, and `s(y)` is the image of `x14(1/2,1/2)`, which is `yz`.

*(b)* Take `h = diag(1,2)`. It takes `(w1,w2)` to `(w1, 2 w2)`, so it takes `Z + (1/2)Z` onto `Z + Z`. So it gives an isomorphism from `K/<y> = Gamma/x14(Z + (1/2)Z)` to `Gamma/x14(Z^2) = K`. It takes the image of `z` to `z`.

By Lemma 1, `R = k[K]/(z+1)` is isomorphic to `R x R`. We take `k = Z[1/2]`.

## 3. Finite presentation

**Lemma 2.** `Gamma` is finitely presented.

*Proof.* Let `N` be the subgroup of matrices in `Gamma` with ones on the diagonal, and `D = <s0, t0>`, free abelian of rank 2. So `Gamma` is the semidirect product of `N` and `D`. The commutators of the root elements are

    [x12(a), x23(b)] = x13(ab),      [x23(b), x34(v)] = x24(bv),
    [x12(a), x24(v)] = x14(av),      [x13(c), x34(v)] = x14(cv),                (1)

and all other pairs of root subgroups `Xij = xij(..)` commute. `N` is presented by the root subgroups with these relations, because they allow one to collect every product into the form `x34 x24 x23 x13 x12 x14`, and this form is unique in `N`. Conjugation:

    s0: x12(a) -> x12(a/2),  x23(b) -> x23(2b),  x24(v) -> x24(2v);  x13, x34, x14 fixed.
    t0: x13(c) -> x13(c/2),  x23(b) -> x23(b/2), x34(v) -> x34(2v);  x12, x24, x14 fixed.

**Four subgroups.** `N1 = X12 X23 X13`, `N2 = X23 X34 X24`, `N3 = X12 X34`, `N4 = X13 X23 X24`. By (1) these are subgroups, `D` normalizes them, `N3` and `N4` are abelian.

*Each `Ni D` is finitely presented.* Let `Ni(Z)` be the subgroup of the elements of `Ni` with entries in `Z`; it is a finitely generated nilpotent group, so it is finitely presented. Put

    d1 = s0^-1 t0^-2,    d2 = s0^2 t0,    d3 = s0^-1 t0,    d4 = s0 t0^-1.

Conjugation by `di` multiplies the parameter of every root subgroup in `Ni` by 2 or by 4:

    d1: x12 by 2, x23 by 2, x13 by 4.        d2: x23 by 2, x34 by 2, x24 by 4.
    d3: x12 by 2, x34 by 2.                  d4: x13 by 2, x24 by 2, x23 by 4.

So `di` conjugates `Ni(Z)` into itself, and `Ni` is the union of the groups `di^-n Ni(Z) di^n`. So `Ni <di>` is an ascending HNN extension of a finitely presented group, with presentation `< Ni(Z), d | d n d^-1 = di n di^-1 for generators n of Ni(Z) >`. The exponent vector of `di` is primitive in `Z^2`, so `D = <di> x <d'>` for some `d'`. `D` is abelian and normalizes `Ni`, so `d'` normalizes `Ni <di>`, and `Ni D` is the semidirect product of the finitely presented group `Ni <di>` with the infinite cyclic group `<d'>`. So it is finitely presented.

*The colimit.* Let `G^` be the group generated by the four groups `Ni D`, where we identify the copies of `D`, and the copies of `Xij` in all those `Ni` that contain `Xij`. This is a finite presentation: `Xij D` is generated by `s0`, `t0` and one or two elements (`xij` at 1, or at the two unit vectors), so finitely many identifications suffice. Since all relations of the `Ni` are respected by `D`, `G^` is the semidirect product of `N^` and `D`, where `N^` is the group generated by `X12, X23, X34, X13, X24` with all relations that hold in one of the `Ni`. These are the additivity inside each `Xij`, the first line of (1), and

    X12 commutes with X34, X13;   X13 with X23, X24;   X24 with X23, X34.       (2)

It remains to show that the natural map from `N^` to `N` is an isomorphism. We work in `N^`. Put

    f(a,v) = [x12(a), x24(v)],      g(c,v) = [x13(c), x34(v)].

*Step 1: `f(a, bv) = g(ab, v)`.* Conjugate `x24(bv) = [x23(b), x34(v)]` by `x12(a)`. The left side becomes `f(a,bv) x24(bv)`. On the right `x23(b)` becomes `x13(ab) x23(b)` and `x34(v)` stays. With `[pq, r] = p [q,r] p^-1 [p,r]` the right side becomes

    x13(ab) x24(bv) x13(ab)^-1 g(ab,v) = x24(bv) g(ab,v) = g(ab,v) x24(bv).

The last two steps hold because `X24` commutes with `X13` and with `X34`.

*Step 2: `f(a,v)` is central.* By Step 1 with `b = 1`, `f(a,v) = g(a,v)`. As a commutator of `x13(a)` and `x34(v)` it commutes with `X12` and `X24`. As a commutator of `x12(a)` and `x24(v)` it commutes with `X34` and `X13`. Conjugation by `x23(b)` fixes `x24(v)` and takes `x12(a)` to `x13(-ab) x12(a)`. So it takes `f(a,v)` to

    [x13(-ab) x12(a), x24(v)] = x13(-ab) f(a,v) x13(ab) [x13(-ab), x24(v)] = f(a,v).

*Step 3.* Since the values of `f` are central, `f` is additive in `a` and in `v`. By Step 1, `f(a,bv) = g(ab,v) = f(ab,v)`, so `f(a,v) = f(1,av)`. Put `x14(v) = f(1,v)`, a homomorphism from `A^2` to the centre of `N^`. Then `[x12(a), x24(v)] = x14(av)` and `[x13(c), x34(v)] = g(c,v) = f(c,v) = x14(cv)`. So all relations of the presentation of `N` hold in `N^`. This gives a homomorphism from `N` to `N^`. It is inverse to the natural map, because both compositions fix the root elements. QED

So `K = Gamma/x14(Z^2)` is finitely presented, because we divide by the central subgroup generated by two elements. So `R` is a finitely presented ring: take the generators `g` of `K`, their inverses `g'` and one more generator `u`, with the relations `g g' = g' g = 1`, the relations of `K`, `2u = 1`, and `z = -1`. (`2u = 1` makes `u` central: `ux = ux(2u) = (2u)xu = xu`.)

This proves part 1 of the theorem.

*Remark (not used).* One can do without the last step of Lemma 2. `GL_2(A)` acts on the finitely presented group `G^`, and in `G^` the elements `f(1,v)` are central and additive in `v`. So `G^/f(1,Z^2)` has the properties of `K` that Section 1 needs; `z != 1` holds because `G^` maps onto `Gamma`.

## 4. From rings to groups

For a ring `S` and `n >= 3` the Steinberg group `St_n(S)` has generators `xij(r)`, for `r in S` and `i != j` in `{1,...,n}`, and relations

    xij(r) xij(r') = xij(r+r'),   [xij(r), xjl(r')] = xil(rr') for i != l,   [xij(r), xkl(r')] = 1 for j != k, i != l.

(From here on `xij` has this meaning.)

**Lemma 3.** `St_n(S x S')` is isomorphic to `St_n(S) x St_n(S')` for `n >= 3`.

*Proof.* The projections give a homomorphism from left to right. For the other direction send `xij(r)` to `xij(r,0)` and `xij(r')` to `xij(0,r')`. Both respect the relations. Their images commute: `[xij(r,0), xkl(0,r')] = 1` is a relation if `j != k` and `i != l`; if exactly one of `j = k`, `i = l` holds, the commutator is `x..(0) = 1`, because `(r,0)(0,r') = 0 = (0,r')(r,0)`. In the last case `k = j`, `l = i`, take a third index `q`. Then `xji(0,r') = [xjq(0,r'), xqi(0,1)]`, and `xij(r,0)` commutes with both. The two maps are inverse to each other on generators. QED

(For the groups generated by elementary matrices of size 3 this step, "a ring isomorphic to its square gives a group isomorphic to its square", is in Chifan, Drimbe and Ioana, [arXiv:2612.06551](https://arxiv.org/abs/2612.06551), Section 5.)

**Lemma 4.** If `B` is a finitely presented ring and `n >= 5`, then `St_n(B)` is finitely presented.

This is a theorem of Krstic and McCool, who prove it for `n >= 4` (*Presenting GL_n(k<T>)*, J. Pure Appl. Algebra 141 (1999), 175-183, Theorem 3). For `n >= 5` there is a short proof.

*Proof (found by the first two readers) for a free ring.* Let `F` be the free ring on a finite set `T`. It is a free abelian group on the words in `T`; the empty word is 1. For `L >= 1` let `H_L` be the group with generators `xij(w)`, for `i != j` and words `w` of length `|w| <= L`, and relations

    (C)  [xij(w), xkl(w')] = 1           if j != k and i != l;
    (M)  [xij(w), xjl(w')] = xil(ww')    if i != l and |ww'| <= L.

This is a finite presentation. We show that the natural map `H_L -> H_(L+1)` is an isomorphism. It is onto by (M), since a word of length `L+1 >= 2` is a product of two shorter ones. For the inverse we work in `H_L`.

*(i) A shift.* Let `i, j, k, l` be different, and `u, m, v` words with `|u|, |v|, |um|, |mv| <= L`. Put `p = xik(u)`, `q = xkl(m)`, `r = xlj(v)`. Then `pr = rp`, `[q,r] = xkj(mv)`, and `p q p^-1 = xil(um) q`. So

    p [q,r] p^-1 = [xil(um) q, r] = xil(um) [q,r] xil(um)^-1 [xil(um), r] = [q,r] [xil(um), r],

because `xil(um)` commutes with `xkj(mv)`. Also `r` commutes with `xkj(mv)`. So

    [xik(u), xkj(mv)] = [p, [q,r]] = [q,r] [xil(um), r] [q,r]^-1 = [xil(um), xlj(v)].          (3)

*(ii) Definition.* Let `|w| = L+1`. Write `w = uv` with `u, v` not empty, and put `xij(w) = [xik(u), xkj(v)]`. By (3) with `m` empty this does not depend on `k`; by (3) with `m` not empty it does not depend on the place where `w` is cut.

*(iii) Relation (C) for words of length up to `L+1`.* Let `j != k` and `i != l`. Because `n >= 5` there is an index `h` outside `{i,j,k,l}`. If `|w| = L+1`, write `xij(w) = [xih(u), xhj(v)]`. Both `xih(u)` and `xhj(v)` commute with `xkl(w')`, first for `|w'| <= L`, and then, by what was just shown, also for `|w'| = L+1`.

*(iv) Relation (M) for `|ww'| = L+1`.* If `w` and `w'` are not empty, it is the definition. Let `w` be empty, and `w' = uv` with `u, v` not empty. Take `h` outside `{i,j,l}`, so `xjl(w') = [xjh(u), xhl(v)]`. The computation in (i) with `p = xij(1)`, `q = xjh(u)`, `r = xhl(v)` gives `[xij(1), xjl(w')] = [xih(u), xhl(v)] = xil(w')`; it uses that `xjl(w')` commutes with `xih(u)` and with `xhl(v)`, which is (iii). Let `w'` be empty, and `w = uv`. Take `h` in the same way, and put `p = xih(u)`, `q = xhj(v)`, `r = xjl(1)`, `s = xhl(v)`. Then `r` commutes with `p`, and `r q r^-1 = s^-1 q`. So

    r xij(w) r^-1 = [p, s^-1 q] = [p, s^-1] s^-1 [p,q] s = xil(w)^-1 xij(w),

because `s` commutes with `[p,s] = xil(w)` and with `xij(w)` by (iii). So `[xij(w), xjl(1)] = xil(w)`.

So all relations of `H_(L+1)` hold for these elements of `H_L`, and the inverse map exists. So `H_1` is the direct limit of all `H_L`, and in it (C) and (M) hold for all words. This limit is `St_n(F)`: by (C) one can define `xij` of a sum of words as the product, and since `xil(..)` commutes with `xij(..)` and `xjl(..)`, relation (M) extends to sums. So `St_n(F) = H_1` is finitely presented.

*Quotients.* Let `B = F/I`, where the ideal `I` is generated by `r_1, ..., r_c`. `St_n(B)` is the quotient of `St_n(F)` by the normal closure of all `xij(r)` with `r in I`. This is the normal closure of the finitely many `xij(r_s)`, `i != j`: that one contains `[xpq(a), xqi(r_s)] = xpi(a r_s)` and `[xpi(r), xij(b)] = xpj(rb)`, so with suitable indices all `xij(a r_s b)`, and the elements `a r_s b` generate `I` as an additive group. QED

**End of the proof.** Let `G = St_5(R)`. By Lemma 4 it is finitely presented. By Sections 1 and 2 and Lemma 3 it is isomorphic to `St_5(R x R)`, so to `St_5(R) x St_5(R) = G x G`. It is not trivial, because it maps onto the group generated by the elementary matrices of size 5 over `R`, and `R != 0`. QED

## 5. The proof in Lean

`exists_group_iso_square` in [Main.lean](../GroupApproximation/DirectSquare/Main.lean) says: there is a finitely presented group, not trivial, that is isomorphic to its own direct square. Lean follows Sections 1 and 4, with two differences.

- *The ring.* Lean does not use the group `K` of Section 2. Its ring `R` is given by nine letters, their inverses and 1/2, with 27 explicit relations and the obvious ones for the inverses and 1/2. Lean's `R` maps onto the ring above: the relations hold there, and the nine matrices generate it (checked by hand, not in Lean). We have not checked whether the two rings are the same, and the proof does not need it.
- *The finite presentation of `St_5(R)`* comes from a general theorem in this repository on Steinberg groups, not from Lemma 4.
