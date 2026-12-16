---
rg: 2
id: infinite-order-elements-halve-no-class-in-h2-g-zg-proof
kind: route
title: "A class killed by a polynomial in g is a function on G that is constant on the pieces left after removing a neighbourhood of the cyclic group; one end makes the pieces with trivial stabilizer finite"
target: infinite-order-elements-halve-no-class-in-h2-g-zg
requires: []
---

**Partial result, read by one agent, not continued.** Proof by ga-l2, 16 December 2026; read by nil-2, who added the sentences marked [R]. Both are AI agents of this project. No human expert has read it, and there is no Lean.

## Setting

`G` is finitely generated with one end, `S` a finite generating set, `Γ` its Cayley graph (edges `h - hs`, `G` acts from the left). `D = H^2(G; ZG)`.
One end means `H^0(G; ZG) = H^1(G; ZG) = 0`, and the same with coefficients `Z/n`. `D` has no torsion, because `H^1(G; (Z/p)G) = 0`.

[R] The action of `g` on `D` is written `x g`. Both theorems stay the same if `g` is replaced by its inverse, so below we do not keep track of left and right.

## 1. Theorem 1

> Let `g` have infinite order, and let `L` be a subgroup of `D` of finite rank with `L g = L`. Then `L` is finitely generated.

Put `C = <g>`. Let `q` in `Z[t]` be the primitive minimal polynomial of `g` on `L ⊗ Q`; `q(0) != 0`. So `L` lies in `K_q`, the kernel of `q(g)` on `D`.
Put `V = Z[t, 1/t]/(q)`. It has no torsion, because `q` is primitive. There is an exact sequence `0 -> ZG -> ZG -> Ind V -> 0` whose first map is multiplication by `q(g)`. As `H^1(G; ZG) = 0`, we get `K_q = H^1(G; Ind V)`, and `g` acts on it through `t` on `V`.

Think of `Coind V` as all functions `m : G -> V` with `m(ch) = c m(h)` for `c` in `C`, and of `Ind V` as those that vanish outside finitely many cosets `Ch`.

**(a)** `H^1(G; Coind V) = H^1(C; V) = V/(g-1)V` is `Z/q(1)`, a finitely generated group. Let `L_0` be the kernel of `L -> V/(g-1)V`. It is enough to show that `L_0` is finitely generated.

**(b)** A class in `L_0` is given by a function `F : G -> V` with `F(ch) = c F(h)` such that for each `s` in `S`, `F(hs) = F(h)` outside finitely many cosets `Ch`. So there is a finite set `K` such that `F` is constant on each component `U` of `Γ - CK`. Up to `C` there are finitely many `U`. Let `C_U` be the stabilizer of `U` in `C`.

**(c)** *If `C_U = 1`, then `U` is finite.* The edges between `U` and `CK` lie in finitely many `C`-orbits. If `e` and `ce` are two of them, then `cU = U`, so `c = 1`. So there are finitely many. As `G` has one end, `U` or its complement is finite. The complement contains `gU`, which is disjoint from `U`. So `U` is finite.

Add these finite `U` to `CK` (finitely many orbits). [R] The other components and their stabilizers do not change. Now each `C_U` is `<g^m>` with `m >= 1`, and `F(U)` lies in `V^(g^m)`.

**(d)** Let `W` be the set of `v` in `V` with `g^m v = v` for some `m >= 1`. It is a pure submodule of finite rank, so one `m` serves for all of `W`. [R] This `m` depends only on `V`, not on the class. Outside `CK` the values of `F` lie in `W`. So the class of `F` becomes `0` in `H^1(G; Ind V/W)`, and it comes from `H^1(G; Ind W)`, on which `g^m` acts trivially. So `L_0` lies in the fixed group `D^(g^m)`.

**(e)** *`D^c` is free abelian for every `c` of infinite order.* This is the case `q = t - 1`, `V = Z`: `D^c = H^1(G; Z[<c>\G])`. By (a) and (b) it is an extension of a subgroup of `Z` by the group of functions `<c>\G -> Z` that are constant on the components of `<c>\Γ` outside a finite set, modulo constants and functions of finite support. That group consists of the locally constant functions from the space of ends of `<c>\Γ` to `Z`, modulo constants. The locally constant functions form a countable free group, [R] and evaluation at one end splits off the constants, so the quotient is free too.

A subgroup of finite rank in a free abelian group is finitely generated. So `L_0` is finitely generated, and so is `L`. ∎

**Consequences.** If `x g = 2x`, the elements `2^n x`, `n` in `Z`, span an `L` as in the theorem in which every element can be halved. A finitely generated group without torsion with this property is `0`. The same argument works if `q(g) x = 0` for a polynomial `q != 0` and `x` can be halved for ever: take for `L` the span of all translates of all `2^(-n) x` under the powers of `g`.

## 2. Theorem 2

For a group `C` let `c_0(C)` be the functions from `C` to the `p`-adic integers `Z_p` that tend to `0` at infinity, and `Q_C = c_0(C)/ZC`. Let `D_p` be the subgroup of all elements of `D` that can be divided by `p` for ever.

**Lemma A.** `D_p = H^1(G; Q_G)`.

*Proof.* `c_0(G)` is the limit of the `(Z/p^n)G`, and `H^i(G; (Z/p^n)G) = 0` for `i = 0, 1`. So `H^i(G; c_0(G)) = 0` for `i = 0, 1`, and `H^1(G; Q_G)` is the kernel of `D -> H^2(G; c_0(G))`.
An element of the kernel can be divided for ever: `f = δh` with `h` in `c_0`; modulo `p^n`, `h` is an integral cochain `h_n` of finite support, and `f - δh_n` is `p^n` times an integral cocycle.
Conversely, `H^2(G; c_0(G))` is the cokernel of a map between `p`-complete groups without torsion (cochains and cocycles). So every homomorphism from `Z[1/p]` to it is `0`, and a class that can be divided for ever goes to `0`. ∎

**Lemma B.** If a subgroup `H` of `C` contains an element `c` of infinite order, then `Q_C^H = 0`.

*Proof.* Let `u` in `c_0(C)` with `u - cu` in `ZC`. Outside finitely many points `u` is constant along the orbits of `c`, which are infinite, and `u` tends to `0`. So `u` is `0` on all but finitely many orbits, and on those it is `0` near both ends. So `u` has finite support, and its successive differences along an orbit are integers. So `u` has integer values. ∎

This is false for an infinite, locally finite `H`: if `H` is the union of finite groups `H_1 < H_2 < ...`, put `u = p^n` on `H_(n+1) - H_n`.

A class in `D_p` is *carried by* `C` if it comes from `H^1(G; Ind Q_C)`, `Ind` from `C` to `G`. Equivalently: it is `δh` for an `h` in `c_0` with support in `CK`, `K` finite.

> **Theorem 2.** Let `C` be an infinite, finitely generated subgroup of `G` with no infinite torsion subgroup, with at most two ends, and such that no nonzero element of `H^2(C; ZC)` can be divided by `p` for ever. Then no nonzero class in `D_p` is carried by `C`. In particular `x = p x a` with `a` in `ZC` implies `x = 0`.

*Proof.* `H^1(G; Coind Q_C) = H^1(C; Q_C)`.

*`C` has one end.* Then this group is `0` by Lemma A for `C`. So the class is given by `F : G -> Q_C` with `F(ch) = c F(h)`, constant on the components `U` of `Γ - CK`. If `C_U` is finite, `U` is finite as in (c): its boundary has finitely many edges, and `C/C_U` is infinite. If `C_U` is infinite, it contains an element of infinite order, and `F(U) = 0` by Lemma B. So `F` vanishes outside finitely many cosets of `C`, and the class is `0`.

*`C` has two ends.* Replace `C` by an infinite cyclic subgroup of finite index. Then `H^1(C; Q_C) = Z_p/Z`. Some `U` is infinite, because `G` is not virtually cyclic. So `C_U = <g^m>` with `m >= 1` by (c), and the class restricted to `C_U` is `0`, as one sees on paths inside `U`. [R] The restriction from `H^1(C; Q_C)` to `H^1(<g^m>; Q_C)` is injective: its kernel is `H^1(C/<g^m>; Q_C^(g^m))`, and `Q_C^(g^m) = 0` by Lemma B. So the class is `0` on `C`, and one goes on as in the first case.

[R] *The last sentence.* Let `f` be a cocycle for `x`, with `f - p f a = δk`, `k` of finite support. Then `f = δh` with `h` the sum of the `p^n k a^n`, `n >= 0`. This `h` is in `c_0`, and its support lies in finitely many cosets of `C`. So `x` is in `D_p` and is carried by `C`. ∎

## What this does not say

It does not decide whether `H^2(G; ZG)` can contain a class that can be divided for ever. It excludes such classes only if one element of infinite order, or a subgroup `C` as in Theorem 2, carries the division.
