---
rg: 2
id: amenable-centralizer-of-co-amenable-in-finite-cd-pf
kind: route
title: Conjugates of a co-amenable subgroup meet every non-amenable subgroup, so commuting non-amenable subgroups multiply; each of them costs one dimension
target: amenable-centralizer-of-co-amenable-in-finite-cd
requires: []
---

## Step 1. Commuting non-amenable subgroups multiply

**Lemma 1.** Let `K` be co-amenable in `G`, and let `E_1, ..., E_r` be non-amenable subgroups of `G`. Then there is one `g` in `G` such that `E_i ∩ gKg^{-1}` is not amenable for every `i`.

*Proof.* (Compare R. Tucker-Drob, arXiv:1407.7474, Lemmas 4.1 and 4.2.) Let `m` be a `G`-invariant mean on `G/K`. Let `E` be one of the `E_i`, and let `S` be the set of the points of `G/K` with amenable stabilizer in `E`. It is invariant under `E`. We show that `m(S) = 0`. Suppose not. In every orbit of `E` in `S` choose a point `o`, and choose a left invariant mean `μ_o` on the stabilizer `E_o`, seen as a mean on `E`. For a bounded function `f` on `E` define a function `F_f` on `S` by

`F_f(e o) = μ_o( h -> f(eh) )`.

This does not depend on the choice of `e`, because `μ_o` is invariant under `E_o`. If `f'(h) = f(a^{-1}h)`, then `F_{f'}(x) = F_f(a^{-1}x)`. So `f -> m(F_f)/m(S)`, where `F_f` is 0 outside of `S`, is a left invariant mean on `E`, and `E` is amenable, a contradiction.
So the union of the `r` sets `S` has measure 0. Any point `gK` outside of it will do, since its stabilizer in `E_i` is `E_i ∩ gKg^{-1}`. []

*Proof of Theorem 1.* Let `C` be the centralizer of `K`; it is not amenable. Suppose that `E_1, ..., E_r` are non-amenable and commute with each other; for `r = 1` take `E_1 = C`. Take `g` as in Lemma 1. The groups `E_i ∩ gKg^{-1}`, `1 <= i <= r`, are not amenable and commute with each other. They all lie in `gKg^{-1}`, so they commute with `gCg^{-1}`, which is not amenable either. These are `r+1` groups. By induction we get families of every length. []

## Step 2. Each member of a commuting family costs one dimension

*Proof of Theorem 2.* The dimension `hd_Q` does not grow in subgroups. So we may assume that `G` is the product `P = E_1 E_2 ... E_r`. Let `Q_i` be `E_i` modulo its centre. The map

`P -> Q_i`, `e_1 e_2 ... e_r -> e_i` modulo the centre,

is well defined: if a product `e_1 ... e_r` is 1, then `e_i` is a product of elements of the other groups, so it commutes with `E_i`. So the natural map from the direct product of the `E_i` to the direct product of the `Q_i` factors through `P`:

`E_1 x ... x E_r  ->  P  ->  Q_1 x ... x Q_r`.

Let `B_i` be the `Q_i`-module of all functions from `Q_i` to `Q`, with `(sf)(x) = f(s^{-1}x)`, and let `A_i` be `B_i` modulo the constant functions.

(a) *`H_1(Q_i; A_i)` is not zero.* As `Q_i` is not locally finite, it contains an infinite subgroup `R` with a finite set `S` of generators. We show that the constant function 1 on `Q_i` is a sum of functions `f_s - s^{-1}f_s`, `s` in `S`. Since `Q_i` is a disjoint union of cosets `Rx`, and `R` acts on each of them as on itself, it is enough to do this for functions on `R`. Consider the linear map from the group ring `Q[R]` to a sum of copies of `Q[R]`, one for each `s` in `S`, that sends `v` to the family of the `v - sv`. It is injective: if `v = sv` for all `s` in `S`, then `v` is a function with finite support on the infinite group `R` that is invariant under translation, so `v = 0`.
So the dual map is surjective. The dual space of `Q[R]` is the space of all functions on `R`, and the dual map sends a family `(f_s)` to the sum of the `f_s - s^{-1}f_s`. This proves the statement. So the map from `H_0(Q_i; Q) = Q` to `H_0(Q_i; B_i)`, which sends 1 to the class of the constant function 1, is zero. By the exact sequence of `0 -> Q -> B_i -> A_i -> 0`, the group `H_1(Q_i; A_i)` maps onto `Q`.

(b) *`H_1(E_i; A_i) -> H_1(Q_i; A_i)` is surjective.* The kernel of `E_i -> Q_i` acts trivially on `A_i`. So this is the end of the exact sequence in low degrees of the extension.

(c) *Conclusion.* Let `A` be the tensor product over `Q` of the `A_i`, a module over `Q_1 x ... x Q_r`. By the Künneth formula over the field `Q`, the map

`H_r(E_1 x ... x E_r; A)  ->  H_r(Q_1 x ... x Q_r; A)`

contains, as a direct summand, the tensor product of the `r` maps in (b). These are surjective, with targets that are not zero. So the map is not zero. It factors through `H_r(P; A)`. So `H_r(P; A)` is not zero, and `hd_Q(P) >= r`. []

This short proof is due to the referee. Our first proof was longer and used the spectral sequence of the extension.

## Step 3. The corollaries

*Corollary 1.* Let `hd_Q(G)` be finite, `K` co-amenable, and `C` its centralizer. If `C` were not amenable, Theorem 1 would give, for every `r`, a family of `r` non-amenable subgroups that commute with each other. A group that is locally finite modulo its centre is amenable. So Theorem 2 applies and `hd_Q(G) >= r` for every `r`, a contradiction. If `H` and `K` are commuting co-amenable subgroups, `H` lies in the centralizer of `K`, so it is amenable. A group with an amenable co-amenable subgroup is amenable, by Lemma 1 with `r = 1` and `E_1 = G`.

*Corollary 2* is proved in the claim. The case of elementary amenable groups is due to J. Hillman, *Elementary amenable groups and 4-manifolds with Euler characteristic 0*, J. Austral. Math. Soc. 50 (1991), and J. Hillman and P. Linnell, *Elementary amenable groups of finite Hirsch length are locally-finite by virtually-solvable*, J. Austral. Math. Soc. 52 (1992).

*Linear groups.* Let `G` be a subgroup of `GL_d` over a field, and let `E_1, ..., E_r` be subgroups of `G` that are not abelian and commute with each other. Let `D_j` be the vector space of the `d x d` matrices that commute with all elements of `E_1, ..., E_j`. Then `E_j` lies in `D_{j-1}`, but not in `D_j`, since `E_j` is not abelian. So the dimensions of `D_0, D_1, ..., D_r` fall strictly. As `D_0` has dimension `d^2` and `D_r` contains the scalars, `r < d^2`. So by Theorem 1 the centralizer of a co-amenable subgroup of `G` is amenable. This proof is due to the referee as well. QED
