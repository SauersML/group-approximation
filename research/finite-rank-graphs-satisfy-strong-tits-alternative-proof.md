---
rg: 2
id: finite-rank-graphs-satisfy-strong-tits-alternative-proof
kind: route
title: "At each end the commuting words are powers of one word, so squares act trivially on them; the rest is finitely generated and lies in some Out(F_N)"
target: finite-rank-graphs-satisfy-strong-tits-alternative
requires: []
---

Let `X` have rank `n`, and let `F = F_n`, `A = Aut(F_n)`. We use the theorem of Bestvina, Feighn and Handel: every subgroup of `Out(F_N)` contains a nonabelian free group or is virtually abelian, and in the second case it is virtually a finitely generated free abelian group. (*The Tits alternative for Out(F_n)* I and II, Ann. of Math. 151 (2000) and 161 (2005): virtually solvable; *Solvable subgroups of Out(F_n) are virtually abelian*, Geom. Dedicata 104 (2004).) If `X` has no ends, then `PMap(X) = Out(F_n)` and we are done. `Aut(F_N)` embeds in `Out(F_(N+1))`: let an automorphism fix the additional generator. So the theorem holds for subgroups of `Aut(F_N)` too.

**The group.** Let `X` have an end, and let `E` be its space of ends. Fix `e_0 in E`. By Algom-Kfir and Bestvina ([arXiv:2109.06908](https://arxiv.org/abs/2109.06908), Corollary `semidirect` of the source)

    PMap(X) = R x| A,

where `R` is the group of locally constant functions `r: E -> F` with `r(e_0) = 1`, multiplied pointwise, and `A` acts on the values. We write elements as `(r,a)`, so `(r,a)(r',a') = (r a(r'), a a')`.

For a finite partition `P` of `E` into open and closed sets let `R_P` be the group of those `r in R` that are constant on the sets of `P`. It is invariant under `A`, and `R_P` is isomorphic to `F^m` with `m = |P| - 1`.

**Lemma.** `R_P x| A` embeds in `Aut(F_(n+m))`, hence in `Out(F_(n+m+1))`.

*Proof.* Let `F_(n+m)` be the free product of `F` and the free group on `y_1, ..., y_m`. Let `(w_1, ..., w_m; a)` act as `a` on `F` and by `y_i -> w_i^(-1) y_i`. Then `(w;a)(w';a')` maps `y_i` to `a(w'_i)^(-1) w_i^(-1) y_i = (w_i a(w'_i))^(-1) y_i`, so this is a homomorphism. It is injective. []

**The proof.** Let `H` be a subgroup of `R x| A` without nonabelian free subgroups. We show that `H` is virtually abelian.

1. *`N = H n R` is abelian.* If `r, r' in N` do not commute, then their values at some end do not commute. These values generate a nonabelian free group in `F`, and so do `r` and `r'`, since evaluation at this end is a homomorphism on `R`.

2. *The image of `H` in `A`.* It is isomorphic to `H/N`, and it contains no nonabelian free group, because such a group could be lifted to `H`. So it is virtually free abelian of finite rank. We replace `H` by a subgroup of finite index and assume that `H/N` is isomorphic to `Z^k`.

3. *Squares centralize `N`.* For an end `e` let `N_e = { r(e) : r in N }`. This is an abelian subgroup of `F`, so it is trivial or infinite cyclic. Let `h = (r,a) in H`. For `x in N` we have `(h x h^(-1))(e) = r(e) a(x(e)) r(e)^(-1)`. So the automorphism `u -> r(e) a(u) r(e)^(-1)` of `F` describes the action of `h` at the end `e`. Since `N` is normal in `H`, this automorphism maps `N_e` onto itself. An automorphism of an infinite cyclic group is the identity or the inversion. So `h^2` acts trivially on `N_e`. This holds for all ends `e`, and so `h^2` commutes with all elements of `N`.

4. *A central subgroup.* Let `H_2` be the preimage of `2 Z^k` in `H`. It has index `2^k`. Every element of `H_2` has the form `h^2 x` with `h in H` and `x in N`, because every element of `2 Z^k` is the image of a square. By 3. and 1. it commutes with all elements of `N`. So `N` is central in `H_2`.

5. *The end.* Choose `h_1, ..., h_k in H_2` whose images generate `2 Z^k`, and let `L` be the group that they generate. Then `H_2 = N L`. The functions that belong to `h_1, ..., h_k` are locally constant, and `E` is compact. So there is one finite partition `P` of `E` such that all of them lie in `R_P`. So `L` lies in `R_P x| A`. By the lemma `L` is isomorphic to a subgroup of some `Out(F_N)`. It contains no nonabelian free group, so it has an abelian subgroup `L_0` of finite index. Since `N` is central in `H_2`, the group `N L_0` is abelian, and it has finite index in `N L = H_2`. So `H` is virtually abelian. []

**Remark.** For infinite rank `PMap(X)` contains the wreath product `Z wr Z` and all countable groups (Domat, Hoganson and Kwak, Section 6; `infinite-graphs-finite-type-or-everything`). So the strong Tits alternative holds exactly for finite rank.
