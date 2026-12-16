---
rg: 2
id: two-generator-form-of-the-hyperlinear-question-pf
kind: route
title: Add relators to a free product so that every generator falls into the bad normal subgroup and into the given group, with the Cohen--Lyndon property to keep the complex aspherical
target: two-generator-form-of-the-hyperlinear-question
requires:
  - relatively-hyperbolic-dehn-filling
  - hyperbolic-reflection-group-trick
  - torsion-free-nonsofic-hyperbolic-group
---

`<<S>>` is the normal closure of `S`. A subgroup `F` of `L` is *malnormal* if `F n uFu^-1 = 1` for all `u` outside of `F`. We quote:

- **[K]** I. Kapovich, *A non-quasiconvexity embedding theorem for hyperbolic groups*, arXiv:math/9704203. Theorem 7.7: every non-elementary subgroup of a torsion-free hyperbolic group `L` contains a free group of rank 2 that is malnormal and quasiconvex in `L`. Theorem 6.16: if `H_1, ..., H_r` are finitely generated subgroups of infinite index in a free group `F`, not abelian and of finite rank, then `F` has a malnormal free subgroup of rank 2 in which no element `!= 1` is conjugate in `F` to an element of an `H_i`.
- **[DGO]** F. Dahmani, V. Guirardel, D. Osin, *Hyperbolically embedded subgroups and rotating families*, arXiv:1111.7048: the notion `{F_i} -> L` "hyperbolically embedded" for a finite family of subgroups; it holds if `L` is hyperbolic relative to the family; it is transitive; a free group of rank 2 contains, for each `r`, a free group of rank `r` that is hyperbolically embedded in it (Theorem 6.14); hyperbolically embedded families are malnormal, up to finite groups.
- **[B]** B. Bowditch, *Relatively hyperbolic groups*, Theorem 7.11: a hyperbolic group is hyperbolic relative to a finite family of quasiconvex subgroups `F_i` if they are infinite and `F_i n uF_ju^-1` is finite, except when `i = j` and `u` is in `F_i`.
- **[Si]** A. Sisto, *Quasi-convexity of hyperbolically embedded subgroups*: finitely generated hyperbolically embedded subgroups of a hyperbolic group are quasiconvex.
- **[PS]** N. Petrosyan, B. Sun, *Cohomology of group theoretic Dehn fillings II*, arXiv:1908.01290, the proposition of Section 7.2 ("Constructing hyperbolically embedded subgroups"): let `{F_l}` be a finite family of hyperbolically embedded subgroups of `L`, `F_l` free with basis `f_{l,1}, g_{l,1}, ..., f_{l,r}, g_{l,r}`, and let `a_{l,i}` be elements of `L` that are not in `F_l` except for 1. Then for all large `n` the elements `z_{l,i} = f_{l,i}^n a_{l,i} g_{l,i}^n` are a basis of a free group `H_l`, and `{H_l}` is hyperbolically embedded in `L`.
- **[Su]** B. Sun, *Cohomology of group theoretic Dehn fillings I*, arXiv:1809.08762, Theorem 5.1 (Cohen--Lyndon property): let `{H_l}` be a finite hyperbolically embedded family in `L`. There is a finite set `A` of elements `!= 1` such that for all normal subgroups `N_l` of `H_l` that avoid `A` the group `N^ = <<union of the N_l>>` is the free product of the groups `t N_l t^-1`, for all `l` and all `t` in a suitable set `T_l` of representatives of the cosets `L/(H_l N^)`, and `H_l n N^ = N_l`.

The way to use [PS] and [Su] below is that of Petrosyan and Sun in their proof that two groups have a common quotient of bounded dimension.

## Step 1. One filling

**Lemma 1.** *Let `L` be a torsion-free hyperbolic group with a finite aspherical complex `K`, and `M` a finite subset of `L`. Let `p >= 1`, and let `F_1, ..., F_p` be free subgroups of rank 2, quasiconvex in `L`, with `F_l n uF_ju^-1 = 1` except when `l = j` and `u` is in `F_l`. Let `c_1, ..., c_k` be elements of `L`. Then `L` has a quotient `Q`, injective on `M`, such that*

1. *`Q` is torsion-free, hyperbolic and not elementary;*
2. *for each `l` and `i` the image of `c_i` in `Q` lies in the image of `F_l`;*
3. *`K` with `pk` suitable 2-cells attached is an aspherical complex with group `Q`;*
4. *the kernel of `L -> Q` is the normal closure of elements of the form `v c_i v'` with `v, v'` in `F_l`, one for each pair `(l, i)`.*

*Proof.* We may replace each `F_l` by a smaller group with the same properties. By [K], Theorem 6.16, applied in `F_l` to the cyclic groups `<c_i>` for those `c_i` that lie in `F_l`, we may assume that no `c_i != 1` lies in `F_l`. By [B] and [DGO] the family `{F_l}` is hyperbolically embedded in `L`, and by [DGO] each `F_l` contains a free group of rank `2(k + 2)` such that these groups again form a hyperbolically embedded family. We take these groups for the `F_l`. Let `f_{l,i}, g_{l,i}`, `i = 1, ..., k + 2`, be a basis. Apply [PS] with `a_{l,i} = c_i` for `i <= k` and `a_{l,k+1} = a_{l,k+2} = 1`. Fix `n`, and let `z_{l,i}` and `H_l` be as there. The elements `z_{l,k+1}` and `z_{l,k+2}` lie in `F_l`.

Let `S_l` be the free group on `z_{l,k+1}, z_{l,k+2}`. Choose words `u_{l,1}, ..., u_{l,k}` in `S_l`, cyclically reduced, none of them a proper power, and no two of them conjugate in `S_l` to each other or to the inverse of each other, that satisfy `C'(1/10)` together, and put `w_{l,i} = z_{l,i} u_{l,i}`. The letter `z_{l,i}` occurs once in `w_{l,i}` and in no other of these words, so every piece of the words `w_{l,i}` is a piece of the words `u_{l,i}`, and the `w_{l,i}` satisfy `C'(1/10)` too. Let `N_l` be the normal closure of `w_{l,1}, ..., w_{l,k}` in `H_l`. The elements `w_{l,1}, ..., w_{l,k}, z_{l,k+1}, z_{l,k+2}` are again a basis of `H_l`. So `H_l/N_l` is free on the images of `z_{l,k+1}, z_{l,k+2}`, and

(1) `N_l` is free on the elements `s w_{l,i} s^-1`, `s` in `S_l`, `i = 1, ..., k`.

If the words `u_{l,i}` are long, `N_l` avoids any given finite set of elements `!= 1` of `H_l`, by Greendlinger's lemma for the relators `w_{l,i}` in the basis `z_{l,1}, ..., z_{l,k+2}`. Let `N^` be the normal closure of all `N_l` in `L`, and `Q = L/N^`.

*Hyperbolic.* The groups `H_l` are quasiconvex by [Si], and a malnormal family by [DGO] since `L` is torsion-free. By [B] `L` is hyperbolic relative to `{H_l}`. By the filling theorem of D. Osin and of D. Groves and J. Manning (`relatively-hyperbolic-dehn-filling`), if the `u_{l,i}` are long enough, `L -> Q` is injective on `M`, the groups `H_l/N_l` inject into `Q`, and `Q` is hyperbolic relative to them. These are free of rank 2, so `Q` is hyperbolic and not elementary.

*Part 2.* In `Q` one has `w_{l,i} = 1`, so `c_i = f_{l,i}^-n u_{l,i}^-1 g_{l,i}^-n`, which is in the image of `F_l`. This also gives part 4.

*Part 3.* Attach to `K` a 2-cell along each loop `w_{l,i}`. This gives a complex `K_Q` with group `Q`. Let `K^` be the covering of `K` with group `N^`. The universal covering of `K_Q` is `K^` with 2-cells attached, one for each pair `(l, i)` and each coset `y` in `L/N^`, along a loop in the class of `y w_{l,i} y^-1`. By [Su], for long `u_{l,i}`, and by (1), `N^` is free on the elements `ts w_{l,i} (ts)^-1`, with `t` in `T_l` and `s` in `S_l`. The products `ts` represent each coset of `L/N^` exactly once, since `t` runs over `L/(H_l N^)` and `s` over `H_l/N_l = H_l N^/N^`. As `K^` is aspherical with free group `N^`, its homology is zero in dimensions at least 2, and `H_1(K^)` is free abelian on the classes of the elements of this basis. The boundaries of the 2-cells are exactly these classes, each one once. So the universal covering of `K_Q` has no homology in positive dimensions, and it is contractible.

As `Q` has a finite aspherical complex, it is torsion-free. []

## Step 2. Proof of the theorem

Let `G`, `g`, `T`, `C` be as in the theorem. A torsion-free hyperbolic group that is not cyclic is not elementary. Put `L = G * T`, `K = K_G v K_T`. `L` is torsion-free and hyperbolic. Let `R` be the set of the elements of `L` that go to 1 under every homomorphism from `L` to a group in `C` *and* under the projection `L -> T` that kills `G`. It is a normal subgroup. A homomorphism from `L` to a group in `C` restricts to one from `G`, so `g` lies in `R`. A nontrivial normal subgroup of a torsion-free hyperbolic group that is not elementary is itself not elementary.

By [K], Theorem 7.7, there are free groups `F_1` in `R` and `F_2` in `T`, of rank 2, malnormal and quasiconvex in `L`. For all `u` in `L` one has `F_1 n uF_2u^-1 = 1`, since `F_1` dies in `T` and `uF_2u^-1` is mapped injectively to `T`. So Lemma 1 applies, with `c_1, ..., c_k` generators of `L`. In the quotient `Q` all generators lie in the image of `F_2`. So `Q` is generated by two elements, and `T -> Q` is onto. They also lie in the image of `F_1`, so `R -> Q` is onto. A homomorphism from `Q` to a group in `C`, composed with `L -> Q`, kills `R`. So it is trivial. The rest is Lemma 1, with `M` taken in `T`. []

**Consequence 1.** Finite direct products of good groups are good, and so are finitely generated groups `G` in which each `x != 1` survives in some good group. (For a finite subset `A` of `G` take the product of the maps that belong to the elements `x^-1 y != 1`, `x, y` in `A`. It is injective on `A`.) (a) implies (b) by the identity map. Suppose that (a) fails for `G`, with a complex `K_G` of dimension at most `d`. `G` is not cyclic, and some `g != 1` goes to 1 under every homomorphism to a good group. The theorem with `C` = the good groups, `T` free with two generators and `K_T` a graph gives a nontrivial `Q` with two generators and a complex of dimension at most `max(2, d) = d` that has no nontrivial homomorphism to a good group. So (b) fails. []

## Step 3. Consequence 2: the same maps as a given group

Let `D` be the group `Q` of the theorem for `T` free of rank 2, with complex `K_D`. Let `Gamma` be finitely presented. By E. Rips there is a finite presentation satisfying `C'(1/6)`, without proper powers as relators, of a group `T_0` with a homomorphism onto `Gamma` whose kernel is generated by finitely many elements `n_1, ..., n_k`. `T_0` is torsion-free and hyperbolic, and its presentation complex is aspherical. Put `L = D * T_0` and let `F_1` be a free group of rank 2 in `D`, malnormal and quasiconvex in `L` (by [K]). Apply Lemma 1 with `p = 1` and `c_i = n_i`. Let `H` be the quotient. The map from `L` to `Gamma` that kills `D` and is given on `T_0` kills the elements `v n_i v'` in part 4 of Lemma 1. So it gives a map from `H` onto `Gamma`. A homomorphism from `H` to a group in `C` kills the image of `D`, by the choice of `D`. So it kills all `n_i`, by part 2, and it factors through `T_0/<n_1, ..., n_k> = Gamma`. []

## Step 4. Consequence 3: closed manifolds

Let `G` be a torsion-free hyperbolic group. The quotient of a contractible Rips complex by `G` is a finite aspherical complex. Let `d` be its dimension. Embed a finite simplicial complex of the same homotopy type and dimension in `R^N`, for some `N >= 2d + 1`, and let `V` be a regular neighbourhood. It is a compact aspherical `N`-manifold with nonempty triangulated boundary and group `G`. By `hyperbolic-reflection-group-trick` (G. Avramidi, B. Okun, K. Schreve) there is a closed aspherical `N`-manifold with hyperbolic group that retracts onto `V`. So its group contains `G`. Residual finiteness, soficity and hyperlinearity pass to subgroups. Conversely the group of a closed aspherical manifold is torsion-free. []

## Step 5. The groups H can be found by an algorithm

This is needed for the statement on algorithms in consequence 2. The numbers `n` and the lengths of the `u_{l,i}` in Lemma 1 come from existence theorems. But they can be found by a search. Fix `D` and `F_1`, and let presentations of `Gamma` run through a list. The construction of Rips is explicit. For *every* choice of `n` and of words `u_i` in Step 3, long or not, the group `H` maps onto `Gamma`, and every homomorphism from `H` to a group in `C` factors through this map: this part of Step 3 uses only the form of the relators. For some choice `H` is torsion-free and hyperbolic and its complex `K_H` is aspherical. One can confirm such a choice by a search that ends if the choice is good, so one runs the searches for all choices in parallel and takes the first that ends: hyperbolicity of a finitely presented group can be confirmed, with a constant (P. Papasoglu); then one can decide whether there is torsion, since each element of finite order is conjugate to a short one; if there is none, a Rips complex with a large constant, divided by `H`, is a finite aspherical complex `X` with group `H`, and `K_H` is aspherical exactly if it is homotopy equivalent to `X`, which one confirms by finding simplicial maps in both directions and the homotopies. So from a list of finitely presented groups `Gamma_j` one computes a list of torsion-free hyperbolic groups `H_j` with finite aspherical 2-complexes, such that `H_j` has a nontrivial finite quotient exactly if `Gamma_j` has one. By Bridson and Wilton (*The triviality problem for profinite completions*, arXiv:1401.2273, Theorem A) there is a list for which no algorithm decides this. QED

## Remark. A shorter way when T is free (proposed by the referee)

The AI referee ref-twogen sketched a second proof for `T = F(a, b)` by classical small cancellation theory over free products. It is given in section B of the review of this page and has not been refereed. Let `x_1, ..., x_m` generate `G`. Divide `G * <a> * <b>` by one relator `a . (product over s of a^(e_s) g a^(-e_s))`, a similar one for `b`, and relators `x_i . (product over s of a^(p_s) b^(q_s))` with all `p_s, q_s` different from 0, with many factors. Choose the numbers such that all powers of `a` and of `b` that occur as syllables in the cyclic normal forms of these relators have different absolute values. (In the first relator these are the exponents `1 + e_1 - e_N` and `e_(s+1) - e_s`, where `N` is the number of factors; none of them may be 0. It is not enough that the `e_s` are different: for `e_s = s` the relator says `(ag)^N = a^(N-1)`.) If `g` dies, then `a` and `b` die, and they generate the quotient. In the same way one should get the group `H` of consequence 2 from `D` and a presentation of `Gamma`: write behind each relator of `Gamma` a long product of conjugates of an element `d != 1` of `D` by powers of one generator, with exponents chosen in the same way and larger than those in the relator. If this is right, there is nothing to search for in Step 5.
