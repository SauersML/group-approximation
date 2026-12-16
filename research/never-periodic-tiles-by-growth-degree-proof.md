---
rg: 2
id: never-periodic-tiles-by-growth-degree-proof
kind: route
title: Deep subgroups of the Heisenberg group map onto Z^2 x Z/Q, and jagged blocks carry the known never periodic tile up
target: never-periodic-tiles-by-growth-degree
requires: []
---
Words are as in the claim. We write `C T = G`, *uniquely*, if every element of `G` is `c t` for exactly one pair in `C x T`. If `C T = G` uniquely, then also `(g C) T = G` uniquely, and if `N C = C`, then `gC` is invariant under `g N g^(-1)`. For `g in G`, the pairs `(c,t)` with `c t = g` correspond to the `t in T` with `g t^(-1) in C`. So `C T = G` uniquely if and only if for every `g` exactly one `t in T` has `g t^(-1) in C`. (0)

If `T' = T t_0^(-1)`, then `T'` and `T` have the same tilings `C`. So we may assume `1 in T`.

**External input.** (E1) There are `Q >= 1` and a finite set `F` in `Z^2 x Z/Q` which is a never periodic tile (OpenAI, 23 September 2026, Corollary 6.3). (E2) `Z^3` has a never periodic tile (same paper, Theorem 1.1). (E3) Every tile of `Z^2` has a periodic tiling (Bhattacharya, arXiv:1602.05738, Theorem 1.1).

## 1. Subgroups (item 4)

Let `H <= G`, and let `F` in `H` be a never periodic tile of `H`. If `C F = H` uniquely, and `X` contains one element of each coset `g H`, then `(X C) F = G` uniquely. So `F` is a tile of `G`. Let `C F = G` uniquely with `N C = C`, `N` of finite index in `G`. For `h in H` the pair `c f = h` has `c = h f^(-1) in H`. So `(C ∩ H) F = H` uniquely, and `C ∩ H` is invariant under `N ∩ H`, which has finite index in `H`. This contradicts the choice of `F`. QED

## 2. Free groups (item 5)

Let `G` be free on `a, b`, let `D = {0, 1, 4, 6}` and `T = {a^i : i in D} ∪ {b}`.

*`T` is a tile.* A *line* is a coset `L = g<a>`. For each `g in G` there is a connection between the lines `g<a>` and `g b^(-1)<a>`. The lines with these connections form a tree, since contracting all edges `(x, xa)` of the Cayley tree gives a tree. By (0) we need a set `C` with, for all `g`,

    #{i in D : g a^(-i) in C} + [g b^(-1) in C] = 1,                                        (1)

where the bracket is 1 if `g b^(-1)` lies in `C`, and 0 otherwise.

Condition (1) for `g` involves only the two lines connected by `g`. We choose `C ∩ L` line by line, moving outwards in the tree from a first line. On every line we take `C ∩ L = {x a^(7n) : n in Z}` for some `x in L`. The residues `0, 1, 4, 6` modulo 7 are distinct. So the first number in (1), for `g in L`, is 0 or 1. It is 1 for four residue classes of positions of `g` and 0 for three. A new line `L'` is connected to the lines already treated by exactly one `g`. If `g b^(-1) in L'`, then (1) prescribes whether `g b^(-1)` lies in `C`. If `g in L'`, then (1) prescribes whether the first number is 0 or 1. Both demands can be met by a choice of `x`. In this way (1) holds for all `g`.

*There is no invariant random tiling.* Suppose `C` is a random tiling and `gC` has the same law as `C` for all `g`. Let `p` be the probability of `1 in C`. Then `p` is the probability of `g in C` for every `g`. Taking expectations in (0) gives `5p = 1`. The differences of elements of `D` are, up to sign, `1, 2, 3, 4, 5, 6`. If `a^i` and `a^j` both lie in `C` with `0 <= i < j <= 6`, write `j - i = s - t` with `s, t in D`. Then `a^i a^s = a^j a^t`, a contradiction. So at most one of `1, a, ..., a^6` lies in `C`, and `7p <= 1`. This is impossible.

*Periodic tilings.* If `N C = C` with `N` of finite index, then `C` has finitely many left translates `gC`, and a uniformly random one is an invariant random tiling. So `T` is never periodic.

*Groups containing `G`.* If `C` is an invariant random tiling by `T` of a group that contains `G`, then `C ∩ G` is one of `G`, by the argument of Section 1. QED

## 3. Groups that are not residually finite (item 6, op-graphs)

Let `z != 1` lie in every subgroup of finite index. If `z` has infinite order, let `T = {1, z}`; the union of the sets `g<z^2>`, with `g` from a set of representatives of the cosets `g<z>`, is a tiling. If `z` has finite order, let `T = <z>`; a set of representatives of the cosets `g<z>` is a tiling. Suppose `C` is a tiling by `T` with `N C = C`, `N` of finite index. We may replace `N` by a smaller subgroup that is normal and of finite index. Let `c in C`. Then `c z c^(-1) in N`, so `c z = (c z c^(-1)) c in C`. But `cz` lies in `c T` and in `(cz) T`, and `cz != c`. This contradicts uniqueness. QED

## 4. Growth degree at most 2 (items 1 and 2)

By the theorem of Gromov, `G` is virtually nilpotent. It has a torsion-free nilpotent subgroup `N_0` of finite index with the same growth degree `d`. By the formula of Bass and Guivarc'h, `d = sum_i i r_i`, where `r_i` is the rank of the `i`-th quotient of the lower central series of `N_0`. If `N_0` is not abelian, then `r_1 >= 2`, because a nilpotent group whose abelianization has rank at most 1 is virtually cyclic, and a torsion-free virtually cyclic group is abelian. Also `r_2 >= 1`: if the second quotient were finite, all later ones would be finite too, so the commutator subgroup would be finite, hence trivial. So `d >= 4`. So for `d <= 3` the group `N_0` is `Z^d`.

*`d = 0`.* `G` is finite and every tiling is periodic (`N = 1`).

*`d = 1`.* Let `<s>` be an infinite cyclic subgroup of finite index, and let `G` be the disjoint union of `<s> g_1, ..., <s> g_k`. A set `C` in `G` corresponds to a sequence `(x_n)`, `n in Z`, of subsets of `{1, ..., k}`, where `j in x_n` means `s^n g_j in C`. Let `T` be a tile. For `g = s^n g_i` and `t in T` write `g_i t^(-1) = s^(r) g_j` with `r = r(i,t)`, `j = j(i,t)`. Then `g t^(-1) = s^(n+r) g_j`. So by (0) the tilings by `T` are exactly the sequences in which every block of a certain finite length `l` belongs to a certain finite list. There is such a sequence. Some block of length `l` occurs in it at two places `n < n'` with `n' - n >= l`. Repeating the part from `n` to `n' - 1` gives a sequence with period `n' - n`, all of whose blocks of length `l` occur in the first one. It is a tiling invariant under `<s^(n'-n)>`, a subgroup of finite index.

*`d = 2`.* This is (E3) and (E1). QED

## 5. From a quotient up

**Proposition B.** *Let `G` be a group generated by a finite set `S`. Let `M` be a normal subgroup of finite index `k >= 2`, and let `E` be a set with `1 in E` such that `M E = G` uniquely. Put `R = E (S ∪ {1}) E^(-1)`. Assume:*

- *(a) there is a homomorphism `phi` from `M` onto a group `Gamma`, its kernel is generated by one element `w`, and `Gamma` has a never periodic tile `F`;*
- *(b) there are elements `h_e in M`, `e in E`, such that with `t_e = h_e e` every element of `R` outside `M` is of the form `t_e t_(e')^(-1)` with `e, e' != 1`.*

*Then `G` has a never periodic tile.*

*The tile.* We may assume `1 in F`. Let `U` in `M` be a finite set with `1 in U` that `phi` maps bijectively onto `F`. Let `T_0 = {t_e : e in E}` and `T_* = T_0 \ {t_1}`, and

    T_1 = T_* ∪ {w t_1},        T = T_1 ∪ (union of u T_0 over u in U, u != 1).

So the elements of `T` are the `u t_e` with `(u,e) != (1,1)`, and `w t_1`. We have `M t_e = M e`, and these cosets are different for different `e`. Hence `M T_0 = G` uniquely. Two of the listed elements can be equal only if they have the same `e`. If `u t_e = u' t_e`, then `u = u'`. If `w t_1 = u t_1` with `u != 1`, then `w = u`, but `phi(w) = phi(1)` and `phi` is injective on `U`. So the listed elements are distinct, and `T` has `k |U|` elements.

*`T` is a tile.* Let `A F = Gamma` uniquely and `B = phi^(-1)(A)`. For `g in M` there is exactly one `u in U` with `phi(g) phi(u)^(-1) in A`, that is, with `g u^(-1) in B`. So `B U = M` uniquely, and `(b, u, e) -> b u t_e` is a bijection from `B x U x E` to `G`. The elements with `(u,e) = (1,1)` are those of `B t_1`. The map `(b,t) -> b t` on `B x T` differs from this bijection only in that `b t_1` is replaced by `b w t_1`. Since `w` is in the kernel, `b -> b w` is a bijection of `B`. So `B T = G` uniquely.

*A periodic tiling has its blocks on one coset of `M`.* Suppose `C T = G` uniquely and `N C = C`, where `N` has finite index in `G`. Call the elements `c u`, `c in C`, `u in U`, *centers*, and let `D` be the set of all centers. The set `T` contains `u T_*` for all `u in U`, and `T_*` is not empty.

(i) If `(c,u) != (c',u')`, then the sets `c u T_*` and `c' u' T_*` are disjoint, because the elements `u t_e` of `T` are distinct for distinct `(u,e)` and `C T = G` uniquely. So `(c,u) -> c u` is a bijection from `C x U` to `D`. And if `d, d' in D` are distinct, then `d^(-1) d'` is not of the form `t t'^(-1)` with `t, t' in T_*`. By (b): if `d, d' in D` and `d^(-1) d' in R`, then `d^(-1) d' in M`.

(ii) The products `d e`, `d in D`, `e in E`, are distinct. Indeed, if `d e = d' e'`, then `m = d^(-1) d' = e e'^(-1) in R`, so `m in M`, and `m e' = e` gives `m = 1`, `e = e'`.

(iii) `D E = G`. The group `N` acts on `G` by left multiplication, freely and with `[G:N]` orbits, and it preserves `C`, `D` and `D E`. From the bijection `C x T -> G` we see that `C` consists of `[G:N]/|T|` orbits. So `D` consists of `|U| [G:N]/|T| = [G:N]/k` orbits, and by (ii) `D E` consists of `[G:N]` orbits. So it is all of `G`.

(iv) `D` is one coset `d_0 M`. Let `g in G` and `s in S`, and write `g = d e`, `g s = d' e'` by (iii). Then `d^(-1) d' = e s e'^(-1) in R`, so `d M = d' M` by (i). As `S` generates `G`, all elements of `D` lie in one coset `d_0 M`. Since `(d_0 M) E = G` uniquely and `D E = G`, we get `D = d_0 M`.

*Descent.* Replace `C` by `d_0^(-1) C` and `N` by `d_0^(-1) N d_0`. Now `D = M`. As `1 in U`, we have `C ⊂ M`, and `C U = M` uniquely. Let `mu in M`, and look at the unique way to write `mu t_1 = c t` with `c in C`, `t in T`. Since `c` and all `u` lie in `M`, comparing cosets of `M` shows that `t` is `w t_1` or `u t_1` with `u != 1`. So exactly one of the following holds, and in only one way: `mu w^(-1) in C`; or `mu = c u` with `u != 1`. As `C U = M` uniquely, the second statement means that `mu` is not in `C`. Hence `mu in C` if and only if `mu w^(-1) in C`. So `C w = C`, and `C` is invariant under right multiplication by the kernel of `phi`.

Let `A = phi(C)`. Let `gamma in Gamma` and `g in M` with `phi(g) = gamma`. For `u in U`, the element `gamma phi(u)^(-1) = phi(g u^(-1))` lies in `A` if and only if `g u^(-1) in C ker(phi) = C`. This holds for exactly one `u`. So `A F = Gamma` uniquely by (0). And `A` is invariant under `phi(N ∩ M)`, which has finite index in `Gamma`. This contradicts the choice of `F`. QED

*Remark.* Periodicity was used only for the count in (iii) and in the last step.

## 6. The Heisenberg group

Let `G` be the set `Z^3` with `(a,b,c)(a',b',c') = (a+a', b+b', c+c'+ab')`. Then `(a,b,c)^(-1) = (-a, -b, ab-c)`. The group is generated by `S = {x, y}`, `x = (1,0,0)`, `y = (0,1,0)`, and `x y x^(-1) y^(-1) = (0,0,1)` is central. Let `Q` and `F` be as in (E1). Let `m >= 2` be a multiple of `Q`, and

    M = {(ma, mb, mc) : a, b, c in Z},      E = {0, ..., m-1}^3,      w = (0, 0, mQ),
    phi : M -> Z^2 x Z/Q,     phi(ma, mb, mc) = (a, b, c mod Q).

`M` is closed under products, since `(ma,mb,mc)(ma',mb',mc') = (m(a+a'), m(b+b'), m(c+c'+m a b'))`. As `Q` divides `m`, the same formula shows that `phi` is a homomorphism. It is onto, and its kernel is generated by `w`. For `d = (d_1,d_2,d_3)` and `h = (ma,mb,mc)` we have

    d h d^(-1) = (ma, mb, m(c + d_1 b - d_2 a)),                                             (2)

so `M` is normal. Finally `(ma,mb,mc)(i,j,l) = (ma+i, mb+j, mc+l+maj)`. So for a given element of `G` first `i, a` and `j, b` and then `l, c` are determined, and `M E = G` uniquely. The index of `M` is `k = m^3`.

**Lemma C.** *If `m` is large enough, condition (b) of Proposition B holds.*

Proof. Let `Lambda` be the set of all `(ma,mb,mc)` with `|a|, |b| <= 2` and `|c| <= 14m`, and `Lambda'` the set of those with `|a|, |b| <= 1` and `|c| <= 7m`. Choose the elements `h_e`, `e in E`, independently and uniformly in `Lambda`.

*One element `d`.* Let `d = (d_1,d_2,d_3) = e s e'^(-1)` be an element of `R` outside `M`, with `s in {1, x, y}`. With `e = (i,j,l)`, `e' = (i',j',l')` and `s = (sigma,tau,0)` we find `d = (i+sigma-i', j+tau-j', l - l' + i tau + (i' - i - sigma) j')`. So `|d_1|, |d_2| <= m` and `|d_3| <= 2(m-1) + m(m-1) <= 2m^2`.

As `M` is normal and `d` is not in `M`, multiplication by `d` permutes the cosets `M u`, `u in E`, without fixed points. Let `d·u` be the element of `E` with `M (d·u) = d M u = M d u`. All cycles of this permutation of `E` have the same length, namely the order `L >= 2` of `d` in `G/M`. In each cycle we can choose at least `L/3` disjoint pairs `(u, d·u)`. In all of `E` we get at least `m^3/3` disjoint pairs. We drop the pair that contains `1`, if there is one. At least `m^3/3 - 1 >= m^3/6` pairs remain.

Let `(u,v)` be one of them, `v = d·u`. We want `t_v = d t_u`, that is, `h_v v = d h_u u`, or

    h_v = (d h_u d^(-1)) n,        n = d u v^(-1) in M.                                      (3)

*Size of `n`.* Write `n = (n_1,n_2,n_3)`. We have `n_1 = d_1 + u_1 - v_1`, so `|n_1| <= 2m-1`, and `n_1` is a multiple of `m`. So `|n_1| <= m`, and in the same way `|n_2| <= m`. Further `n_3 = d_3 + u_3 - v_3 + d_1 u_2 - n_1 v_2`, so `|n_3| <= 2m^2 + (m-1) + 2m(m-1) <= 4m^2`.

*If `h_u in Lambda'`, then the right side of (3) lies in `Lambda`.* Let `h_u = (ma,mb,mc)` and `n = (m alpha, m beta, n_3)`. By (2) the right side is

    (m(a+alpha), m(b+beta), m(c + d_1 b - d_2 a) + n_3 + m^2 a beta).

The first two coordinates are at most `2m` in absolute value. The last one is at most `m(7m + 2m + 4m + m) = 14m^2`, and it is a multiple of `m`.

*Probability.* We have `|Lambda| = 25(28m+1)` and `|Lambda'| = 9(14m+1)`. So `h_u in Lambda'` has probability at least `(9/25)(1/2)`. Given `h_u` in `Lambda'`, the equation (3) holds with probability `1/|Lambda| >= 1/(725m)`, since `h_v` is independent of `h_u`. Hence `t_v = d t_u` has probability at least `9/(50·725 m) >= 1/(5000m)`. Different pairs are disjoint, so these events are independent. The probability that `t_v = d t_u` fails for all chosen pairs is at most `(1 - 1/(5000m))^(m^3/6) <= exp(-m^2/30000)`.

*All `d`.* The set `R` has at most `3 m^6` elements. For large `m` we have `3 m^6 exp(-m^2/30000) < 1`. So there is a choice of the `h_e` for which every `d in R` outside `M` is `t_v t_u^(-1)` with `u, v != 1`. QED

By Proposition B with a large multiple `m` of `Q`, **the Heisenberg group has a never periodic tile.**

## 7. Growth degree at least 3 (item 3)

Let `N_0` be as in Section 4. If `N_0` is abelian, it is `Z^d` with `d >= 3`, and contains `Z^3`. If not, let `x` be an element of the second term of the upper central series that is not central, and `y` an element that does not commute with `x`. Then `z = x y x^(-1) y^(-1)` is central and has infinite order. So there is a homomorphism from the Heisenberg group onto `<x, y>` that maps `(0,0,1)` to `z`. If its kernel were not trivial, it would contain a nontrivial element of the center, since the Heisenberg group is nilpotent; but the powers of `z` are distinct. So `N_0` contains the Heisenberg group. In both cases `G` has a never periodic tile, by (E2), Section 6 and Section 1. QED

## 8. Virtually polycyclic groups (item 7)

Let `G` be virtually polycyclic without a never periodic tile. By the above, `G` contains neither `Z^3` nor the Heisenberg group. By a theorem of Mal'cev, `G` has a torsion-free subgroup `P` of finite index with a nilpotent normal subgroup `N_1` such that `P/N_1` is free abelian of finite rank. As in Section 7, every torsion-free nilpotent subgroup of `G` is abelian. It is finitely generated, as all subgroups of `G` are, hence `Z^i` with `i <= 2`. Let `N_1 = Z^r`, `r <= 2`. Conjugation gives a homomorphism `P -> GL_r(Z)` that is trivial on `N_1`, so its image is an abelian group. Abelian subgroups of `GL_2(Z)` are virtually cyclic. So after passing to a subgroup of finite index in `P` that contains `N_1` we may assume that the image is trivial or infinite cyclic.

The kernel `K` of `P -> GL_r(Z)` centralizes `N_1`, and `K/N_1` is abelian. So `K` is nilpotent, and `K = Z^i` with `i <= 2`. If the image is trivial, then `P = K`. If it is generated by a matrix `A` of infinite order, then `r = 2`, so `K` contains `N_1 = Z^2` with finite index. As `K/N_1` is a subgroup of the free abelian group `P/N_1`, we get `K = N_1`, and `P = Z^2 x|_A Z`. Suppose `A` had an eigenvalue of absolute value 1. The product of the two eigenvalues is `1` or `-1`, so both have absolute value 1. They are real, since a matrix in `GL_2(Z)` with two complex conjugate eigenvalues of absolute value 1 has trace `-1`, `0` or `1` and finite order. So they are `1` or `-1`. Then `A^2` would be unipotent and not the identity, and `Z^2 x|_(A^2) Z` would be a torsion-free nilpotent subgroup of `G`, not abelian. This is excluded. QED
