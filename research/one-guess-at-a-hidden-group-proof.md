---
rg: 2
id: one-guess-at-a-hidden-group-proof
kind: route
title: "In one and the same world each of n+1 names must have been said with the promised probability, and a random level reaches this bound; the levels are counted in the modular lattice of normal subgroups up to finite index"
target: one-guess-at-a-hidden-group
requires: []
---

All groups are finitely generated. *Two worlds `N`, `N'` agree up to `s`* if `N n B(s) = N' n B(s)`. Then a rule behaves in both worlds in the same way up to time `s`, with the same random bits. The sets of worlds that agree with a given one up to `s` form a basis of open and closed sets of `N(G)`.

## 1. Theorem 1

**1.1. Upper bound.** *If `N(G)^(n)` is not empty, then `χ_k(G) <= k/(n+1)`.*

Let a rule make at most `k` statements and be right in every world with probability at least `p`, and let `ε > 0`. We choose worlds `x_0, ..., x_n`, all different, with `x_i` in `N(G)^(n-i)`, and times `s_0 <= s_1 <= ... <= s_n` such that

- in the world `x_i` the rule names `x_i` at some time `<= s_i` with probability at least `p - ε`;
- `x_i` and `x_j` agree up to `s_i` for `i < j`.

Start with any `x_0` in `N(G)^(n)`. The time `s_i` exists, because the event "the last statement is `x_i`" is contained in the increasing union of the events "`x_i` is named up to time `s`". We take `s_i >= s_(i-1)` so large that `x_i` does not agree up to `s_i` with any of `x_0, ..., x_(i-1)`. For `i < n`, `x_i` is an accumulation point of `N(G)^(n-i-1)`, so this set contains some `x_(i+1) != x_i` that agrees with `x_i` up to `s_i`. It is different from `x_0, ..., x_(i-1)`, too, and it agrees with `x_j` up to `s_j` for `j <= i`.

Now look at the world `x_n`. For each `i` the rule behaves there up to time `s_i` as in `x_i`. So it names `x_i` with probability at least `p - ε`. The expected number of different names is at least `(n+1)(p-ε)`, and it is at most `k`. As `ε` was arbitrary, `p <= k/(n+1)`.

**1.2. No such `n`.** `N(G)` is not empty and compact. If all `N(G)^(n)` are nonempty, then `χ_k(G) = 0` by 1.1. Otherwise there is a least `n` with `N(G)^(n+1)` empty. (If `N(G)` is uncountable, it contains a nonempty perfect set, which lies in all `N(G)^(n)`; so then `χ_k(G) = 0`.)

**1.3. Lower bound.** Let `N(G)^(n+1)` be empty. The *rank* of `x` is the `j` with `x` in `N(G)^(j)` and not in `N(G)^(j+1)`. As `x` is not an accumulation point of `N(G)^(j)`, there is a time `r(x)` such that `x` is the only world of rank at least `j` in the set `U_x` of all worlds that agree with `x` up to `r(x)`.

We may assume `k <= n+1`. The rule chooses a random set `J` of `k` of the numbers `0, ..., n`, all such sets with the same probability. At time `r` it names `x` if the rank of `x` is in `J`, `r(x) <= r`, what it has seen is `x n B(r)`, and `x` has not been named before.

Let `N` be the hidden world, and suppose that `x` and `y` are both named at some times, or that both could be named at the same time. Then `N` is in `U_x` and in `U_y`. Say `x` can be named at time `r` and `y` at time `r' >= r`. Then `y` agrees with `N` up to `r'` and `N` agrees with `x` up to `r >= r(x)`. So `y` is in `U_x`, and `y = x` or `y` has smaller rank than `x`. Hence at each time there is at most one candidate for each rank; if at the same time there are candidates `x, y` of different rank, then by symmetry each has smaller rank than the other, which is impossible. So the rule is well defined, and the ranks of its statements strictly decrease. So there are at most `k` statements.

If the rank of the hidden world `N` is in `J`, then `N` is named at time `r(N)` at the latest. If `y != N` were named later, then `y` would have smaller rank than `N`; but `N` lies in `U_y`, where `y` is the only world of at least its own rank. So nothing is named after `N`. So the rule is right in `N` with probability at least `k/(n+1)`. This proves Theorem 1. `χ_1(G) = 1` means that `N(G)` has no accumulation point, that is, that the compact space `N(G)` is finite. `[]`

## 2. The lattice of normal subgroups up to finite index

**2.1.** Let `A <= B` be normal subgroups of `G`. The normal subgroups of `G` between `A` and `B` form a modular lattice with `M ∧ M' = M n M'` and `M ∨ M' = MM'`. Write `M ~ M'` if `M n M'` has finite index in `M` and in `M'`. This is an equivalence relation. If `M ~ M'`, then `MK ~ M'K`, because `(M n M')K` has index at most `[M : M n M']` in `MK`; and `M n K ~ M' n K`, because `M n M' n K` has index at most `[M : M n M']` in `M n K`. So the classes form a lattice `L_G(A,B)`, and it is modular, since the modular law is an identity. Let `l_G(A,B)` be the supremum of the lengths `n` of chains `x_0 < ... < x_n` in it. Such a chain comes from a chain of subgroups: choose `R_i` in `x_i` and replace it by `R_0 R_1 ... R_i`. So `l(G) = l_G(1,G)` and `l_G(A) = l_G(1,A)`; also `l_G(A,G) = l(G/A)`.

**2.2. Additivity.** *In a modular lattice with 0 and 1 the length of `[0,1]` is the length of `[0,a]` plus the length of `[a,1]`.* Chains in the two intervals can be put together. Conversely, if `x < y`, then `x ∧ a < y ∧ a` or `x ∨ a < y ∨ a`: otherwise `y = y ∧ (y ∨ a) = y ∧ (x ∨ a) = x ∨ (y ∧ a) = x ∨ (x ∧ a) = x`. So a chain of length `n` gives chains in the two intervals whose lengths have the sum at least `n`. `[]`

So `l(G) = l_G(A) + l(G/A)` for every normal subgroup `A`. If `l(G)` is finite and `A` is infinite, then `l(G/A) < l(G)`, because `l_G(A) >= 1`. If `A` is finite, `l(G/A) = l(G)`. Clearly `l(G) = 0` if and only if `G` is finite.

## 3. Theorem 2

Let `G` be in `R`. Quotients of groups in `R` are in `R`. In a group `P` in `R` there is a greatest finite normal subgroup `τ(P)`: the product of two finite normal subgroups is one, and ascending chains stop.

**3.1. Deep steps.** *Let `Q` be in `R` with a finite generating set, `l(Q) >= n >= 1`, and `s >= 0`. Then there is an infinite normal subgroup `K` of `Q` that contains no element `!= 1` of length at most `s`, with `l(Q/K) >= n-1`. If `l(Q) = n`, then `l(Q/K) = n-1`.*

Take a chain `1 = M_0 < M_1 < ... < M_n` with infinite indices. As `Q` is residually finite, there is a normal subgroup `D` of finite index that contains no element `!= 1` of length at most `s`. Let `K = M_1 n D`. It has finite index in `M_1`, so it is infinite, and the chain `K < M_2 < ... < M_n` has infinite indices. So `l(Q/K) >= n-1`. If `l(Q) = n`, then `l(Q/K) < n` by Section 2. `[]`

**3.2. Upper bound, also for less information.** Let `l(G) >= n`. Consider rules that state some information `f(N)` about the world `N`, and call them right if the last statement is `f(N)`. We proceed as in 1.1, with `x_0 = 1`. If `x_i` is found with `l(G/x_i) >= n-i >= 1`, we apply 3.1 to `Q = G/x_i` and `s = s_i`, and let `x_(i+1)` be the preimage of `K`. It agrees with `x_i` up to `s_i`: an element of `B(s_i)` in `x_(i+1)` has its image in `K`, so the image is 1. This gives worlds `x_0 < x_1 < ... < x_n` with infinite indices, and the count in 1.1 shows: *if `f(x_0), ..., f(x_n)` are different, then the chance for `f` with `k` statements is at most `k/(n+1)`.*

They are different

- for `f(N) = N`. So `χ_k(G) <= k/(l(G)+1)`, and `χ_k(G) = 0` if `l(G)` is infinite;
- for `f(N) = l(G/N)`, if `l(G) = n` is finite, since then `l(G/x_i) = n-i`;
- for `f(N) = l(G/N)`, if `l(G)` is infinite, with another choice of the worlds. Let `x_0` be maximal among the normal subgroups `N` with `l(G/N)` infinite. For given `n >= 1`, 3.1 gives `x_1 > x_0` with `l(G/x_1) >= n-1`, and `m = l(G/x_1)` is finite. From here on 3.1 gives `x_2, ..., x_(m+1)` with the values `m-1, ..., 0`. So at least `n+1` different values occur, and the chance is at most `k/(n+1)`, for every `n`; so it is 0;
- if `f(N)` is the isomorphism type of `G/N`. A group `Q` in which ascending chains of normal subgroups stop is not isomorphic to `Q/K` with `K != 1`: a surjective map `Q -> Q` with kernel `K != 1` would have powers with strictly increasing kernels;
- if `G` is virtually polycyclic and `f(N)` is the Hirsch length of `G/N`, because an infinite virtually polycyclic group has Hirsch length at least 1 and the Hirsch length is additive.

**3.3. The rule.** Let `l(G) = n` be finite and `k <= n+1`. In the world `N` let `N_r` be the normal subgroup of `G` generated by `N n B(r)`, and `P_r = G/N_r`. These are known at time `r`. (`B(r)` is the ball of `G`, and `N n B(r)` stands for the closed words.) Say that time `r` is *clear* if every element of `τ(P_r)` is the image of an element of `B(r)`.

*If `r` is clear, `r' > r` and `N_(r') != N_r`, then `l(P_(r')) < l(P_r)`.* Let `K = N/N_r`. If the image in `P_r` of an element `g` of `B(r)` lies in `K`, then `g` is in `N n B(r)`, so its image is 1. As `r` is clear, `K n τ(P_r) = 1`. So `K` has no finite subgroup `!= 1` that is normal in `P_r`. The subgroup `N_(r')/N_r` of `K` is normal and not 1, hence infinite, and Section 2 gives the claim.

The rule chooses a random set `J` of `k` of the numbers `0, ..., n`. At a clear time `r` with `l(P_r)` in `J` it names `N_r`, if this was not its last statement. By what was just shown the numbers `l(P_r)` of its statements strictly decrease. So it makes at most `k` statements. As ascending chains stop, `N` is generated as a normal subgroup by finitely many elements, so `N_r = N` for all large `r`; and as `τ(G/N)` is finite, all large `r` are clear. So if `l(G/N)` is in `J`, the last statement is `N`. This has probability `k/(n+1)`. From the correct name one can read off all other information, so the bounds in 3.2 are attained, too. For `k = 1` and `f(N) = l(G/N)` the blind guess of a random number from `0, ..., n` has the same chance. This proves Theorem 2. `[]`

## 4. Theorem 3

**4.1. Products.** Let `G` and `H` be in `R`. Ascending chains of normal subgroups `N` of `G x H` stop, because `N < N'` implies that `N n G < N' n G` or that the images in `H` are different. Let `N` be normal in `G x H`. We show that `(G x H)/N` is residually finite. We divide by `(N n G) x (N n H)` and may assume `N n G = N n H = 1` (the new groups `G`, `H` are quotients of the old ones, so in `R`). Then `N` is the graph of an isomorphism `φ: C -> C'` of subgroups `C` of `G` and `C'` of `H`. As `[N,G] <= N n G = 1`, `C` is central in `G`, and `C'` is central in `H`. All subgroups of `C` are normal in `G`, so ascending chains in `C` stop, and `C` is a finitely generated abelian group. Let `(g,h)` be not in `N`. If `g` is not in `C` or `h` is not in `C'`, then `(g,h)` has a nontrivial image in `G/C x H/C'`, which is a residually finite quotient of `(G x H)/N`. Otherwise `(g,h)` is equal, modulo `N`, to `(c,1)` with `1 != c` in `C`. Choose a subgroup `E` of finite index in `C` that does not contain `c`. As `G/E` is residually finite and `C/E` is finite, there is a normal subgroup `D` of finite index in `G` with `D n C = E`. In the same way there is `D'` in `H` with `D' n C' = φ(E)`. If `(c,1)` were in `N(D x D')`, then `(c,1) = (e,φ(e))(d,d')` with `e` in `C`. Then `d'` is in `D' n C' = φ(E)`, so `e` is in `E`, and `d = e^(-1)c` is in `D n C = E`; so `c` is in `E`, a contradiction. So `(c,1)` survives in a finite quotient.

The normal subgroups of `G x H` that lie in `G` are the normal subgroups of `G`. So part 1 follows from Section 2.

**4.2. Finite index.** Let `H` be in `R`, normal of index `k` in `K`. If `N_1 <= N_2 <= ...` are normal in `K`, then the groups `N_i n H` are constant from some `i` on, and `[N_i : N_i n H] <= k`; so the `N_i` become constant. If `N` is normal in `K`, then `HN/N`, a quotient of `H`, is residually finite and of finite index in `K/N`; so `K/N` is residually finite. So `K` is in `R`.

*`l(K) <= l(H)`.* If `N' < N` are normal in `K` with infinite index, then so are `N' n H < N n H`, because `N n H` has finite index in `N`.

*`l(H) <= k l(K)`.* We may assume that `n = l(K)` is finite. Take a chain `1 = N_0 < ... < N_n` for `K` and put `M_i = N_i n H`. By 2.2, `l(K/N_n) = 0`, so `N_n` has finite index in `K`, and `M_n` has finite index in `H`. By 2.2 it is enough to show `l_H(M_(i-1), M_i) <= k`. The group `K` acts by conjugation on `L = L_H(M_(i-1), M_i)`, and `H` acts trivially. So `Γ = K/H` acts. Let the class of `M` be fixed. Then `M` is commensurable with its conjugates in `K`, of which there are at most `k`. So `M` is commensurable with their intersection, which is normal in `K`. Let `M'` be a normal subgroup of `K` between `M_(i-1)` and `M_i`. As `M_(i-1) ~ N_(i-1)`, also `M' = M' M_(i-1) ~ M' N_(i-1)`. By 2.2, `l_K(N_(i-1), N_i) = 1`, so `M' N_(i-1)` is commensurable with `N_(i-1)` or with `N_i`, and `M'` with `M_(i-1)` or with `M_i`. So only 0 and 1 are fixed by `Γ`, and `0 != 1`.

Ascending chains in `L` stop: a chain of classes comes from a chain of normal subgroups of `H`, as in 2.1. So there is a maximal element `m < 1` of `L`. Let `m_1, ..., m_k` be the elements `gm`, `g` in `Γ`, and `p_j = m_1 ∧ ... ∧ m_j`, `p_0 = 1`. The element `p_k` is fixed by `Γ` and is not 1, so `p_k = 0`. The interval `[p_j, p_(j-1)] = [m_j ∧ p_(j-1), p_(j-1)]` is isomorphic to `[m_j, m_j ∨ p_(j-1)]`, because `L` is modular, and this has length at most 1, because `m_j` is maximal. By 2.2 the length of `L` is at most `k`.

*Both bounds occur.* `Z^2` has index `k` in `Z^2 x Z/k`, and here `l = 2` for both. For the upper bound let `S = SL_3(Z)`. Its normal subgroups are 1 and subgroups of finite index (Mennicke; Bass, Milnor and Serre), so `S` is in `R` and `l(S) = 1`. Let `H = S^k` and let `K` be the semidirect product of `H` with `Z/k`, which permutes the factors cyclically. Then `l(H) = k`. Let `N` be an infinite normal subgroup of `K`. Then `N n H` is infinite, so its projection to some factor is infinite, and by the cyclic symmetry the projection `D` to every factor `S_i` is an infinite normal subgroup of `S_i`, hence of finite index. The commutator group `[N n H, S_i] = [D, S_i]` lies in `N n S_i`. It is not 1, since otherwise `D` would be central in `S_i`. So `N n S_i` has finite index in `S_i` for all `i`, and `N` has finite index in `K`. So `l(K) = 1`.

**4.3. Polycyclic groups.** Virtually polycyclic groups are in `R`: all their subgroups are finitely generated, and they are residually finite (Hirsch), as are their quotients, which are virtually polycyclic. The Hirsch length `h` is additive, and is at least 1 for infinite groups. So `l(G) <= h(G)`.

*Nilpotent groups: `l(H) = h(H)`.* An infinite finitely generated nilpotent group has an infinite centre, so it has a central subgroup `C` that is infinite cyclic. By 2.2, `l(H) = l_H(C) + l(H/C) = 1 + l(H/C)`, and `h(H) = 1 + h(H/C)`. Induction on `h(H)`. So a virtually nilpotent group has a subgroup `H` of finite index with `l(H) = h(H)`.

*Conversely* let `H` have finite index in `G` and `l(H) = h(H) = h`. Take a chain `1 = N_0 < ... < N_h` of normal subgroups of `H` with infinite indices. The groups `E_i = N_i/N_(i-1)` have Hirsch length at least 1, and the sum is at most `h`. So each has Hirsch length 1, and `N_h` has finite index in `H`. So `E_i` has an infinite cyclic subgroup of finite index. As `E_i` is finitely generated, it has only finitely many subgroups of this index; their intersection `C_i` is characteristic, infinite cyclic and of finite index in `E_i`. Let `V` be the subgroup of all elements of `N_h` that act trivially, by conjugation, on `C_i` and on `E_i/C_i` for all `i`. It has finite index in `H`, since the automorphism groups of `C_i` and `E_i/C_i` are finite. Let `C_i'` be the preimage of `C_i` in `N_i`. In the series `V n N_0 <= V n C_1' <= V n N_1 <= V n C_2' <= ... <= V n N_h = V` every factor embeds in some `C_i` or `E_i/C_i`, and `V` acts trivially on it. So this is a central series, `V` is nilpotent, and `G` is virtually nilpotent.

By Milnor and Wolf, a virtually polycyclic group has polynomial growth if and only if it is virtually nilpotent. This proves Theorem 3. `[]`

## 5. The examples

- `Z^d` and nilpotent groups: 4.3.
- `Z^2 x| Z` with a matrix `A` in `GL_2(Z)` without an eigenvalue that is a root of unity: the eigenvalues are irrational, because a rational eigenvalue would be `1` or `-1`. So a subgroup of `Z^2` that is invariant under `A` is 0 or has finite index, and `l = 1 + 1`.
- `BS(1,n) = Z[1/n] x| Z`: a nonzero subgroup of `Z[1/n]` that is invariant under multiplication by `n` and `1/n` is a nonzero ideal, so it has finite index; `l = 1 + 1`. `Z/2 wr Z`: the nonzero ideals of `F_2[t,1/t]` have finite index; `l = 1 + 1`. Finitely generated metabelian groups are in `R` by P. Hall (1954, 1959).
- `SL_n(Z)`, `n >= 3`: every normal subgroup is central, so finite, or has finite index (Mennicke; Bass, Milnor and Serre). So ascending chains stop. The group is residually finite, and so is its quotient by a finite normal subgroup `F`: a normal subgroup of finite index that meets `F` in 1 embeds in the quotient, with finite index. So `SL_n(Z)` is in `R` and `l = 1`; for the powers use Theorem 3.
- Let `Γ` be a discrete cocompact group of motions of `R^d`, `T` its group of translations, `F = Γ/T` its finite point group. Then `l(Γ) = l_Γ(T) + l(F) = l_Γ(T)`. The subgroups of `T` that are normal in `Γ` are those invariant under `F`. Up to finite index they are the `F`-invariant subspaces of `T ⊗ Q`. So `l(Γ)` is the length of this representation, that is, the number of its irreducible summands.
- *Dimension 2.* If the point group contains a rotation of order 3, 4 or 6, then no rational line is invariant, and `l = 1`. These are p3, p3m1, p31m, p4, p4m, p4g, p6, p6m. In the other 9 cases the point group is generated by commuting maps of order at most 2 and can be diagonalised over `Q`, so `l = 2`.
- *Dimension 3.* The point groups of the triclinic, monoclinic and orthorhombic groups consist of commuting maps of order at most 2 and can be diagonalised over `Q`: `l = 3`. In the tetragonal, trigonal and hexagonal groups there is exactly one axis of order 3, 4 or 6 (of a rotation or of a rotation times `-1`). It and the plane orthogonal to it are invariant and rational, and no rational line in the plane is invariant: `l = 2`. The cubic point groups contain the rotation group of the tetrahedron, which is irreducible: `l = 1`. The numbers of space groups are 2, 13 and 59; 68, 25 and 27; 36 (International Tables for Crystallography, Volume A).

## 6. Theorem 4

Let `G~` be the group of the matrices with rows `(1, x, z)`, `(0, 2^n, y)`, `(0, 0, 1)`, with `x, y, z` in `Z[1/2]` and `n` in `Z`. Let `e_12(x)`, `e_23(y)`, `e_13(z)` be the elementary matrices and `d` the diagonal matrix with entries 1, 2, 1. The group `G~` is generated by `d`, `e_12(1)` and `e_23(1)`: conjugation by `d` multiplies `x` by `1/2` and `y` by 2, and `[e_12(x), e_23(y)] = e_13(xy)`. The matrices `e_13(z)` are central. (This is a well known kind of example of P. Hall.) Let `G = G~/e_13(Z)`, and let `C`, isomorphic to `Z[1/2]/Z`, be the image of `e_13(Z[1/2])` in `G`.

**6.1.** *A normal subgroup `N` of `G` that is not contained in `C` contains `C`.* Let `g` be in `N`, not in `C`, with entries `x, y, z, n`. For `v` in `Z[1/2]`

- `g e_23(v) g^(-1) = e_23(2^n v) e_13(xv)`, so `[g, e_23(v)] = e_23((2^n - 1)v) e_13(xv)`;
- if `n = 0`, then `[g, e_12(v)] = e_13(-vy)`.

If `n != 0`, the first formula with `v = 1` gives an element of `N` with `n = 0` and `y != 0`. So we may assume `n = 0` and `x != 0` or `y != 0`. Then `N` contains the image of `e_13(qZ[1/2])` for some `q != 0` in `Z[1/2]`, and `qZ[1/2] = aZ[1/2]` with an odd whole number `a`. Multiplication by `a` is surjective on `Z[1/2]/Z`. So `N` contains `C`.

**6.2.** The proper subgroups of `C` are the cyclic groups `C_j` with `2^j` elements, `j >= 0`. So `N(G)` consists of the `C_j` and of the normal subgroups that contain `C`. Each `C_j` is an isolated point, because it is the only normal subgroup that contains `C_j` and not `C_(j+1)`. The `C_j` converge to `C`. Every `N` that contains `C` and is not `C` contains an element outside `C`, and all `N'` with this element contain `C`. So near such an `N` the space `N(G)` is equal to `N(G/C)`. So for `j >= 1` the sets `N(G)^(j)` and `N(G/C)^(j)` differ at most by the point `C`. The next paragraph shows that `N(G/C)^(3)` contains `C` and that `N(G/C)^(4)` is empty. Then `N(G)^(3)` contains `C`, and `N(G)^(4)` could contain at most `C`. But `C` is not an accumulation point of `N(G)^(3)`, which is equal to `N(G/C)^(3)`. So `N(G)^(4)` is empty.

The group `G/C` is `Z[1/2]^2 x| Z`, metabelian and finitely generated, so it is in `R`. The generator of `Z` acts by `t(x,y) = (x/2, 2y)`. If `U` is an invariant subgroup of `Z[1/2]^2` and `(x,y)` is in `U`, then `(2t - 1)(x,y) = (0,3y)` and `(t - 2)(x,y) = (-3x/2, 0)` are in `U`. So `U` is commensurable with the product of its intersections with the two factors, and these are 0 or of finite index in the factor, as for `BS(1,2)`. So `l_(G/C)(Z[1/2]^2) = 2` and `l(G/C) = 3`. By Theorems 1 and 2 `N(G/C)^(3)` is not empty and `N(G/C)^(4)` is empty. The trivial subgroup of `G/C` is in `N(G/C)^(3)`: by 3.1 and induction, in a group `Q` in `R` with `l(Q) >= j` the trivial subgroup is in `N(Q)^(j)`. So `χ_1(G) = 1/4`. (An infinite subgroup of `C` is equal to `C`. So `l_G(C) = 1` and `l(G) = 4`. Every subgroup of `C x C` is the product of a finite group and of at most two copies of `C`, and if `U < V` has infinite index, then `V` has more copies than `U`. So `l_(G x G)(C x C) = 2`, and `l(G x G) = 2 + 3 + 3 = 8` by Theorem 3 for `G/C x G/C`.)

**6.3.** Every automorphism `u` of `C` gives a subgroup `{(c, u(c)) : c in C}` of `G x G`. It is central, so normal, and different `u` give different subgroups. The automorphism group of `Z[1/2]/Z` is the group of units of the 2-adic integers, which is uncountable. So `N(G x G)` is uncountable, and `χ_k(G x G) = 0` for all `k` by 1.2. `[]`

## 7. Theorem 5

Let the unknown group be `F/N`, where `F` is the free group with `m` generators. Let `N_r` be the normal subgroup generated by the elements of `N` of length at most `r`, and `P_r = F/N_r`. The rule is: at time `r` name `P_r` if it is virtually polycyclic, if every element of its greatest finite normal subgroup is a product of at most `r` generators and inverses of generators, and if it was not the last statement.

If `P_r` is virtually polycyclic, then so is its quotient `F/N`. So for other groups the rule is silent for ever. If `F/N` is virtually polycyclic, it is finitely presented, so `N_r = N` for all large `r`, and the last statement is right. If `r` is the time of the first statement `P`, then all later `P_(r')` are quotients of `P`, and the argument of 3.3 shows that `l` strictly decreases from one statement to the next. So there are at most `l(P)` further statements. `[]`

(The bound `l(P)` cannot be improved. Let a rule without random bits be right for all quotients of `P`. Then some quotient of `P` forces it to make `l(P)` further statements after it has named `P`: in 3.2, for `G = P`, let `s_i` be a time after its last statement in the world `x_i`. In the world `x_n` it then names `x_0`, that is `P`, and after that `x_1, ..., x_n` in this order, with `n = l(P)`.)
