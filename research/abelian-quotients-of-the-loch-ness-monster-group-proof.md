---
rg: 2
id: abelian-quotients-of-the-loch-ness-monster-group-proof
kind: route
title: "Infinite products solve infinitely many equations at once; patterns with values in the group and an ultrapower give the converse"
target: abelian-quotients-of-the-loch-ness-monster-group
requires:
  - loch-ness-monster-group-maps-onto-every-finite-group
---

`L` is the surface of infinite genus with one end, `p` a point of `L`, `L* = L - {p}`, `H = Map(L*)`. [FQ] is the proof page `loch-ness-monster-group-maps-onto-every-finite-group-proof`. Abelian groups are written additively. For `f in Map(L)` let `[f]` be its class in the abelianization `H_1 = H_1(Map(L); Z)`. The class of a mapping class with compact support is 0, since it lives on a compact subsurface of genus at least 3 with one boundary circle, and the mapping class group of such a surface is perfect (Powell, Harer).

## 1. One pair of ring systems for countably many mapping classes

**Lemma 1.** *Let `f_1, f_2, ...` be homeomorphisms of `L` that preserve the orientation. There are compact subsurfaces `R_1, R_2, ...` of `L` with disjoint interiors and compact subsurfaces `R'_1, R'_2, ...` of `L` with disjoint interiors, both leaving every compact set, such that each `f_n` is a product `c_n g_n g'_n`, where `c_n` has compact support, `g_n` is a product of homeomorphisms `g_(n,j)`, `j >= 1`, supported in `R_j` and equal to the identity on its boundary, and `g'_n` is such a product for the `R'_j`.*

*Proof.* Choose compact subsurfaces `D_1 < D_2 < ...` with union `L`, each with one boundary circle and in the interior of the next, such that

    f_n(D_k) and f_n^-1(D_k) lie in the interior of D_(k+1) for all n <= k.

This is possible, since for each `k` these are finitely many compact sets. Put `R_j = D_(3j+1) - int D_(3j-1)` and `R'_j = D_(3j+3) - int D_(3j)`.

Fix `n`, write `f = f_n`, and let `k = 3j` with `k - 1 >= n`. Then `D_(k-1) < f(D_k) < D_(k+1)`, each in the interior of the next; the first inclusion holds because `f^-1(D_(k-1))` lies in the interior of `D_k`. The surfaces `D_k - int D_(k-1)` and `f(D_k) - int D_(k-1)` are connected with two boundary circles and have the same genus, since `f(D_k)` and `D_k` have the same genus. The same holds for `D_(k+1) - int D_k` and `D_(k+1) - int f(D_k)`. So there is a homeomorphism `h_j` of `L`, supported in `R_j`, that maps `D_k` to `f(D_k)`; and we can choose it equal to `f` near `dD_k`. Let `g_n` be the product of these `h_j` over all `j` with `3j - 1 >= n`. Then `g_n^-1 f` is the identity near `dD_(3j)` for all these `j`, and maps `D_(3j)` to itself. So it is a product of a homeomorphism supported in `D_(3i)`, for the smallest such `i`, and homeomorphisms supported in the `R'_j`, `j >= i`, which are the identity near the boundary of `R'_j`. These commute. So `f = g_n c g'_n` with `c` of compact support, and `g_n c = c_n g_n` with `c_n = g_n c g_n^-1`, which has compact support. QED

## 2. The abelianization solves infinite systems

**Lemma 2.** *For every sequence `a_1, a_2, ...` in `H_1` there are `x_1, x_2, ...` in `H_1` with*

    x_n = a_n + (n+1) x_(n+1)   for all n >= 1.

*Proof.* Let `a_n = [f_n]`, and take `g_n, g'_n` from Lemma 1. Then `a_n = [g_n] + [g'_n]`. If we solve the system for `[g_n]` and for `[g'_n]`, the sum of the solutions solves it for `a_n`. So let `f_n = g_n` be the product of `g_(n,j)`, `j >= 1`, with `g_(n,j)` supported in `R_j` and equal to the identity on its boundary. For each `j` define homeomorphisms `y_(n,j)` with the same property by

    y_(n,j) = 1 for n > j,   y_(n,j) = g_(n,j) y_(n+1,j)^(n+1) for n = j, j-1, ..., 1.

Let `y_n` be the product of all `y_(n,j)`, `j >= 1`. The `R_j` have disjoint interiors and leave every compact set, so this is a homeomorphism. The homeomorphisms `y_n` and `g_n y_(n+1)^(n+1)` agree on `R_j` for all `j >= n`, and outside all `R_j` both are the identity. So they differ by a homeomorphism with compact support, and `[y_n] = [g_n] + (n+1) [y_(n+1)]`. The proof for `g'_n` is the same. QED

In the language of abelian groups: `H_1` is *cotorsion*, that is, `Ext(Q, H_1) = 0`; for `Q` is the direct limit of `Z -> Z -> Z -> ...` with the maps `2, 3, 4, ...`, and `Ext(Q, H_1)` is the obstruction to solving these systems. We do not use this.

**Lemma 3.** *Let `A` be a countable abelian group such that for every sequence `(a_n)` in `A` the system of Lemma 2 has a solution in `A`. Then `A` is a direct sum `D + B` with `D` divisible and `B` of bounded exponent.*

*Proof.* From the first `n` equations of a solution we get

    x_1 = s_n + (n+1)! x_(n+1),   s_n = 1! a_1 + 2! a_2 + ... + n! a_n.      (*)

*Claim: there is `n` with `n! A = m! A` for all `m >= n`.* Suppose not. Then there are infinitely many `m` with `m! A != (m+1)! A`. Let `c_1, c_2, ...` be a list of all elements of `A`. We choose the sequence `(a_n)` step by step. Suppose that `a_1, ..., a_t` are chosen and that `c_1, ..., c_(i-1)` are treated. Take `m > t` with `m! A != (m+1)! A`, and `a in A` with `m! a` not in `(m+1)! A`. Put `a_(t+1) = ... = a_(m-1) = 0`. The elements `c_i - s_t` and `c_i - s_t - m! a` are not both in `(m+1)! A`. So we can choose `a_m = 0` or `a_m = a` such that `c_i - s_m` is not in `(m+1)! A`. By (*) then `x_1 != c_i` for every solution. After all steps `x_1` is none of the elements of `A`, a contradiction.

Let `D = n! A` with `n` from the claim. For a prime `q` the number `q n!` divides `(qn)!`, so `D = (qn)! A` is contained in `q n! A = q D`. So `D` is divisible, hence a direct summand, `A = D + B`, and `B = A/D` satisfies `n! B = 0`. QED

A quotient of `Map(L)` that is abelian is a quotient of `H_1`, and Lemma 2 passes to quotients. So by Lemma 3 every countable abelian quotient of `Map(L)` is a divisible group plus a group of bounded exponent.

**The same from printed results.** This half also follows from two papers, without Lemmas 1 to 3. Conner, Corson and Kent, *Homomorphisms from topological groups to inverse limits*, [arXiv:2607.01411](https://arxiv.org/abs/2607.01411), Theorem 8: if `G` is a completely metrizable group and `phi : G -> E` a homomorphism to a countable group that is residually of bounded exponent, then there is a neighbourhood `V` of 1 such that `phi(V)` is a subgroup in which all abelian subgroups have bounded exponent. Lanier and Vlamis, [arXiv:2105.11280](https://arxiv.org/abs/2105.11280): `Map(L)` has a dense conjugacy class `K`. Let `phi : Map(L) -> A` be surjective, `A` countable and abelian, let `A_1` be the intersection of all `nA`, and apply Theorem 8 to `Map(L) -> A/A_1`. The class `K` goes to one element `a`. Each set `gV` meets `K`, so the image of `g` is in `a - phi(V)`, for all `g`; with `g = 1` one sees that `a` is in `phi(V)`. So `A/A_1 = phi(V)` has bounded exponent, that is `nA < A_1` for some `n > 0`. So `nA < mnA` for all `m > 0`, and `nA` is divisible.

## 3. The converse

Let `A = D + B` be countable, `D` divisible, `B` of bounded exponent. Let `a_1, a_2, ...` be a list of the elements of `A`, repetitions allowed.

We repeat sections 1 to 4 of [FQ] with values in `A`. In the `k`-th ring we use quasi-lines `A_0` and `A_(c,i)`, `1 <= c <= k`, `1 <= i <= k`, and give the pattern of `A_(c,i)` the value `a_i`. In [FQ] the pattern of `A_(c,g)` has the value `g`, and `g` runs through a finite group. The finiteness is used there for two things only: the number of quasi-lines in one ring is finite, which holds here too (the constants `theta`, `C`, `R` are taken over all `k^2 + 1` of them), and the limit along the ultrafilter exists, which we replace now. Since `A` is commutative, the order in which one meets the patterns is not needed. So for each `k` we have a map `Q^k : H -> A^k` such that

- (i) `Q^k(ab)` and `Q^k(a) + Q^k(b)` differ in at most 6 coordinates;
- (ii) for `1 <= i <= k` there is an element `f_k^i in Map(B_k)` with `Q^k(f_k^i e) = (a_i, ..., a_i)` for every `e in H` that is the identity on `B_k`;
- (iii) `Q^k(h) = 0` if `h` is the identity on `B_k`.

Let `I` be the set of all pairs `(k,c)`, `1 <= c <= k`, and let `U` be the ultrafilter of [FQ]: it contains no set that has, for some `m`, at most `m` pairs `(k,c)` for each `k`. Let `A^U` be the ultrapower, that is `A^I` modulo the sequences that are 0 on a set of `U`. By (i) the `Q^k` together give a homomorphism `rho : H -> A^U`. By (iii) it is trivial on all elements with compact support in `L`, in particular on the kernel of `H -> Map(L)`. So it induces a homomorphism `rho : Map(L) -> A^U`.

For `i >= 1` let `f^i` be the product of all `f_k^i`, `k >= i`. By (ii) `Q^k(f^i) = (a_i, ..., a_i)` for `k >= i`. The pairs `(k,c)` with `k < i` form a finite set, which is not in `U`. So `rho(f^i)` is the constant sequence `a_i`. So the image of `rho` contains the group `A` of constant sequences.

**Lemma 4.** *There is a homomorphism `r : A^U -> A` with `r(a) = a` for all constant sequences `a`.*

*Proof.* `A^U = D^U + B^U`, and it is enough to find such a map for `D` and for `B`. A divisible subgroup is always a direct summand; this gives `D^U -> D`. The subgroup `B` of `B^U` is pure: if `n y = b` with `y in B^U` and `b in B`, then `n y_i = b` for almost all coordinates in the sense of `U`, so for some `y_i in B`. The quotient `B^U/B` has bounded exponent, so it is a direct sum of cyclic groups. Let `z` be a generator of one of them, of order `n`, and `y in B^U` over `z`. Then `n y` is in `B`, so `n y = n b` for some `b in B`, and `y - b` is an element of order `n` over `z`. So `B^U -> B^U/B` splits, and this gives `B^U -> B`. (This is the known theorem that a pure subgroup of bounded exponent is a direct summand.) QED

So `r rho : Map(L) -> A` is a homomorphism, and it is surjective, since `r(rho(f^i)) = a_i`. QED
