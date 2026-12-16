---
rg: 2
id: approximation-by-extension-closed-finite-classes-proof
kind: route
title: Proof by Fox derivatives over the pro-V completion, a coset projection for abelian kernels, and linear systems over the integers localized at pi
target: approximation-by-extension-closed-finite-classes
requires: [closure-weakly-sofic-class-permanence, nikolov-segal-generation-by-conjugates]
---

**Conventions.** `V`, `pi`, `S_V` are as in the target. A *pro-V group* is an inverse limit of groups in `V`; closed subgroups, quotients by closed normal subgroups, products and extensions of pro-V groups are pro-V. `Lambda` is the product of the rings `Z_p`, `p in pi`, so `Z <= Lambda`. For a profinite space `Y`, `Lambda[[Y]]` is the inverse limit of the free
`Lambda`-modules on the finite quotients of `Y`; the free module `Lambda[Y]`, and so `Z[Y]`, embeds in it. `F` is a free group on a finite set `X`, and `F^` is its pro-V completion. `F` embeds in `F^`, because `V` contains all finite `p`-groups for some prime `p`. A homomorphism from `F` to a pro-V group extends to `F^`.
For a subset `N` of `F`, `N^` is the set of all finite products of elements `g n^(+-1) g^-1` with `g in F^`, `n in N`. A subgroup `M` is *closure-closed* if it contains the closure of each of its finitely generated subgroups. `C'` is the closure of the derived group of `C`. `[u, c] = u^-1 c^-1 u c`.

The theorem `closure-weakly-sofic-class-permanence` treats the case of all finite groups. Its proof is called [CW] below. We do not use its statement, but Section 2 goes through its proof.

**References.** Pro-V completions, free profinite modules, completed group rings, continuous sections: Ribes--Zalesskii, *Profinite Groups*, Chapters 2, 3 and 5. Kernel of the Fox derivatives on `F` modulo `L`: Magnus, Ann. of Math. 40 (1939), 764--768; Fox, Ann. of Math. 57 (1953), 547--560.
Lemma 1 is known: Glebsky--Rivera, arXiv:0709.0026v2, Theorem 4.3; Glebsky, arXiv:1506.06940, Theorem 16; arXiv:1703.06092, Theorem 2. For normal `C`, Lemma 2 is the pro-V form of the Blanchfield--Lyndon sequence; we prove it for all closed `C`.

## 1. The criterion

**Lemma 1.** Let `H = F/N`. `H` is V-approximable if and only if `F n N^ = N`. In that case one can take `delta(g) = 1` for all `g != 1`. Hence a group is V-approximable if and only if all its finitely generated subgroups are.

*Proof.* Suppose `h in F n N^` and `h not in N`; say `h` is a product of `k` elements `g_i n_i^(+-1) g_i^-1`. Let `delta = delta(hN)`. Let `B` be the finite set of the images in `H` of all subwords of `h` and of the `n_i`, of the letters and of their inverses, and `1`. Take `phi : B -> Q` for a small `eps`, and let `theta : F -> Q` be the homomorphism that agrees with `phi` on the letters. Then `l(phi(1)) < eps`,
and by induction on the length `l(theta(w) phi(w-bar)^-1) <= c eps` for all subwords `w`, where `c` depends only on the words. So, if `eps` is small, `l(theta(n_i)) < delta/(2k)` and `l(theta(h)) > delta/2`. As `Q in V`, `theta` extends to `F^`. By conjugation invariance `l(theta(h)) <= sum l(theta(n_i)) < delta/2`, a contradiction.

Conversely let `F n N^ = N`, let `B` be a finite subset of `F` and `k >= 1`. Let `T` be the set of all products of at most `k` conjugates in `F^` of elements of `B n N` and their inverses, with `1` included. `T` is compact and `F n T <= N`. So there is an open normal subgroup `U` of `F^` such that `B \ N` does not meet `TU`. On `F^/U in V` let `l(q) = j/k`, where `j <= k` is least such that `q` is a product of `j`
conjugates of images of elements of `B n N` and their inverses, and `l(q) = 1` if there is no such `j`. This is a conjugation-invariant length function, with `l <= 1/k` on the images of `B n N` and `l = 1` on the images of `B \ N`. For a finite subset of `H` choose lifts, `1` for `1`, and let `B` consist of the lifts `w_a` and the elements `w_a w_b w_(ab)^-1`. This gives the approximation with `delta = 1`. []

## 2. Part 1

The following parts of the proof of [CW] work for pro-V groups. In this section `F` may be free on any set; its pro-V completion is the inverse limit of its quotients in `V`, and every homomorphism from `F` to a pro-V group extends to it. The statements of [CW] on sofic groups and on amenable quotients are not used. Their proofs use all symmetric groups, and they are false for every `V` that is not the class of all finite groups: a finite group outside `V` is not in `S_V`, by Section 7. We list the places where a profinite group is built or a prime is chosen.

- *Criterion.* Lemma 1 of [CW]: `H = F/N` is not in `S_V` if and only if some `h in F \ N` lies in the closure of `<g_1 n_1 g_1^-1, ..., g_k n_k g_k^-1>` for some `n_i in N`, `g_i in F^`. The proof is the same with the pro-V completion and free pro-V groups. If `H in S_V`, and `M_N` denotes the union of all these closed subgroups, then `M_N` is a closure-closed normal subgroup of `F^` and `F n M_N = N`.
- *`S_V` consists of V-approximable groups.* As `N^ <= M_N`, this follows from Lemma 1 above.
- *Subgroups, products, residual and local property.* The same proofs.
- *Residually V quotient.* Section 3 of [CW], with `G^` the pro-V completion of `G`. The groups `P^(G^/U) x| (G^/U)` that occur there are pro-V, because `V` is closed under extensions.
- *Graph products.* Sections 5 to 7 of [CW], with a prime `p in pi`. In Lemma 2 there the group `F_p[[P]] x| (P x P)` is pro-V, because `V` is closed under extensions and contains all finite `p`-groups. The other steps in Sections 5 to 7 are compactness, as before, and algebra in discrete groups. The free group `K_0` of Section 7 is residually a finite `p`-group for this `p`.

## 3. Fox derivatives

Let `A = Lambda[[F^]]`, and let `F^` act on `A^X` by left multiplication. `A^X x| F^` is a pro-V group, since `A^X` is an inverse limit of finite abelian groups in `V` with action of `F^`. Let `u -> (D(u), u)` be the continuous homomorphism `F^ -> A^X x| F^` with `x -> (e_x, x)`, where `e_x` is the basis vector. So `D : F^ -> A^X`, `D = (D_x)`, is continuous, and

```text
(1)   D(uv) = D(u) + u D(v),     D(w) in Z[F]^X for w in F,     u - 1 = sum_x D_x(u)(x - 1) for u in F^.
```

The last formula holds for `u in F` by induction on the length, and both sides are continuous. On `F` these are the classical Fox derivatives.

For a closed subgroup `C` of `F^` let `C\F^` be the space of cosets `Cg` and let `a -> a_C` be the map `A -> Lambda[[C\F^]]` induced by `g -> Cg`. Then `(ca)_C = a_C` for `c in C`. By (1), for `u, v in C`: `D(uv)_C = D(u)_C + D(v)_C`. For `n, g in F^` with `c = gng^-1 in C`: `D(gng^-1) = D(g) + g D(n) - c D(g)`, so

```text
(2)   D(gng^-1)_C = (g D(n))_C.
```

**Lemma 2.** `u -> D(u)_C` is a continuous homomorphism `C -> Lambda[[C\F^]]^X` with kernel `C'`.

*Proof.* It is a homomorphism to an abelian Hausdorff group, so the kernel contains `C'`. Let `u in C` with `D(u)_C = 0`. The kernel of `A -> Lambda[[C\F^]]` is the closure `K` of the span of the `(c - 1)g`, `c in C`, `g in F^`: the map `g -> g + K` is constant on the cosets `Cg`, so `A -> A/K` factors through `Lambda[[C\F^]]`, and the other inclusion is clear. By (1) `u - 1` is in the closure of the span of the products `(c - 1)g(x - 1)`. There is a continuous section `s : C\F^ -> F^` with `s(C) = 1`. Writing `g = c s(y)` with `c in C`, `y = Cg`, the map `g -> c` induces a
continuous `Lambda`-linear map `theta : A -> Lambda[[C]]` that is linear for left multiplication by `C`, preserves augmentations, and is the identity on `C`. So `u - 1 = theta(u - 1)` is in the closure of the span of the `(c - 1)b`, `c in C`, `b` in the augmentation ideal of `Lambda[[C]]`, so of the `(c - 1)(d - 1)`, `c, d in C`. The abelian group `C/C'` is pro-V, so a `Lambda`-module, and `c -> cC'`
extends to a continuous linear map `Lambda[[C]] -> C/C'`. It sends `(c - 1)(d - 1) = cd - c - d + 1` to `0` and `u - 1` to `uC'`. So `u in C'`. []

## 4. Part 2

By Lemma 1 we may assume that `E` is finitely generated: for a subgroup `E_0`, `E_0/(E_0 n T)` embeds in `E/T`. Let `E = F/N`, `T = L/N`, so `[L, L] <= N` and `F/L in S_V`. By Section 2 there is a closure-closed normal subgroup `M` of `F^` with `F n M = L`. Let `Q = F^/M`, and `G = F/L`, a subgroup of `Q`.

*The map `d`.* The closed subgroups `C` of `F^` that are contained in `M` and topologically finitely generated form a directed set, because `M` is closure-closed. Let `B` be the direct limit of the groups `Lambda[[C\F^]]`. For `u, v in M` and `g in F^` the formulas above, for a large enough `C`, give in `B^X`:

```text
(3)   D(uv) = D(u) + D(v),     D(gug^-1) = g D(u).
```

Here `D(u)` and `g D(u)` stand for the images in `B^X` of the elements `D(u)` and `g D(u)` of `A^X`. The map `Z[F^] -> B` factors through an injective map `Z[Q] -> B`: it kills `mg - g` for `m in M`; and if `a_1 M g_1 + ... + a_r M g_r` with different cosets `M g_j` goes to `0` in `B`, then `sum a_j C g_j = 0` in `Lambda[[C\F^]]` for some `C <= M`, where the `C g_j` are different, so all `a_j = 0`. For `n in L` let `d(n) in Z[G]^X` be the image of
`D(n) in Z[F]^X`. By (3) `d` is a homomorphism on `L`. By Magnus its kernel is `[L, L]`.

*The projection.* Let `h in F n N^`. So `h = prod g_i n_i^(e_i) g_i^-1` with `n_i in N`, `g_i in F^`, `e_i = +-1`. As `N <= L <= M` and `M` is normal, `h in F n M = L`. By (3), and because `Z[Q] -> B` is injective,

```text
(4)   d(h) = sum_i e_i q_i d(n_i)     in Z[Q]^X,     q_i = g_i M in Q.
```

`Z[Q]` is the direct sum of the subgroups `Z[tG]` over the cosets `tG`, and `q_i d(n_i) in Z[q_i G]^X`. Take the component in `Z[G]^X`: `d(h) = sum e_i q_i d(n_i)`, summed only over those `i` with `q_i in G`. For these `i` choose `f_i in F` with image `q_i`, and let `n` be the product of the `f_i n_i^(e_i) f_i^-1`. As `N` is normal in `F`, `n in N`. By (3) `d(n) = d(h)`. So `h n^-1 in [L, L] <= N`, and `h in N`. By Lemma 1
`E` is V-approximable. []

*The second statement.* Let `T` have no nontrivial pi'-element. By the local property let `E = F/N` be finitely generated, with `L`, `M`, `B`, `d` as above. Let `h in F` lie in the closure `C` of `<e_1, ..., e_k>`, `e_i = g_i n_i g_i^-1`, `n_i in N`, `g_i in F^`. As `M` is normal and closure-closed, `C <= M`. So `h in F n M = L`, and `C` is one of the groups in the limit `B`.
The `Lambda`-module `C/C'` is generated by the images of the `e_i`, so by Lemma 2 and (2) `D(h)_C = sum t_i (g_i D(n_i))_C` with `t_i in Lambda`. This is a finite linear system with integer coefficients and right sides, because `D(h)` and the `D(n_i)` are in `Z[F]^X`. By Lemma 4 below there are an integer `m >= 1` prime to all `p in pi` and `a_i in Z` with `m D(h)_C = sum a_i (g_i D(n_i))_C`. Pass to `B^X`. Because `Z[Q] -> B` is injective,
`d(h^m) = m d(h) = sum a_i q_i d(n_i)` in `Z[Q]^X`, `q_i = g_i M`. Take the component in `Z[G]^X`, choose `f_i in F` with image `q_i` for the `i` with `q_i in G`, and let `n` be the product of the `f_i n_i^(a_i) f_i^-1` over these `i`. Then `n in N` and `d(n) = d(h^m)`, so `h^m in [L, L] N = N`. So `hN` is a pi'-element of `T`, and `h in N`. By the criterion in Section 2, `E in S_V`. []

**Lemma 4.** If a finite system of linear equations with coefficients and right sides `b` in `Z` has a solution in `Lambda`, then there is an integer `m >= 1` prime to all `p in pi` such that the system with right sides `mb` has a solution in `Z`.

*Proof.* By the Smith normal form, solvability in a ring `R >= Z` means that certain integers are zero and that certain integers `b_j` are in `d_j R` for certain integers `d_j != 0`. For `R = Lambda` the second condition says that the `p`-part of `d_j` divides `b_j` for all `p in pi`. Let `m` be the product of the parts of the `|d_j|` that are prime to all `p in pi`. []

## 5. Part 3

**Lemma 3.** Let `C` be a pro-V group that is the closure of `<e_1, ..., e_k>`. Every element of `C'` is a finite product of elements `[u, e_i^(+-1)]`, `u in C`.

*Proof.* This is Theorem 1.6 of Nikolov--Segal, arXiv:1102.3037, with `G = H = C`. It follows from their Theorem 1.2: let `Y` be the product of the `2k` sets `[C, e_1], [C, e_1^-1], ..., [C, e_k], [C, e_k^-1]`. By Theorem 1.2 with `G = H = C/U` there is `f` that depends only on `k` (take the largest `f_1(r, d)` with `r <= 2k` and `d <= k`; the sets `[C, e]` contain `1`), such that for every open normal `U` the derived group of `C/U` is contained in the image of the set `Y^(*f)` of products of `f` elements of `Y`. `Y^(*f)` is compact, so it is the intersection of the sets `Y^(*f) U`, and it contains `C'`.
(If `V` consists of `p`-groups, then `C/U` is nilpotent and one can use the elementary fact that in a nilpotent group generated by `e_1, ..., e_k` the derived group is `[G, e_1] ... [G, e_k]`: (B) in the introduction of Nikolov--Segal, or Lemma 6 of arXiv:1703.06092.) []

Let `H` be V-approximable. *First let `H = F/N` be finitely generated.* Let `M_N` be the union, over all finite lists `n_i in N`, `g_i in F^`, of the closures `C` of `<g_1 n_1 g_1^-1, ..., g_k n_k g_k^-1>`. The union is directed, so `M_N` is a closure-closed normal subgroup of `F^`, and `N <= N^ <= M_N`. Put `T = (F n M_N)/N`. Then `H/T = F/(F n M_N)` embeds in `F^/M_N`, so it is in `S_V`.

*`T` is abelian.* Two elements of `M_N` lie in one such `C`. By Lemma 3 their commutator is a finite product of elements `[u, e^(+-1)] = (u^-1 e^(-+1) u) e^(+-1)` with `e = g_i n_i g_i^-1`, so it lies in `N^`. So `M_N/N^` is abelian, and `T` embeds in it, because `F n N^ = N` by Lemma 1.

*`T` consists of pi'-elements.* Let `h in F n C`, with `C` as above and `e_i = g_i n_i g_i^-1`. `C/C'` is an abelian pro-V group generated topologically by the `e_i`. So `h = prod e_i^(t_i)` modulo `C'` with `t_i in Lambda`. By Lemma 2 and (2)

```text
(5)   D(h)_C = sum_i t_i (g_i D(n_i))_C     in Lambda[[C\F^]]^X.
```

`D(h)` and `D(n_i)` are in `Z[F]^X`. So both `D(h)_C` and the `(g_i D(n_i))_C` are in `Z[C\F^]^X`, and (5) is a finite system of linear equations with integer coefficients and right sides, with a solution `(t_i)` in `Lambda`. By Lemma 4 there are an integer `m >= 1` prime to all `p in pi` and `a_i in Z` with `m D(h)_C = sum a_i (g_i D(n_i))_C`. By Lemma 2 `h^m = e_1^(a_1) ... e_k^(a_k) z` with `z in C'`. By Lemma 3 `z in N^`. So `h^m in F n N^ = N`.

*`T` contains all pi'-elements.* Let `h in F`, `h^m in N`, `m` prime to all `p in pi`. The closure of `<h>` in `F^` is a procyclic group that is an inverse limit of cyclic groups of order prime to `m`, so it is also the closure of `<h^m>`, and `h in M_N`.

So `T = T(H)` is the set of pi'-elements. *The general case.* Two pi'-elements of `H`, and an element that conjugates one of them, lie in a finitely generated subgroup. So `T(H)` is an abelian normal subgroup. If `H_0 <= H` is finitely generated, then `H_0 T(H)/T(H) = H_0/T(H_0)` is in `S_V`. By the local property `H/T(H) in S_V`.

*The last two statements.* The "if" of the first is part 2. If `H` is V-approximable without nontrivial pi'-elements, then `H = H/T(H) in S_V`. If `H in S_V`, `H <= P/M`, and `g in P` maps to a pi'-element of `H`, then `g^m in M` with `m` prime to all `p in pi`, and `g` is in the closure of `<g^m>`, so in `M`. []

## 6. Part 4

Let `Gamma` be the graph product. Suppose that it is V-approximable. Then so are the subgroups `G_v`. Let `1 != t in G_v` be a pi'-element, and let `w != v` be a vertex not adjacent to `v`. The subgroup generated by `G_v` and `G_w` is their free product. For `1 != h in G_w`, `t` and `hth^-1` do not commute, but both are pi'-elements of `Gamma`. This contradicts part 3.

Conversely let the condition hold. Let `Y_1` be the set of vertices `v` with `T(G_v) != 1`. They are adjacent to all other vertices. So `Gamma` is the direct product of the direct sum of the `G_v`, `v in Y_1`, and the graph product `Gamma_2` of the other `G_v`. These are in `S_V` by part 3, so `Gamma_2 in S_V` by part 1. The direct sum `T` of the `T(G_v)`, `v in Y_1`, is an abelian normal subgroup of `Gamma`, and `Gamma/T` embeds in the direct
product of `Gamma_2` and the `G_v/T(G_v)`, so it is in `S_V`. By part 2 `Gamma` is V-approximable. []

## 7. The consequences

*Dichotomy.* `V` contains all finite solvable groups if and only if `pi` is the set of all primes, because `V` is closed under extensions. Then there are no nontrivial pi'-elements, so by part 3 V-approximable groups are the groups in `S_V`, and free products are in `S_V` by part 1. If `q` is a prime with `Z/q not in V`, then `Z/q` is V-approximable by part 2 with `E = T = Z/q`, and `Z/q * Z/q` is not by part 4.

*Solvable kernels.* Let `pi` be the set of all primes, `K` normal in `E`, `E/K in S_V`, and let the derived series `K^(i)` of `K` have trivial intersection. By the second statement of part 2 and induction `E/K^(i) in S_V` for every `i`. So `E` is residually in `S_V`, and `E in S_V`. If `E/K` is only assumed to be V-approximable, it is in `S_V` by part 3.

*Finite groups.* Let `H` be a finite group in `S_V`, `H <= P/M`. Let `F -> P` send the letters to lifts of generators of `H`, and let `N` be the kernel of `F -> H`. `N` has finite index in `F`, so it is finitely generated. Let `R` and `R_0` be the closures of the images of `F` and `N` in `P`. Then `R_0 <= M`, because `M` is closure-closed; `R_0` is normal in `R`; and `R` is the union of the finitely many cosets of `R_0` that meet the image of `F`, because this union is closed and contains the image of `F`.
So `R_0` is open in `R`, and `R/R_0` is a finite continuous quotient of the pro-V group `R`, so it is in `V`. As `R_0 <= M`, the image of `R` in `P/M` is that of `F`, which is `H`. So `R/R_0` maps onto `H`. So `H in V`. The converse is clear, and the statement on approximability follows from part 3: a V-approximable finite group has the abelian normal subgroup `T(H)` with quotient in `S_V`, so in `V`. []
