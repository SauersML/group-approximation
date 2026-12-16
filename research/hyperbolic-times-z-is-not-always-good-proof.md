---
rg: 2
id: hyperbolic-times-z-is-not-always-good-proof
kind: route
title: A long jump on a main road and the same jump with a second coordinate on a side road; the relative metric on a hyperbolically embedded subgroup shows that two letters can be saved only if the second coordinate vanishes
target: hyperbolic-times-z-is-not-always-good
requires: [geodesics-regular-for-every-generating-set]
---
Generating sets are finite and closed under inverses. The *value* of a word is the element it represents. The word `s_1 ... s_L` is read as the path `v_0 = 1, v_1 = s_1, v_2 = s_1 s_2, ...`; the step from `v_(i-1)` to `v_i` is the letter `s_i`, *read at* `v_(i-1)`.

The example with stepping stones is proved completely on the claim page, and it does not use what follows.

## 1. The setting

Let `H` be a finitely generated group and `P` a proper subgroup of `H` that is infinite, virtually abelian and hyperbolically embedded in `H` in the sense of Dahmani, Guirardel and Osin (arXiv:1111.7048, Definition 4.25; below: DGO). We use two cases.

- *Case 1.* `H` is acylindrically hyperbolic and `h in H` is a generalized loxodromic element. Then `h` lies in a virtually cyclic hyperbolically embedded subgroup `P` (Osin, arXiv:1304.1246, theorem with label `lox`, condition (L_4)). It is proper, since `H` is not virtually cyclic.
- *Case 2.* `H` is hyperbolic relative to finitely many proper subgroups and `P` is one of them (DGO, Proposition 4.28 a) and the remark after Definition 4.25).

The group `P` is finitely generated, since `H` is (DGO, Corollary 4.32 (a)).

Let `X_0` be a finite generating set of `H`, closed under inverses; `1 in X_0` is allowed. As `P` is proper, we can fix `g in X_0` with `g not in P`.

**Coordinates on** `P`. Let `A_0` be a normal subgroup of finite index in `P` that is free abelian of rank `r >= 1`, and `V` the real vector space `A_0 (x) R`. Conjugation gives a homomorphism `rho` from `P` to a finite group of linear maps of `V`. As the second cohomology of `P/A_0` with coefficients in `V` vanishes, there is a map `tau : P -> V` with

    tau(pq) = tau(p) + rho(p) tau(q),        tau(a) = a  for a in A_0.                                   (1)

We choose a scalar product on `V` that is invariant under `rho(P)` and has rational values on `A_0`, and denote the norm by `|.|`. The *displacement* from `q in P` to `q' in P` is `tau(q') - tau(q) = rho(q) tau(q^(-1) q')`. It has the same norm as `tau(q^(-1) q')`.

Let `a in A_0`, `a != 0`, and `f(v) = <v,a>/<a,a>`. So `f(a) = 1`. For `N >= 1` let `alpha = a^N`, as an element of `P`; so `tau(alpha) = N a`. Let `B` be a finite set in `A_0`, closed under inverses, such that

    f(rho(p) b) <= N    for all p in P and all b in B.                                                   (2)

The same inequality holds for `b = alpha` and `b = alpha^(-1)`, since `|rho(p) a| = |a|`. We consider words over the alphabet

    Sigma  =  X_0  u  {alpha, alpha^(-1)}  u  {g^(-1) b g : b in B}.

The three sets are regarded as disjoint: every letter carries its *kind*, first, second or third, even if the same element of `H` occurs in two of the sets.

A step is a *main step* if it is `alpha` or `alpha^(-1)` of the second kind, read at a point of `P`; or `g^(-1) b g` of the third kind, read at a point of `Pg`. In the first case it leads from `q` to `q alpha^(+-1)` and stays in `P`. In the second case it leads from `qg` to `qbg` and stays in `Pg`. The sets `P` and `Pg` are disjoint, since `g` is not in `P`. For a point `v` in `P` or `Pg` let `[v]` be `v` or `v g^(-1)`; this is an element of `P`. By (1) and (2), a main step changes `f(tau([v]))` by at most `N`.

## 2. Lemma 1: without the roads one is slow

**Lemma 1.** There is a constant `c > 0`, which depends on `H, P, X_0, g, a` but not on `N` and `B`, with the following property. Let `v_0, ..., v_L`, `L >= 1`, be a path with steps from `Sigma` which begins and ends in `P u Pg` and contains no main step. Then the displacement `delta` from `[v_0]` to `[v_L]` satisfies `|delta| <= c L` and `|f(delta)| <= c L`.

*Proof.* Let `X` be a set with `P` hyperbolically embedded in `(H, X)`. By DGO, Corollary 4.27, we may add the finite set `X_0` to `X`. Let `Gamma` be the Cayley graph of `H` with respect to the disjoint union of `X` and `P`. An edge with a label from `P` joins two points of one coset `vP`; we say that it lies in this coset. The relative distance `d^(q,q')` of two elements of `P` is the length of a shortest path in `Gamma` from `q` to `q'` that has no edge with a label from `P` in the coset `P` itself (DGO, Definition 4.2).

Let `q = [v_0]` and `q' = [v_L]`. The given path yields such a path from `q` to `q'`:

- begin with an edge labeled `g` from `q` to `v_0` if `v_0 = qg`, and end with an edge labeled `g^(-1)` from `v_L` to `q'` if `v_L = q'g`;
- for a step of the first kind, except for the letter 1, take the edge with this label from `X`;
- for a step of the second kind, read at `v`, take the edge with label `alpha^(+-1)` from `P`. It lies in the coset `vP`. The step is not a main step, so `v` is not in `P`, and this coset is not `P`;
- for a step of the third kind, read at `v`, take three edges `g^(-1)`, `b`, `g`, the first and the last with labels from `X`. The edge `b` lies in the coset `v g^(-1) P`. The step is not a main step, so `v` is not in `Pg`, and this coset is not `P`.

So `d^(1, q^(-1) q') = d^(q,q') <= 3L + 2 <= 5L`.

By DGO, Theorem 4.24 with its proof and Lemma 4.11 (b), there are a finite set `Y` in `P` and a constant `C'` such that every `p in P` with `d^(1,p)` finite is a product of at most `C' d^(1,p)` elements of `Y` and their inverses. By (1), `|tau(p)| <= c_1 C' d^(1,p)`, where `c_1` is the largest value of `|tau|` on `Y` and `Y^(-1)`. Together, `|delta| <= 5 C' c_1 L`. Since `|f(v)| <= |v|/|a|`, the lemma holds with `c = 1 + 5 C' c_1 max(1, 1/|a|)`. QED

## 3. Lemma 2: only one letter can be lost

**Lemma 2.** Let `c` be as in Lemma 1 and `N > 2c`. Let `k >= 1`, and let `w` be a word over `Sigma` of length at most `k+1` whose value `t` lies in `A_0` and satisfies `f(t) = k N`. Then all letters of `w` with at most one exception are main steps `alpha` or `alpha^(-1)` read at points of `P`. If there is an exception, then:

- `w` has length `k+1`, and the exceptional step leads from a point of `P` to a point of `P`;
- its displacement `delta` satisfies `|delta| <= c`;
- the displacement `v` of each of the other `k` steps satisfies `f(v) >= N - c`.

*Proof.* The path of `w` begins and ends in `P`. Let `e` be the number of its steps that are not main steps. Cut the path at its main steps. Between them there are pieces without main steps, which begin and end in `P u Pg`; pieces of length 0 do not change `[v]`. Add the changes of `f(tau([v]))` along the path. By (2) and Lemma 1,

    k N  =  f(t)  <=  N (k + 1 - e) + c e.

So `e (N - c) <= N`, and `e < 2` because `N > 2c`. If the path contains a main step of the third kind, it goes from `P` to `Pg` and back. Main steps do not leave `P` or `Pg`, so this needs at least two steps that are not main steps, a contradiction. So all main steps are `alpha` or `alpha^(-1)`, read in `P`.

Let `e = 1`. The exceptional step begins and ends in `P`, since all other steps stay in `P`. By Lemma 1 with `L = 1`, `|delta| <= c` and `f(delta) <= c`. The other steps, at most `k` in number, have `f`-displacements at most `N`, with sum `k N - f(delta) >= k N - c`. If there were fewer than `k` of them, we would have `N <= c`. So there are exactly `k`, and each has `f`-displacement at least `N - c`. QED

## 4. Theorem 1

Both parts are special cases of the following statement.

**Theorem 1'.** Let `pi : G -> H` be a surjective homomorphism with kernel `K`, where `G` is finitely generated and `H` is acylindrically hyperbolic. Suppose that some generalized loxodromic element `h` of `H` has a lift `h' in G` that commutes with every element of an infinite, finitely generated subgroup `L` of `K`. Then every finite generating set `S_0` of `G` is contained in a bad one.

*Theorem 1' implies Theorem 1.* (a) `G = H x K`, `h' = (h,1)`, `L = K`. (b) Let `C` be generated by `z`, let `h` be any generalized loxodromic element and `h'` a lift. Conjugation by `h'` maps `z` to `z` or `z^(-1)`, so `h'^2` commutes with `z`. The element `h^2` is again generalized loxodromic, by condition (L_4). Take `L = C`.

*Proof of Theorem 1'.* Let `S_0` be given, and `X_0 = pi(S_0)`. Take `P` as in Case 1 of Section 1, for the element `h`, and `A_0`, an infinite cyclic group. We replace `h` and `h'` by a common power so that `h in A_0`. Now let `a = h`. Here `V` is a line and `rho(p)` is 1 or -1. Let `N > 2c`, `alpha = h^N`, `alpha' = h'^N` and `B = {alpha, alpha^(-1)}`; then (2) holds. Let `g' in S_0` be an element with `pi(g') = g not in P`. Let `L_0` be a finite generating set of `L`, closed under inverses. For `l in L_0` put

    c_l  =  g'^(-1) alpha' l g',        S  =  S_0  u  {alpha', alpha'^(-1)}  u  {c_l, c_l^(-1) : l in L_0}.

For `l_1, ..., l_n in L_0`, `n >= 1`, let `kappa = l_1 ... l_n in L`. As `alpha'` commutes with `L`,

    W  =  g' c_(l_1) ... c_(l_n) g'^(-1)    has the value    alpha'^n kappa    and the length n+2.

**Claim.** `W` is geodesic if and only if `kappa` is not in the finite set `F = (S_0 n L) u {1}`.

If `kappa in F`, then `alpha'^n kappa` is the value of a word of length at most `n+1`. So `W` is not geodesic.

Conversely, let `w` be a word over `S` of length at most `n+1` with the value `alpha'^n kappa`. Replace every letter by its image in `H`. The image gets the first kind if the letter is in `S_0`; otherwise the second kind if the letter is `alpha'` or its inverse; otherwise the third kind. We get a word over `Sigma` with the value `t = alpha^n`, so `f(t) = nN`. We apply Lemma 2 with `k = n`. The letters of `w` that are not exceptional are then `alpha'` or `alpha'^(-1)`.

If there is no exception, `w` is a power `alpha'^j`. Then `alpha^j = alpha^n`, so `j = n` and `kappa = 1`.

If there is an exception, let `s in S` be the exceptional letter. The displacements of all other letters are `N a` or `-N a`, and by Lemma 2 all are `N a`, since `N - c > 0`. Before the letter `s` the path is at powers of `alpha`, where `rho` is trivial. So these letters are `alpha'`, say `i` of them. After `s` the value of `rho` is constant, since `alpha in A_0`. At the end it is `rho(alpha^n) = 1`. So the remaining `n - i` letters are `alpha'` as well. Hence `alpha'^i s alpha'^(n-i) = alpha'^n kappa`, that is, `s = alpha'^(n-i) kappa alpha'^(-(n-i)) = kappa`. So `pi(s) = 1`. The letters `alpha'^(+-1)` and `c_l^(+-1)` have nontrivial images in `H`, so `s in S_0`, and `kappa = s in F`. This proves the claim.

**No finite automaton.** Suppose the geodesic words over `S` are recognized by a finite automaton. As `L` is infinite and `F` is finite and closed under inverses, we can choose one after the other elements `x_1, x_2, ...` of `L` with `x_i x_j^(-1) not in F` for all `i != j`. Let `u_i = g' c_(l_1) ... c_(l_n)` be such a word with `l_1 ... l_n = x_i`, and let `y_j = c_(m_1) ... c_(m_k) g'^(-1)` with `m_1 ... m_k = x_j^(-1)`. We can take `n, k >= 1`. By the claim `u_i y_j` is geodesic if and only if `x_i x_j^(-1) not in F`, that is, if and only if `i != j`. So for `i != i'` the automaton must be in different states after `u_i` and after `u_(i')`, because the continuation `y_i` separates them. This needs infinitely many states. QED

## 5. Theorem 2

If `G` is hyperbolic, it is always good (Cannon). Suppose `G` is not hyperbolic. If all subgroups in the given family were virtually cyclic, `G` would be hyperbolic relative to hyperbolic groups and hence hyperbolic (Osin, *Relatively hyperbolic groups*, Memoirs AMS 179 (2006), Corollary 2.41). So one of them, `P`, contains `Z^2`. We are in Case 2 of Section 1 with `H = G`, and `r >= 2`.

Let `S_0` be a generating set of `G`, and `X_0 = S_0`. Choose `a_0 in A_0` with `a_0 != 0`, and `z in A_0` with `z != 0` and `<z, a_0> = 0`. This is possible because `r >= 2` and the scalar product is rational on `A_0`. Let `E` be the finite set of all vectors `rho(p) a_0` and `-rho(p) a_0`. They all have the norm `|a_0|`. So for `e in E`, `e != a_0`, we have `<e, a_0> < <a_0, a_0>`, and there is `eta > 0` with `<e, a_0> <= (1 - eta) <a_0, a_0>` for all these `e`. Let `a = M a_0`, where `M` is so large that `|z| <= eta |a|`. For `f(v) = <v,a>/<a,a>` this means

    f(+-rho(p) a) <= 1 - eta    or    +-rho(p) a = a.                                                    (3)

Let `alpha = a^N` and let `B` consist of the elements `N(a+z)`, `N(a-z)` of `A_0` (written additively) and their inverses. We check (2). Let `e = 1` or `-1`. If `e rho(p) a != a`, then `f(e rho(p)(a +- z)) <= 1 - eta + |z|/|a| <= 1`. If `e rho(p) a = a`, then `<e rho(p) z, a> = <e rho(p) z, e rho(p) a> = <z, a> = 0`, so `f(e rho(p)(a +- z)) = 1`. So (2) holds for every `N`.

Let `c` be the constant of Lemma 1; it does not depend on `N`. Take `N` larger than `2c`, `c/eta` and `c/|z|`. Let `beta_+` and `beta_-` be the elements `N(a+z)` and `N(a-z)` of `A_0`, and

    S  =  S_0  u  {alpha^(+-1)}  u  {(g^(-1) beta_+ g)^(+-1), (g^(-1) beta_- g)^(+-1)}.

For `n, m >= 0`, not both 0, the word

    W_(n,m)  =  g (g^(-1) beta_+ g)^n (g^(-1) beta_- g)^m g^(-1)

has length `n+m+2` and the value `t = N((n+m) a + (n-m) z) in A_0`.

**Claim.** `W_(n,m)` is geodesic if and only if `n != m`.

If `n = m`, then `t = 2n N a` is the value of `alpha^(2n)`, a word with two letters less. So `W_(n,n)` is not geodesic.

Let `n != m`, and suppose that a word `w` of length at most `n+m+1` has the value `t`. Give its letters kinds as in Section 4. We have `f(t) = (n+m) N`. Apply Lemma 2 with `k = n+m`. If there is no exception, `w` is a power of `alpha`, and `t` is a multiple of `a`, which is false because `N(n-m) z != 0`. If there is an exception, the `k` other steps have displacements `v = +-N rho(p) a` with `f(v) >= N - c > (1 - eta) N`. By (3), `v = N a`. So `t = k N a + delta`, and `delta = N (n-m) z`. But `|delta| <= c < N |z|`, a contradiction. So `W_(n,m)` is geodesic.

If the geodesic words were a regular language, then so would be the set of all words `W_(n,m)`, `n, m >= 1`, that are geodesic. A finite automaton is in the same state after `g (g^(-1) beta_+ g)^i` and after `g (g^(-1) beta_+ g)^j` for some `1 <= i < j`. So it treats `W_(i,i)` and `W_(j,i)` alike, but only the second one is geodesic. So `G` is bad for `S`. QED

*Remark.* The proof uses only that the finitely generated group `G` contains a proper, hyperbolically embedded, virtually abelian subgroup `P` that contains `Z^2`. So no such group is always good.

## 6. Theorem 3

Let `S_0` be a finite generating set of `H x K`. Fix finite generating sets of `H` and `K` that are closed under inverses, and let `U` and `U'` be balls around 1 in `H` and in `K` for the word lengths, so large that `S_0` is contained in `U x U'` and that they generate. Let `S` be `U x U'` without `(1,1)`. It is closed under inverses. (If `(1,1)` is in `S_0`, we add it to `S` at the end. It does not occur in geodesic words, so nothing changes.) Let `|h|_U` be the smallest number of factors from `U` with product `h`, and define `|k|_(U')` in the same way. An element `(h,k)` is a product of `n` elements of `U x U'` if and only if `|h|_U <= n` and `|k|_(U') <= n`, since we can fill up with 1. So its length for `S` is the larger of the numbers `|h|_U` and `|k|_(U')`; if we fill up only at the end and take this number for `n`, no factor is `(1,1)`.

So a word `(u_1,u'_1) ... (u_n,u'_n)` over `S` is geodesic if and only if `|u_1 ... u_n|_U = n` or `|u'_1 ... u'_n|_(U') = n`. The first condition says that no `u_i` is 1 and that `u_1 ... u_n` is a geodesic word over `U` without 1. As `H` is always good, a finite automaton can check this. The same holds for the second condition and `K`. A union of two regular languages is regular. QED

## 7. The consequences

**Products with** `Z`. Let `H` be hyperbolic. If `H` is not virtually cyclic, it is acylindrically hyperbolic (Osin, arXiv:1304.1246), and `H x Z` is not always good by Theorem 1 (a). Let `H` be virtually cyclic. We use Theorem 1 of `geodesics-regular-for-every-generating-set`: a virtually abelian group with a free abelian normal subgroup `A` of finite index is always good if and only if every element acts on `A` as 1 or as -1. If `H` is finite, take `A = Z`; the action is trivial, and `H x Z` is always good. If `H` is infinite, let `C` be an infinite cyclic normal subgroup of finite index in `H`, and `A = C x Z`. Elements act on the second factor trivially. So `H x Z` is always good if and only if `C` is central in `H`. If `H` has a finite normal subgroup with infinite cyclic quotient, `C` is central: the quotient map is injective on `C` and conjugation is trivial in the quotient. If `C` is central, then `H` has a finite commutator subgroup (Schur), so `H` has a finite normal subgroup with infinite cyclic quotient, namely the set of all elements of finite order. If `H` is finite, it is itself a finite normal subgroup with trivial quotient.

*The chain.* Let `H` be hyperbolic and not virtually cyclic. Theorem 1 gives a bad set, Theorem 3 a good set that contains it, and so on. Since a good and a bad set are different, all inclusions are proper.

**Two hyperbolic factors.** Let `H_1, H_2` be infinite hyperbolic groups. If one of them is not virtually cyclic, `H_1 x H_2` is not always good by Theorem 1 (a), since the other one is infinite and finitely generated. If both are virtually cyclic, take `A = C_1 x C_2`. An element `(h,1)` acts trivially on `C_2`. So the condition holds if and only if `C_1` and `C_2` are central in their factors, and we continue as before.

**Braid groups, torus knots, Artin groups with two generators.** The center of `B_n`, `n >= 3`, is infinite cyclic. For `n = 3` the quotient is `PSL_2(Z)`, which is hyperbolic and not virtually cyclic. For `n >= 4` it is isomorphic to a subgroup of finite index in the mapping class group of a sphere with `n+1 >= 5` punctures. This mapping class group acts acylindrically on the curve complex, which is hyperbolic (Bowditch; Masur and Minsky), and so does the subgroup. The subgroup is not virtually cyclic, and it contains a power of a pseudo-Anosov element, which is loxodromic. So it is acylindrically hyperbolic. The center of `<x, y | x^p = y^q>` is generated by `x^p`, and the quotient is the free product of cyclic groups of orders `p` and `q`. It is virtually free, and it is not virtually cyclic unless `p = q = 2`. The Artin group with two generators and relators of length `2m`, `m >= 3`, has an infinite cyclic center, and the quotient is the free product of cyclic groups of orders 2 and `m` for odd `m`, and of an infinite cyclic group and a cyclic group of order `m/2` for even `m`. So Theorem 1 (b) applies in all cases.

**Manifolds.** A closed 3-manifold with geometry `H^2 x R` or `SL_2` is a Seifert fiber space. Its fundamental group contains an infinite cyclic normal subgroup, generated by a regular fiber, and the quotient is the fundamental group of a closed hyperbolic 2-orbifold (P. Scott, *The geometries of 3-manifolds*, 1983). This is a hyperbolic group that is not virtually cyclic. So Theorem 1 (b) applies. The fundamental group of a complete hyperbolic manifold of finite volume and dimension `d` is hyperbolic relative to the cusp groups, which contain `Z^(d-1)`. For `d >= 3` it is not hyperbolic if there is a cusp, and Theorem 2 applies.

*Flat 3-manifolds.* Let `M` be closed and flat, `G` its fundamental group and `A` the group of translations. If `G` is always good, every `x in G` acts on `A` as 1 or -1. If `x` acts as -1, then `x` is a map `v -> -v + v_0` of `R^3`, so `x^2 = 1`. As `G` has no torsion, this is impossible. So `A` is central, `G` consists of translations, and `M` is a torus.

**Limit groups.** They are hyperbolic relative to their maximal abelian subgroups that are not cyclic, up to conjugation; these are finitely many (F. Dahmani, *Combination of convergence groups*, Geom. Topol. 7 (2003); E. Alibegovic, *A combination theorem for relatively hyperbolic groups*, 2005). If the group is not abelian, these subgroups are proper, and Theorem 2 applies. Abelian groups are always good (Neumann and Shapiro).
