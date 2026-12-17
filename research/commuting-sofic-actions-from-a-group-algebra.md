---
rg: 2
id: commuting-sofic-actions-from-a-group-algebra
kind: route
title: A self-contained nonsofic coset action, from elementary matrices over a group algebra, answers GKP Question 4.2
target: commuting-sofic-actions-need-not-combine
requires: [central-commutator-families-have-a-sos-gap]
---

**Idea.** The plan is that of Kun and Thom (arXiv:2608.06222): elements that conjugate a subgroup `Gamma` into itself, played against the expanding components of finite models. Here the expansion comes from an explicit sum of squares, and the compressing elements come from a monoid without inverses in `GL_3(F_p[x])`. No theorem from the literature is used.

Definitions are those of Gao, Kunnawalkam Elayavalli and Patchell, arXiv:2401.04945v3, Definition 2.1. All sets `A` below are finite, and `d` is the normalized Hamming distance on `Sym(A)`. For a group `G` acting on `X`, a map `phi : G -> Sym(A)` is *unital* if `phi(1) = 1`; it is *`(F,eps)`-multiplicative* if `d(phi(gh), phi(g)phi(h)) < eps` for `g, h in F`; it is an *`(F,E,eps)`-orbit approximation* if there are a finite set `B`, a subset `S` of `A` with `|S| > (1-eps)|A|` and injective maps `pi_s : E -> B` for `s in S`, with `pi_(phi(g)s)(x) = pi_s(g^(-1)x)` whenever `s, phi(g)s in S`, `g in F` and `x, g^(-1)x in E`. The action is *sofic* if for all finite `F`, `E` and `eps > 0` some `phi` has all three properties. `G` is sofic if for all finite `F` and `eps > 0` there is a unital `(F,eps)`-multiplicative `phi` with `d(1, phi(g)) > 1-eps` for `1 != g in F`.

Commutators are `[g,h] = g h g^(-1) h^(-1)`.

## 1. The algebraic input

A *`p`-system* in `G` is a list `h_1, ..., h_m` with `h_i^p = 1`, with `[h_i,h_j]` commuting with `h_i` and `h_j` for `i != j`, and with `(m-1)^2 < p`. Put `q = p^(-1/2)`, `c = 1-(m-1)q > 0` and `P_i = p^(-1) sum_(r<p) h_i^r`. By `central-commutator-families-have-a-sos-gap`, `D_ij` is a sum of squares in the real group algebra of `<h_i,h_j>`. So for every action of `<h_i,h_j>` on a finite set `Y` and every `f : Y -> R`, with `x_i = f - P_i f`,

```text
sum_(a in Y) ( 2 x_i(a) x_j(a) + q x_i(a)^2 + q x_j(a)^2 ) >= 0.                    (1)
```

The group `<h_i,h_j>` is finite, of order at most `p^3`.

## 2. Improving an almost invariant set

Fix a `p`-system `h_1, ..., h_m` and any map `phi : G -> Sym(A)`. For a finite subgroup `H` let `Y_H = {a in A : phi(g)phi(g')a = phi(gg')a for all g, g' in H}`. For `a in Y_H` and `g, g_1, g_2 in H`,

```text
phi(g_1)phi(g_2)phi(g)a = phi(g_1)phi(g_2 g)a = phi(g_1 g_2 g)a = phi(g_1 g_2)phi(g)a,
```

and `phi(1)phi(1)a = phi(1)a` gives `phi(1)a = a`. So `phi` restricts to an action of `H` on `Y_H`. Write `Y_i = Y_(<h_i>)` and `Y_ij = Y_(<h_i,h_j>)`; then `Y_ij` lies in `Y_i` and `Y_j`. Let `Z` be the union of the sets `A \ Y_ij` for `i != j` (for `m = 1`, `Z = A \ Y_1`).

For `f : A -> R` let `P_i f(a)` be the average of `f(phi(h_i^r)a)` over `r < p` if `a in Y_i`, and `f(a)` otherwise. `P_i` is a positive self-adjoint idempotent on `l^2(A)` with `P_i 1 = 1`, and it preserves the functions supported on `Y_ij` and those supported on the complement. Put `x_i = f - P_i f`, `T = sum_i (1-P_i)`, `E(f) = sum_i |x_i|^2 = <Tf, f>`, and `M = 1 - T/m`, the average of the `P_i`.

For `U` contained in `A` let `beta(U) = sum_i |{a in U : phi(h_i)a not in U}|`. As `phi(h_i)` is a bijection of a finite set, `beta(U)` is also `sum_i |{a not in U : phi(h_i)a in U}|`.

**Lemma 1.** There is `eps_0 > 0`, depending only on `p` and `m`, such that for each `delta > 0` there are a finite set `W` of words in the maps `phi(h_i^r)` and `eta > 0` with the following property. Let `beta(U) <= eps_0|U|` and `sum_(w in W) |{z in Z : w(z) in U}| <= eta|U|`. Then some `U'` contained in `A` has `|U' symmetric difference U| <= |U|/4` and `beta(U') <= delta|U|`.

*Proof.* Let `f_0 = 1_U` and `f_(k+1) = M f_k`; the values lie in `[0,1]`.

1. `E(1_U) <= p beta(U)`. If `x_i(a) != 0`, then `a in Y_i` and the `<h_i>`-orbit of `a` meets `U` and its complement. So for some `r < p`, `phi(h_i^r)a in U` and `phi(h_i)phi(h_i^r)a not in U`. For each `r` the number of such `a` is `|{b in U : phi(h_i)b not in U}|`, and `|x_i| <= 1`.
2. For `f` with values in `[0,1]` let `zeta(f)` be the number of `z in Z` with `x_i(z) != 0` for some `i`. By (1) on `Y_ij`, and `2x_i x_j >= -x_i^2 - x_j^2` off `Y_ij`, we get `|Tf|^2 = sum_i |x_i|^2 + sum_(i<j) 2<x_i,x_j> >= c E(f) - m^2 zeta(f)`. If `x_i(z) != 0`, then `f` is not zero at `z` or at some `phi(h_i^r)z`. So `zeta(f_k) <= sum_(w in W_(k+1)) |{z in Z : w(z) in U}|`, where `W_k` is the set of words of length at most `k`.
3. As `T <= m`, `|Tf|^2 <= m E(f)` and `E(Mf) = E(f) - (2/m)|Tf|^2 + m^(-2)<T Tf, Tf> <= E(f) - (1/m)|Tf|^2`. So `E(f_(k+1)) <= (1-c/m)E(f_k) + m zeta(f_k)`.
4. `|f_(k+1) - f_k|^2 = |Tf_k|^2/m^2 <= E(f_k)/m`.

Suppose that `zeta(f_k) <= eta|U|` for `k <= K`. Then `E(f_K) <= (1-c/m)^K p eps_0|U| + (m^2/c) eta|U|` and `|f_K - 1_U| <= C(eps_0|U|)^(1/2) + K(m eta|U|/c)^(1/2)`, with `C = C(p,m)` independent of `K`. Fix `eps_0` with `2C^2 eps_0 <= 1/72`. For given `delta_1 > 0`, choose `K` and then `eta`, with `W = W_(K+1)`, such that `E(f_K) <= delta_1|U|` and `|f_K - 1_U|^2 <= |U|/36`.

*Rounding.* Let `f = f_K` and `tau_j = (n+j)/(3n)` for `0 <= j < n`. As `|f|^2 <= |U|`, `|{f > 1/3}| <= 9|U|`. For `a in Y_i`, `P_i f` agrees at `a` and `phi(h_i)a`, so `|f(a) - f(phi(h_i)a)| <= |x_i(a)| + |x_i(phi(h_i)a)|`. The number of `j` with `f(phi(h_i)a) <= tau_j < f(a)` is at most `3n|f(a) - f(phi(h_i)a)| + 1`, and it is 0 unless `f(a) > 1/3`. Sum over `a` and `i`, using Cauchy-Schwarz on `{f > 1/3}`:

```text
sum_j beta({f > tau_j}) <= m( 18 n delta_1^(1/2)|U| + 9|U| ) + n m |{z in Z : f(z) > 1/3}|,
```

where the last count is at most `eta|U|`. So for some `j` the set `U' = {f > tau_j}` has `beta(U') <= m(18 delta_1^(1/2) + 9/n + eta)|U|`, which is at most `delta|U|` for suitable `delta_1`, `n`, `eta`. If `a in U' symmetric difference U`, then `|f(a) - 1_U(a)| >= 1/3`. So `|U' symmetric difference U| <= 9|U|/36`. QED

## 3. The partition into expanding classes

**Lemma 2.** Let `eps_0` be as in Lemma 1. For every `delta > 0` there is `eta' > 0` such that, if `|Z| <= eta'|A|`, there is a labelling `Q` of `A`, whose fibres are called classes, with

- (a) `sum_i |{a : Q(phi(h_i)a) != Q(a)}| <= delta|A|`;
- (b) if `V` is a class and `W` contained in `V` is nonempty with `|W| <= (3/4)|V|`, then `beta(W) > eps_0|W|`.

*Proof.* Call a nonempty set `U` *thin* if `beta(U) <= eps_0|U|`. Start with `R = A`. While `R` contains a thin set, take a thin `U` in `R` of least cardinality. If `U` satisfies the assumption of Lemma 1 for a number `delta_2`, call it good and take `U'` from the lemma; otherwise put `U' = U`. Let `V` be the intersection of `U'` and `R`; then `|V| >= (3/4)|U| > 0`. Make `V` a class and replace `R` by `R \ V`. At the end `R` contains no thin set; make its points classes of one element.

(b) Let `W` be contained in `V` with `|W| <= (3/4)|V|`. Then `|W| <= (3/4)(5/4)|U| < |U|`, so `W` is not thin, because `|U|` was least. For classes of one element there is nothing to prove.

(a) Let `V_1, V_2, ...` be the classes in order, with sets `U_r` and `U'_r`. Suppose that `a` and `b = phi(h_i)a` lie in different classes and at least one of them lies in some `V_r`. Take the least such `r`. Both points were in `R` at stage `r`, so exactly one of them is in `U'_r`. So there are at most `sum_r 2beta(U'_r)` such pairs `(i,a)`. For the final `R`, `beta(R) <= sum_r 2beta(U'_r)` by the same argument, and `R` is empty or `beta(R) > eps_0|R|`; at most `2m|R|` pairs meet `R`. So the sum in (a) is at most `(1 + 2m/eps_0) sum_r 2beta(U'_r)`.

For good `r`, `beta(U'_r) <= delta_2|U_r| <= 2delta_2|V_r|`. For bad `r`, `beta(U'_r) <= eps_0|U_r|` and `|U_r| < eta^(-1) sum_(w in W) |{z in Z : w(z) in U_r}|`; the bad sets `U_r = V_r` are disjoint, so their sizes add up to at most `eta^(-1)|W||Z|`. Choose `delta_2`, then `W` and `eta`, then `eta'`. QED

## 4. Asymptotic language

Let `(A_n, phi_n)` be indexed by a set with a filter, with `|A_n| > 0`, such that for all `g, h in G` the share of `a` with `phi_n(g)phi_n(h)a != phi_n(gh)a` tends to 0. A family of subsets `B_n` of `A_n` is *negligible* if `|B_n|/|A_n| -> 0`, and "almost all `a`" means all `a` off a negligible family. A labelling `L_n` of `A_n` is *invariant under `g`* if `L_n(phi_n(g)a) = L_n(a)` for almost all `a`. The elements `g` under which `L` is invariant form a subgroup of `G`.

For a `p`-system `h_1, ..., h_m` with `Gamma = <h_1, ..., h_m>`, the share of `Z_n` tends to 0. For each `n` choose a labelling `Q_n` with (b) for which the sum in (a) is least. By Lemma 2 it is invariant under `Gamma`. We call it *a labelling for `h`*. The index `n` is often left out.

**Lemma 3.** Let `Q` be a labelling for `h`, and `L` a labelling invariant under `Gamma`. Then there are functions `r_n` with `L_n(a) = r_n(Q_n(a))` for almost all `a`.

*Proof.* For a class `V` let `b(V) = sum_i |{a in V : L(phi(h_i)a) != L(a) or Q(phi(h_i)a) != Q(a)}|`. Then `sum_V b(V) = o(|A|)`. For a value `l` let `V_l = {a in V : L(a) = l}`; then `sum_l beta(V_l) <= b(V)`. If `|V_l| <= (3/4)|V|` for all `l`, then `eps_0|V| < b(V)` by (b); choose `r(V)` arbitrarily, with at most `|V| < b(V)/eps_0` exceptions. If `|V_l| > (3/4)|V|`, put `r(V) = l`. Then `V \ V_l` has at most `|V|/4` points and `beta(V \ V_l) <= b(V)`, so `|V \ V_l| <= b(V)/eps_0`. In both cases there are at most `b(V)/eps_0` exceptions in `V`. QED

**Lemma 4.** Let `k_1, ..., k_l` be a `p`-system and `t_1, ..., t_s in G` with `<k_1, ..., k_l> = <t_1, ..., t_s> = Delta`. Let `L_n : A_n -> Z` satisfy, for every `j`, `L(phi(t_j)a) >= L(a)` for almost all `a`. Then `L` is invariant under `Delta`.

*Proof.* Let `R` be a labelling for `k`, with constant `eps_0`. Fix a class `C` of `R` and an integer `u`, and let `C_u = {a in C : L(a) >= u}`. Let `b(C) = sum_j |{a in C : phi(t_j)a not in C or L(phi(t_j)a) < L(a)}|`. Since `R` is invariant under each `t_j in Delta`, `sum_C b(C) = o(|A|)`.

For each `j`, at most `b(C)` points of `C_u` are mapped out of `C_u` by `phi(t_j)`. As `phi(t_j)` is a bijection and `C_u` is finite, at most `b(C)` points of `C_u` are mapped out of `C_u` by `phi(t_j)^(-1)`. Write each `k_i` as a word in the `t_j` and their inverses. For almost all `a`, `phi(k_i)a` is the corresponding product of the maps `phi(t_j)` and `phi(t_j)^(-1)` applied to `a`; let `b'(C)` be the number of exceptions in `C`, over all `i`. If `a in C_u` is no exception and `phi(k_i)a not in C_u`, then some letter of the word leads from `C_u` out of `C_u`, and for each letter this happens for at most `b(C)` points `a`. So, with `N` the total length of the words,

```text
beta_k(C_u) <= N b(C) + b'(C),       beta_k(C \ C_u) <= N b(C) + b'(C) + sum_i |{a in C : phi(k_i)a not in C}|,
```

uniformly in `u`. Let `b*(C)` be the larger bound; `sum_C b*(C) = o(|A|)`. By (b), `min(|C_u|, |C \ C_u|) <= b*(C)/eps_0` for every `u`.

The sets `C_u` decrease from `C` to the empty set. Let `u` be the largest integer with `|C_u| >= |C|/2`. If `b*(C)/eps_0 < |C|/2`, then `|C \ C_u|` and `|C_(u+1)|` are at most `b*(C)/eps_0`, so `L = u` on `C` with at most `2b*(C)/eps_0` exceptions. Otherwise `|C| <= 2b*(C)/eps_0`. So off a negligible set `L` is a function of `R`, and `L` is invariant under `Delta` because `R` is. QED

## 5. A criterion for an action not to be sofic

**Theorem 5.** Let `G` act on `X`. Let `h_1, ..., h_m` be a `p`-system with `Gamma = <h_1, ..., h_m>`, let `k_1, ..., k_l` be a `p'`-system, and let `t_1, ..., t_s in G` with `<k_1, ..., k_l> = <t_1, ..., t_s>`. Assume `t_j h_i t_j^(-1) in Gamma` for all `i, j`. Let `x_0 in X` be fixed by all `h_i`, and let `g in t_1^(-1) Gamma t_1` with `g x_0 != x_0`. Then the action is not sofic.

*Proof.* Suppose that it is sofic. For `F`, `E` finite and `n in N` take a model `phi`, `pi`, `S` with `eps = 1/(n+1)`. Then `|A| > 0`, because `|S| > (1-eps)|A|`, and Section 4 applies. Let `lab(a) = pi_a(x_0)`. As `h_i^(-1)x_0 = x_0`, `lab(phi(h_i)a) = pi_a(h_i^(-1)x_0) = lab(a)` for almost all `a`, so `lab` is invariant under `Gamma`. As `pi_a` is injective and `g^(-1)x_0 != x_0`,

```text
lab(phi(g)a) = pi_a(g^(-1)x_0) != pi_a(x_0) = lab(a)     for almost all a.            (2)
```

Let `Q` be a labelling for `h`, and let `N(a)` be the size of the `Q`-class of `a`. For `t = t_j` put `Q_t(a) = Q(phi(t)a)`. This is invariant under `t^(-1) Gamma t`: for `g' = t^(-1)kt` with `k in Gamma`, `Q(phi(t)phi(g')a) = Q(phi(k)phi(t)a) = Q(phi(t)a)` for almost all `a`. In particular it is invariant under `Gamma`. The `Q_t`-class of `a` has exactly `N(phi(t)a)` elements.

*Sizes hardly shrink.* By Lemma 3, `Q_t` is almost everywhere a function of `Q`. So for every `kappa > 0` and almost all `a`,

```text
at least (1-kappa)N(a) points b of the Q-class of a have Q_t(b) = Q_t(a).              (3)
```

In particular `N(phi(t)a) >= (1-kappa)N(a)` for almost all `a`.

*Sizes hardly grow.* Let `w = 5/4`, and for `theta in [0,1)` let `L_theta(a) = floor(log_w N(a) + theta)`. Given `J >= 1`, take `kappa` with `1-kappa >= w^(-1/J)`. If `N(phi(t)a) >= (1-kappa)N(a)` and the fractional part of `log_w N(a) + theta` is at least `1/J`, then `L_theta(phi(t)a) >= L_theta(a)`. For each `a` exactly one `theta` in `{0, 1/J, ..., (J-1)/J}` has a fractional part below `1/J`, so for some `theta` this happens for at most `|A|/J` points. For every `n` choose the `theta` in `[0,1)` with the fewest exceptions, counted over all `t_j`. Since `J` is arbitrary, `L_theta(phi(t_j)a) >= L_theta(a)` for all `j` and almost all `a`. By Lemma 4, `L_theta(phi(t)a) = L_theta(a)` for almost all `a`, so `N(phi(t)a) <= (5/4)N(a)`.

*Classes are not merged.* Take `t = t_1`, `kappa = 1/8`, and call `a` good if (3) holds and `N(phi(t)a) <= (5/4)N(a)`. For almost all `a`, both `a` and `b = phi(g)a` are good and `Q_t(b) = Q_t(a)`. Suppose that `a` and `b` lie in different `Q`-classes `V` and `V'`. Each of them has at least 7/8 of its points in the same `Q_t`-class, whose size is therefore at least `(7/8)(|V|+|V'|)`. But this size is at most `(5/4)|V|` and at most `(5/4)|V'|`, so at most `(5/8)(|V|+|V'|)`, a contradiction. So `Q` is invariant under `g`. By Lemma 3, `lab` is almost everywhere a function of `Q`, so `lab` is invariant under `g` too. This contradicts (2). QED

## 6. The example

Let `p = 29` and `L = GL_3(F_p[x])`. The elementary matrices `a = e_12(1)`, `b = e_23(1)`, `c = e_31(x)` form a `p`-system: `[a,b] = e_13(1)`, `[b,c] = e_21(x)`, `[c,a] = e_32(x)`, each commutes with the two elements it comes from, and `4 < 29`. Let `s_1 = abc`, `s_2 = abca`, `s_3 = abcb`. Then `<s_1,s_2,s_3> = <a,b,c>`.

**No product of `n >= 1` of the elements `s_1, s_2, s_3` is 1.** Let `K_d` be the set of vectors in `F_p[x]^3` whose three entries have degree exactly `d` and the same leading coefficient. The matrix `abc` maps `(v_1,v_2,v_3)` to `((1+x)v_1 + v_2 + v_3, xv_1 + v_2 + v_3, xv_1 + v_3)`. So if all entries have degree at most `d` and `v_1` has degree exactly `d`, the image is in `K_(d+1)`. This applies to `v`, `av` and `bv` for `v in K_d`; the first entry of `av` has leading coefficient `2l != 0`, where `l` is that of `v`. So `s_i K_d` lies in `K_(d+1)`. As `(1,1,1) in K_0`, and `K_0` and `K_n` are disjoint for `n >= 1`, the claim follows. So the monoid `M_0` generated by `s_1, s_2, s_3` does not contain `s_1^(-1)`.

Let `R = F_p[L]` be the group algebra and `G = GL_4(R)`. Put

```text
h_1 = e_12(1),   h_2 = e_23(1),   h_(2+j) = e_31(s_j) for j = 1,2,3,   h_6 = e_34(1),
t_j = diag(1,1,1,s_j^(-1)),       k_1, k_2, k_3 = diag(1,1,1,a), diag(1,1,1,b), diag(1,1,1,c).
```

- `h_1, ..., h_6` is a `p`-system: `25 < 29`, `e_ij(r)^p = 1`, `[e_ij(r), e_jk(u)] = e_ik(ru)` commutes with both for distinct `i, j, k`, and the other pairs commute. Also `k_1, k_2, k_3` is a `p`-system and `<t_j> = <k_i>`.
- Let `Gamma = <h_1, ..., h_6>`. It contains `e_24(1) = [h_2,h_6]`, `e_14(1) = [h_1,e_24(1)]` and `e_34(s_j) = [h_(2+j),e_14(1)]`. As `t_j` commutes with `h_1, ..., h_5` and `t_j h_6 t_j^(-1) = e_34(s_j)`, `t_j h_i t_j^(-1) in Gamma` for all `i, j`.
- The matrices in `G` that have, together with their inverses, all entries in the subring `F_p[M_0]` form a subgroup, and it contains every `h_i`. The element `g_0 = t_1^(-1) h_6 t_1 = e_34(s_1^(-1))` is not in it. So `g_0 not in Gamma`.
- `G` is countable and residually finite. Finitely many elements of `G` involve finitely many elements of `L`; for large `n` the map `L -> L_n = GL_3(F_p[x]/(x^n))` is injective on these, so the map from `G` to the finite group `GL_4(F_p[L_n])` is injective on the given elements. So `G` is sofic, by left multiplication on finite quotients.

Let `X = (G x G)/{(g,g) : g in Gamma}`, and let the two factors act by left multiplication.

*Each factor acts freely*, because `(g,1)` fixes the coset of `(u,v)` only if `(u^(-1)gu, 1)` is in the diagonal. *A free action of a residually finite group is sofic:* given `F` and `E`, choose representatives of the orbits that meet `E` and write each `x in E` as `x = g_x o_x`, with `g_x` unique. Let `f : G -> K` be a homomorphism to a finite group that is injective on `{g_x : x in E}`. Take `A = S = K`, `phi(g)` the left multiplication by `f(g)`, and `pi_s(x) = (s^(-1)f(g_x), o_x)`. This is injective in `x`, and `pi_(f(g)s)(x) = (s^(-1)f(g)^(-1)f(g_x), o_x) = pi_s(g^(-1)x)`.

*The combined action is not sofic.* Apply Theorem 5 to `G x G` acting on `X`, with the elements `(h_i,h_i)`, `(k_i,k_i)`, `(t_j,t_j)`, with `x_0` the coset of `(1,1)` and with `(g_0,g_0)`. The assumptions hold because `g -> (g,g)` is an injective homomorphism, the elements `(h_i,h_i)` fix `x_0`, and `(g_0,g_0)` does not, as `g_0 not in Gamma`. QED

## Credit and status

That sofic groups can have actions that are not sofic, and the use of compressing elements against expanding components of sofic models, is due to Kun and Thom (Kun, arXiv:1606.04471; Kun and Thom, arXiv:1901.03963 and arXiv:2608.06222). The angle criterion for groups generated by finite `p`-groups is due to Dymara and Januszkiewicz, Ershov and Jaikin-Zapirin, and Kassabov. The step with the diagonal subgroup is that of `commuting-counterexample-from-kun-thom-pair`.

A Lean proof of this argument is being written in the folder `palomar-packages/older/gkp-commuting` of this repository; it is not finished on 16 December 2026. The claim itself was proved in Lean before, by the longer route. No human expert has reviewed this proof.
