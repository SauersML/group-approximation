---
rg: 2
id: subexponential-activity-rn-groups-are-sofic-proof
kind: route
title: Random pointer structures with rare stopping marks give permutation models of every such group
target: subexponential-activity-rn-groups-are-sofic
requires: []
---

`W = X*`, `|w|` is the length, `W_(<=m)` the words of length at most `m`. Products act right to left.

## 0. Notation for the groups

**`S(X)` is a self-similar group.** `(kl)|_w = k|_(l(w)) l|_w` gives `theta_(kl) <= theta_k + theta_l`;
`k^-1|_(k(w)) = (k|_w)^-1` gives `theta_(k^-1) = theta_k`; and `theta_(k|_x)(m) <= theta_k(m+1)`.

**Local data.** Let `g` be in `V_d(S(X))`. `Dom(g)` is the set of words `p` such that
`g(pu) = p' k(u)` for all `u`, for some `p'` in `W` and `k` in `S(X)`. Then `p'` is determined by
`g(pX^omega) = p'X^omega` and `k` by `g`; write `P_g(p) = p'` and `kappa_g(p) = k`. Directly:

- (0.1) if `p` is in `Dom(g)` then so is `pw`, with `P_g(pw) = P_g(p) kappa_g(p)(w)` and
  `kappa_g(pw) = kappa_g(p)|_w`; and `P_g(p)` is in `Dom(g^-1)`;
- (0.2) if `p` is in `Dom(g)` and `P_g(p)` in `Dom(h)`, then `p` is in `Dom(hg)`,
  `P_(hg)(p) = P_h(P_g(p))` and `kappa_(hg)(p) = kappa_h(P_g(p)) kappa_g(p)`.

`g` has *width* at most `C` if all words of length `>= C` lie in `Dom(g)` and in `Dom(g^-1)` and
`P_g`, `P_(g^-1)` change their length by at most `C`. Every `g` has finite width.

**Reduction.** `u -> 11u` conjugates `V_d(S(X))` onto its subgroup of elements supported in
`11X^omega`. So let `Gamma` be a countable group of elements of `V_d(S(X))` supported in
`11X^omega`. Let `V_1` be the group of `v` in `V_d = V_d(1)` supported in `11X^omega`. For `v` in
`V_1` let `Dom_V(v)` be the set of `p` such that, for some word `p'`, `v(pu) = p'u` for all `u`; there
`P_v(p) = p'`.
`v` has *depth* at most `R` if all `p` with `|p| >= R` lie in `Dom_V(v)` and `Dom_V(v^-1)` and satisfy
`|P_v(p)|, |P_(v^-1)(p)| <= |p| + R`.

If `v` has depth `<= R` and `p` is in `Dom_V(v)`, then `|P_v(p)| >= |p| - R`: put `q = P_v(p)` and take
`y` with `|qy| >= R`; then `P_(v^-1)(qy) = py`, so `|py| <= |qy| + R`. Hence depths `R_1, R_2` give
depth `<= R_1 + R_2` for the product.

## 1. An action of V_1 on nodes

Let `A = {1,...,d-1}` and `N = W x A`, the set of *nodes*; the length of `(w,a)` is `|w|`, and
`(w,a)x = (wx,a)` for `x` in `X`. The map `(w,a) -> w a 0^omega` is a bijection from `N` onto the set of
eventually zero sequences other than `0^omega`. `V_1` permutes the eventually zero sequences and fixes
`0^omega`. Let `sigma_v` be the resulting permutation of `N`; `v -> sigma_v` is a homomorphism. The
points `a 0^omega`, `a` in `A`, are not in `11X^omega`, so

- (1.1) `sigma_v` fixes the *roots* `(empty,a)`;
- (1.2) if `p` is in `Dom_V(v)`, then `sigma_v(p,a) = (P_v(p),a)`, and so
  `sigma_v((p,a)x) = sigma_v(p,a)x`;
- (1.3) if `v` has depth `<= R`, then `sigma_v` and `sigma_v^-1` raise the length by at most `2R`, and
  map nodes of length `< R` to nodes of length `< 2R`.

For (1.3): lengths `>= R` are covered by (1.2). If `|w| < R`, let `p` be the prefix of length `R` of
`wa0^omega`. The image point is `P_v(p) 0^omega`, with `|P_v(p)| <= 2R`, and it is `w'a'0^omega` with
`a' != 0`, so `|w'| < 2R`.

## 2. States, and the action of V_1 on them

Let `n >= d` and `q >= 2`. A *state* is `z = (T, m)` with `T : [n] x X -> [n]` and `m : [n] -> [q]`. Let
`Omega` be the finite set of all states with the uniform measure. Elements of `[n]` are *cells*; a
cell `c` is a *stop* if `m(c) = 1`. The address map `a_z : N -> [n]` is

```text
a_z(empty,a) = a,      a_z(nu x) = T(a_z(nu), x).
```

`z` is *D-tree-like* if `a_z` is injective on the nodes of length `<= D`.

**Definition.** Let `v` in `V_1` have depth `<= R` and let `z` be `D`-tree-like with `D >= 4R`. Put
`v.z = (T', m)`, where `T' = T` except at the cells `a_z(nu)` with `|nu| < R`, and there

```text
(2.1)   T'(a_z(nu), x) = a_z( sigma_v^-1( sigma_v(nu) x ) ).
```

By (1.2) the right side is `a_z(nu x) = T(a_z(nu),x)` when `|nu| >= R`. By injectivity (2.1) therefore
holds for **all** `nu` with `|nu| <= D`, and `v.z` does not depend on the choice of `R`.

**Lemma 1.** Let `v, v'` in `V_1` have depth `<= R`, `z` be `D`-tree-like, `D >= 10R`, `z' = v.z`.

1. `a_(z')(sigma_v(nu)) = a_z(nu)` whenever `|sigma_v(nu)| <= D - 2R`. So `z'` is `(D-2R)`-tree-like.
2. `v'.(v.z) = (v'v).z`.
3. If `v != 1`, then `v.z != z`.

*Proof.* (1) Induct on the length of `mu = sigma_v(nu)`. Roots: (1.1). Let `mu = mu_0 x` and
`nu_0 = sigma_v^-1(mu_0)`, so `|nu_0| <= |mu_0| + 2R <= D`. By induction and (2.1) for `nu_0`,
`a_(z')(mu) = T'(a_z(nu_0), x) = a_z(sigma_v^-1(mu_0 x)) = a_z(nu)`. For the second statement,
`sigma_v^-1` maps the nodes of length `<= D-2R` injectively to nodes of length `<= D`.

(2) `v'v` has depth `<= 2R`, so all three terms are defined. Let `T''` and `T^` be the pointer maps of
the two sides. `v.` changes `T` only at `a_z(nu)` with `|nu| < R`; `v'.` changes `T'` only at
`a_(z')(mu)` with `|mu| < R`, which are cells `a_z(nu)` with `|nu| < 3R` by (1) and (1.3);
`(v'v).` changes `T` only at `a_z(nu)` with `|nu| < 2R`. So `T'' = T^ = T` outside the cells `a_z(nu)`,
`|nu| < 3R`. Let `|nu| < 3R` and `mu = sigma_v(nu)`, so `|mu| < 5R <= D - 2R` and
`a_z(nu) = a_(z')(mu)`. By (2.1) for `v'` and `z'`,
`T''(a_z(nu),x) = a_(z')(lambda)` with `lambda = sigma_(v')^-1(sigma_(v')(mu)x)`. If `|mu| >= R` then
`lambda = mu x` has length `<= 5R`; otherwise its length is `<= 4R` by (1.3). So (1) applies and
`T''(a_z(nu),x) = a_z(sigma_v^-1(lambda)) = a_z(sigma_(v'v)^-1(sigma_(v'v)(nu)x)) = T^(a_z(nu),x)`.

(3) If `v.z = z`, then by (1) `a_z(sigma_v(nu)) = a_z(nu)` for `|nu| = R`; both nodes have length
`<= 2R`, so `sigma_v(nu) = nu`. Hence `P_v(p) = p` for all `|p| = R` and `v = 1`. ∎

## 3. Stopping

A *marking* is a map `S : W -> {0,1}`. A word is *open* if `S = 0` on all its prefixes, itself
included. For a word `p` put `S^p(w) = S(pw)`. For `k` in `Aut(X*)` define `k^S` in `Aut(X*)` letter by
letter: `k^S(empty) = empty`, and

```text
k^S(wx) = k^S(w) k|_w(x)  if w is open,      k^S(wx) = k^S(w) x  otherwise.
```

If `S(empty) = 0` then `k^S(xu) = k(x) (k|_x)^(S^x)(u)`.

Let `g` have width `<= C` and let `S = 0` on `W_(<=C)`. For `|p| = C` put

```text
g_S(pu) = P_g(p) kappa_g(p)^(S^p)(u),       u finite or infinite.
```

This is a homeomorphism of `X^omega` and a map on words of length `>= C`. It satisfies

- (3.1) for `|w| >= C`: `g_S(wx) = g_S(w) kappa_g(w)(x)` if `w` is open, and `g_S(wx) = g_S(w)x`
  otherwise. So `g_S(w) = P_g(w)` if `w` is open, `|w| >= C`. Also `| |g_S(w)| - |w| | <= C`;
- (3.2) `g_S(wX^omega) = g_S(w)X^omega` for `|w| >= C`.

Call `w` *g-active* if `|w| >= C`, `w` is open and `kappa_g(w) != 1`. Prefixes of length `>= C` of an
active word are active. If `|w| >= C` and `w` is not active, then `g_S(wu) = g_S(w)u` for all `u`: below
a word that is not open nothing is changed, and if `kappa_g(w) = 1` all later sections are trivial. So

- (3.3) for `v = g_S`: every `w` with `|w| >= C` outside the active set satisfies `v(wu) = g_S(w)u`.

For a state `z` let `S_z(w) = 1` if `a_z(w,a)` is a stop for some `a` in `A`, and `S_z(w) = 0` otherwise.

**Lemma 2.** Let `g`, `h`, `hg` be supported in `11X^omega`, of width `<= C`, `C >= 2`. Let `z` be
`D`-tree-like with `D >= 10(R+2C)`, `R >= 3C`, `S = S_z = 0` on `W_(<=3C)`, with no `g`-active and no
`hg`-active word of length `R`. Then:

1. `v = g_S` is in `V_1` and has depth `<= R+C`.
2. Let `z' = v.z` and `S' = S_(z')`. Then `S' = 0` on `W_(<=2C)`, and `S'(g_S(w)) = S(w)` for all `w` with
   `|w| >= C` and `|g_S(w)| <= D - 2(R+C)`.
3. There is no `h`-active word of length `R+C` for `S'`, `h_(S')` is in `V_1` with depth `<= R+2C`, and
   `h_(S') g_S = (hg)_S`.

*Proof.* (1) By (3.3) and the hypothesis, `v(pu) = g_S(p)u` for `|p| >= R`, with length change at most
`C`. The words `g_S(p)`, `|p| = R`, form a complete prefix code with lengths `<= R+C`. So any `r'` with
`|r'| >= R+C` is `g_S(p)y` and `v^-1(r'u) = pyu`, again with length change at most `C`. If `|p| = C` and `p`
does not begin with `11`, then `P_g(p) = p` and `kappa_g(p) = 1`; so `v` is supported in `11X^omega`.

(2) By Lemma 1(1), `a_(z')(sigma_v(nu)) = a_z(nu)` if `|sigma_v(nu)| <= D-2(R+C)`, and `m` is unchanged.

(*) *If `w_1` is not in `Dom_V(v)`, then `S(w_1) = 0`.* If `|w_1| < C` this is assumed; otherwise `w_1` is
active by (3.3), hence open.

Let `w` be as stated and `w' = g_S(w)`. If `w` is in `Dom_V(v)`, then `P_v(w) = w'` by (3.2), so
`sigma_v(w,a) = (w',a)` for all `a`, and `S'(w') = S(w)`. If `w` is not in `Dom_V(v)`, then `S(w) = 0` by
(*). Moreover `w'` is not in `Dom_V(v^-1)`: otherwise `v^-1(w'u) = w''u`, where `w'' = w` by (3.2), and `w`
would be in `Dom_V(v)`. For each `a` write `(w',a) = sigma_v(w_1,b)`. Then `w_1` is not in `Dom_V(v)`,
since otherwise `w' = P_v(w_1)` would be in `Dom_V(v^-1)`. By (*) `S(w_1) = 0`, so the cell
`a_(z')(w',a) = a_z(w_1,b)` is not a stop. This holds for all `a`, so `S'(w') = 0 = S(w)`.

Let `|w'| <= 2C`, `a` in `A` and `(w',a) = sigma_v(w_1,b)`. If `w_1` is not in `Dom_V(v)`, then
`S(w_1) = 0` by (*). If it is, then `w' = P_v(w_1)`; either `|w_1| < C`, or `w' = g_S(w_1)` and
`|w_1| <= |w'| + C <= 3C`. In all cases `S(w_1) = 0`. So `S'(w') = 0`.

(3) *Openness.* Let `|w| >= C`, `w' = g_S(w)`, `|w'| <= D-2(R+C)`. Then `w` is open for `S` iff `w'` is open
for `S'`. Indeed let `p` be the prefix of `w` of length `C`. The prefixes of `w'` that are at least as long
as `g_S(p)` are the `g_S(w_1)` with `w_1` a prefix of `w` and `|w_1| >= C`, and `S'(g_S(w_1)) = S(w_1)`.
The shorter ones have length `<= 2C`, where `S' = 0`; and `S = 0` on the prefixes of `w` shorter than `C`.

*No active word.* Let `|w'| = R+C` be `h`-active for `S'`. By the code in (1), `w' = g_S(w)` with
`|w| >= R`. `w'` is open, so `w` is open and `w' = P_g(w)`. By (0.2)
`kappa_(hg)(w) = kappa_h(w') kappa_g(w)`. As `|w| >= R`, `w` is neither `g`- nor `hg`-active, so both
`kappa_g(w)` and `kappa_(hg)(w)` are trivial, and `kappa_h(w') = 1`, a contradiction. Part (1), whose
proof used only that `S = 0` on `W_(<=C)` and that there is no `g`-active word of length `R`, now
applies to `h`, `S'` and `R+C`.

*The product.* We show `h_(S')(g_S(w)) = (hg)_S(w)` for `2C <= |w| <= R+2C`, by induction. If `|w| = 2C`,
then `w` is open, `g_S(w) = P_g(w)` has length `>= C` and is open for `S'`, so by (3.1) and (0.2) both
sides are `P_(hg)(w)`. Let the claim hold for `w` and let `w' = g_S(w)`. If `w` is open, then `w'` is
open; by (3.1) `g_S(wx) = P_g(wx) = w'y` with `y = kappa_g(w)(x)`, then `h_(S')(w'y) = P_h(w'y)`, and
`P_h(P_g(wx)) = P_(hg)(wx) = (hg)_S(wx)`. If `w` is not open, neither is `w'`, and all three maps just
append `x`. Finally let `|w| = R+2C`. Then `g_S(wu) = g_S(w)u`; `|g_S(w)| >= R+C`, so
`h_(S')(g_S(w)u) = h_(S')(g_S(w))u`; and `(hg)_S(wu) = (hg)_S(w)u`. So the homeomorphisms agree. ∎

## 4. The permutation models

Let `E` be a finite symmetric subset of `Gamma` containing `1`, and `0 < eps < 1`. Let `F = EE`, which
contains `E`. Choose the parameters in this order.

- `C >= 2` such that all elements of `F` have width `<= C`.
- `r >= 3C` such that every `g != 1` in `E` has a word `p` with `C <= |p| <= r` and `P_g(p) != p`. It
  exists: if `P_g(p) = p` for all `|p| >= C`, then `g = 1`.
- `q` with `(d-1) |W_(<=r)| / q <= eps/3`.
- `R >= r` with `sum_(g in F) sum_(|p|=C) theta_(kappa_g(p))(R-C) (1-1/q)^R <= eps/3`. This is possible
  because the sums are finite and all `kappa_g(p)` lie in `S(X)`: this is the only place where the
  activity bound is used.
- `D = 10(R+2C)`, and `n` so large that a uniform `T` gives a `D`-tree-like state with probability
  `>= 1 - eps/3`. If `K` is the number of nodes of length `<= D`, reveal pointers one at a time: the
  failure probability is at most `K^2/n`.

`Good` is the set of `D`-tree-like states `z` with `S_z = 0` on `W_(<=r)` and with no `g`-active word of
length `R` for any `g` in `F`. **`|Good| >= (1-eps)|Omega|`.** Fix `T` such that the state is
`D`-tree-like. The marks of the cells `a_z(nu)`, `|nu| <= D`, are then independent and uniform. The second
condition fails with probability at most `(d-1)|W_(<=r)|/q`. A word `w` of length `R` with
`kappa_g(w) != 1` is open with probability `(1-1/q)^((d-1)(R+1)) <= (1-1/q)^R`, and the number of
such words is `sum_(|p|=C) theta_(kappa_g(p))(R-C)`.

For `g` in `E` and `z` in `Good` put `phi(g)(z) = g_(S_z).z`. This is defined by Lemma 2(1).

- **Product.** Let `g, h` be in `E` and `z` in `Good`, `z' = phi(g)(z)`, `S' = S_(z')`. By Lemma 2(3) and
  Lemma 1(2) with depth bound `R+2C`,

  ```text
  (4.1)   h_(S').z' = (h_(S') g_S).z = (hg)_S.z .
  ```

- **Injectivity.** For `h = g^-1` the right side of (4.1) is `z`, as `1_S = 1`. The left side depends on
  `z'` only. So `phi(g)` is injective on `Good`; extend it to a permutation `Phi(g)` of `Omega`, with
  `Phi(1) = id`.
- **Almost multiplicative.** Let `g, h, hg` be in `E`. The set of `z` in `Good` with `phi(g)(z)` in `Good` has
  at least `(1-2eps)|Omega|` elements, because `Phi(g)` is a permutation. On it (4.1) says
  `Phi(h)Phi(g)z = Phi(hg)z`.
- **Almost free.** Let `g != 1` be in `E` and `z` in `Good`. With `p` as in the choice of `r`, `p` is open and
  `g_S(p) = P_g(p) != p`, so `g_S != 1` by (3.2), and `Phi(g)z != z` by Lemma 1(3).

So `Phi` is multiplicative on `E` up to normalized Hamming distance `2 eps`, and every `g != 1` in `E` fixes
at most `eps |Omega|` points. `E` and `eps` were arbitrary, so `Gamma` is sofic. ∎

## Corollaries

If `G <= S(X)` is countable and self-similar, then `V_d(G) <= V_d(S(X))` is countable. By the
inequalities of Section 0 it is enough to bound the activity of generators. Below, `(s_0,s_1,...)`
lists the sections at the letters, and a permutation in front is the action on the first letter.

- Grigorchuk group: `a = (0 1)(1,1)`, `b = (a,c)`, `c = (a,d)`, `d = (1,b)`; activity at most `2`.
- Basilica group: `a = (1,b)`, `b = (0 1)(1,a)`; activity at most `1`.
- Gupta–Sidki 3-group: `a = (0 1 2)(1,1,1)`, `t = (a,a^-1,t)`; activity at most `3`.
- Hanoi tower group on three pegs: `a_(ij) = (i j)` with section `a_(ij)` at the third letter and trivial
  sections at `i` and `j`; activity `1`.

For a finite automaton, polynomial activity in Sidki's sense (*Automorphisms of one-rooted trees:
growth, circuit structure and acyclicity*, J. Math. Sci. 100 (2000)) gives a polynomial bound on
`theta_k`. For infinite-state elements `theta_k` counts all nontrivial sections, as defined in the claim.

**Credit.** The random pointer model of Section 2 for `V_1`, the passage to elements supported in
`11X^omega` and the coding `w -> w10^omega` of nodes come from Chaudkhari, Juschenko and Muliarchyk,
arXiv:2610.25415, Sections 4 and 6; here with `d-1` roots instead of one.
