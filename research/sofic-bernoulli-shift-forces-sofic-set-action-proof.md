---
rg: 2
id: sofic-bernoulli-shift-forces-sofic-set-action-proof
kind: route
title: One coordinate event gives equivariant sets that differ by a fixed amount, and a power of the model separates finitely many points
target: sofic-bernoulli-shift-forces-sofic-set-action
requires: []
---

## 0. A lemma

**Lemma.** Let `s_n : G -> Sym(V_n)`, `V_n` finite, satisfy `d(s_n(gh), s_n(g)s_n(h)) -> 0` for all `g, h`. For `x` in `X` let `E_(x,n)` be subsets of `V_n` such that

(1) `|s_n(g)E_(x,n) triangle E_(gx,n)|/|V_n| -> 0` for all `g` in `G` and `x` in `X`;

(2) for a finite subset `E` of `X` there is `delta > 0` with `|E_(x,n) triangle E_(y,n)| >= delta |V_n|` for all `x != y` in `E` and all large `n`.

Then the condition in the definition of a sofic action on a set holds for this `E` and all finite `F` and `eps > 0`.

*Proof.* We may assume `s_n(1) = 1`: by asymptotic multiplicativity `d(s_n(1), 1) -> 0`. Fix `k` with `|E|^2 (1-delta)^k < eps/2`. Put `A = V_n^k`, let `phi(g)` act as `s_n(g)` in each coordinate, `B = {0,1}^k`, and for `v = (v_1, ..., v_k)` in `A` let `pi_v(x)` be the vector whose `l`-th entry is `1` if `v_l` is in `E_(x,n)` and `0` otherwise.

- `d(phi(gh), phi(g)phi(h)) <= k d(s_n(gh), s_n(g)s_n(h))`, which tends to `0`.
- For `x != y` in `E` the proportion of `v` with `pi_v(x) = pi_v(y)` is at most `(1-delta)^k` for large `n`. So `pi_v` is injective on `E` outside a proportion less than `eps/2`.
- The `l`-th entries of `pi_(phi(g)v)(x)` and `pi_v(g^(-1)x)` say whether `v_l` is in `s_n(g)^(-1)E_(x,n)` and in `E_(g^(-1)x,n)`. The symmetric difference of these two sets has the size of `E_(x,n) triangle s_n(g)E_(g^(-1)x,n)`, which is `o(|V_n|)` by (1). So the two vectors are equal for all `g` in `F` and `x` in `E` outside a proportion of the `v` that tends to `0`.

Let `S` be the set of `v` for which `pi_v` is injective on `E` and `pi_(phi(g)v)(x) = pi_v(g^(-1)x)` for all `g` in `F` and `x` in `E`. For large `n`, `|S| > (1-eps)|A|`. QED

## 1. Item 1

Choose a Borel set `C` in `Omega` with `0 < mu(C) < 1`. For `x` in `X` let `e_x` be the indicator function of `{w : w(x) in C}`. In the crossed product `u_g e_x u_g^* = e_(gx)`, because `(g.w)(gx) = w(x)`. For `x != y` the events are independent, so the trace of `|e_x - e_y|^2` is `2 mu(C)(1-mu(C)) > 0`.

Let the action be sofic. The embedding sends `u_g` to the class of a sequence of permutation matrices of `s_n(g)` in `Sym(V_n)`, and `e_x`, a projection in the ultraproduct of the diagonal matrices, to the class of a sequence of indicator functions of subsets `E_(x,n)` of `V_n`: cut a representative with values in `[0,1]` at `1/2`. The embedding is multiplicative and preserves the trace, so along the ultrafilter:

- `d(s_n(gh), s_n(g)s_n(h)) -> 0`, and `d(s_n(g), 1) -> 1` for `g != 1`, because `u_g` has trace `0`;
- `|s_n(g)E_(x,n) triangle E_(gx,n)|/|V_n| -> 0`;
- `|E_(x,n) triangle E_(y,n)|/|V_n| -> 2 mu(C)(1-mu(C))` for `x != y`.

`G` and `X` are countable, so there is a sequence of indices along which all these limits hold as ordinary limits. The first line says that `G` is sofic. The Lemma applies to every finite `E`, with `delta = mu(C)(1-mu(C))`. So the action on `X` is sofic.

## 2. Item 2

Apply item 1 to the action of `G` on `{0,1}^X` with the fair product measure.

## 3. Item 3

**Sufficiency.** If `H = G`, then `G/H` is one point, and the Lemma applies with any sofic approximation of `G` and empty sets `E_(x,n)`. Let `H != G`, and let `E` be a finite subset of `G/H`. The condition for `E` follows from that for a larger set, so let `E` have at least two points. Choose `q_c` in `c` for every coset `c`. For each ordered pair `c != c'` in `E` put `m = q_c^(-1) q_(c')`, which is not in `H`, and take `s_n` and `E_n` as in item 3 for this `m`. After passing to a subsequence, `|s_n(m)E_n triangle E_n| >= delta |V_n|` for some `delta > 0`. For every coset `b` put `E_(b,n) = s_n(q_b)E_n`. For `g` in `G`, `g q_b = q_(gb) h` with `h` in `H`, so `s_n(g)E_(b,n)` differs from `s_n(q_(gb))s_n(h)E_n`, and hence from `E_(gb,n)`, by `o(|V_n|)` points. This is (1). And `|E_(c,n) triangle E_(c',n)| = |E_n triangle s_n(m)E_n| + o(|V_n|)`, which is at least `(delta/2)|V_n|` for large `n`.

This is done for finitely many pairs. Let `P` be the set of these pairs, and write `s_n^p`, `V_n^p`, `E_(b,n)^p` and `delta_p` for the data of `p` in `P`. Let `V_n` be the disjoint union over `p` of `V_n^p x I_n^p`, where the finite sets `I_n^p` are chosen so that the pieces have equal size, and let `G` act by `s_n^p` on the first coordinate of each piece. Let `E_(b,n)` be the union of the sets `E_(b,n)^p x I_n^p`. Then (1) holds, and (2) holds for `E` with `delta = min over p of delta_p/(2|P|)`. By the Lemma the action on `G/H` is sofic.

**Necessity.** Let the action on `G/H` be sofic and `m` outside `H`. Let `F_n` be finite sets increasing to `G`, and let `E = {H, mH}`. For each `n` take `A_n`, `phi_n`, `B_n`, `S_n` and `pi_s` for `F_n`, `E` and `eps = 1/n`. For a subset `D` of `B_n` let `E_n` be the set of `s` in `S_n` with `pi_s(H)` in `D`.

- For `h` in `H` and large `n`: if `s` and `phi_n(h)s` are in `S_n`, then `pi_(phi_n(h)s)(H) = pi_s(h^(-1)H) = pi_s(H)`. So `phi_n(h)E_n` and `E_n` differ in at most `(2/n)|A_n|` points, for every `D`.
- For `m`: if `s` and `phi_n(m)s` are in `S_n`, then `pi_(phi_n(m)s)(mH) = pi_s(H)`, while `pi_(phi_n(m)s)(H) != pi_(phi_n(m)s)(mH)` by injectivity. Put `t = phi_n(m)s`. Then `t` is in `E_n` exactly when `pi_t(H)` is in `D`, and `t` is in `phi_n(m)E_n` exactly when `pi_t(mH)` is in `D`. For a uniformly random `D` exactly one of these holds with probability `1/2`. So some `D` gives `|phi_n(m)E_n triangle E_n| >= (1/2)(1-2/n)|A_n|`.

Finally let `r_n` be a sofic approximation of `G` on finite sets `R_n`, and replace `A_n` by `A_n x R_n` with `s_n(g) = phi_n(g) x r_n(g)`, and `E_n` by `E_n x R_n`. This is a sofic approximation of `G`, and the proportions above do not change.

## 4. Item 4

Call `m` *hidden* if for every sofic approximation `s_n` of `G` on `V_n` and all subsets `E_n` of `V_n`: if `|s_n(h)E_n triangle E_n|/|V_n| -> 0` for every `h` in `H`, then `|s_n(m)E_n triangle E_n|/|V_n| -> 0`. By item 3 the action on `G/H` is sofic if and only if every hidden element is in `H`. Elements of `H` are hidden. So it is enough to show that the hidden elements are exactly those of `H^sof`.

**Hidden elements are in the envelope.** Let `m` be hidden, let `G` act on `(Y, nu)` by a sofic p.m.p. action, and let `f` be an `H`-invariant square integrable function. The events `f in I`, for intervals `I` (for the real and the imaginary part), are `H`-invariant, and it is enough to show that they are `m`-invariant. Let `D` be an `H`-invariant event. As in Section 1 the embedding gives a sofic approximation `s_n` of `G` and sets `E_n` with `|s_n(g)E_n triangle E_n|/|V_n| -> nu(gD triangle D)` for every `g` in `G`. This limit is `0` for `g` in `H`, so it is `0` for `g = m`.

**Elements of the envelope are hidden.** Suppose `m` is not hidden, with `s_n` and `E_n` as witnesses. After passing to a subsequence, `|s_n(m)E_n triangle E_n|/|V_n|` tends to a number `delta > 0`. Take a free ultrafilter, the tracial ultraproduct of the matrix algebras over the `V_n`, the unitaries `U_g` given by `s_n(g)`, and the projection `e` given by `E_n`. Let `B` be the von Neumann algebra generated by the projections `U_g e U_g^*`, `g` in `G`. It lies in the ultraproduct of the diagonal matrices, it has separable predual, and the `U_g` normalize it. So `B` is `L^oo(Y, nu)` for a standard probability space with a p.m.p. action of `G`, and `U_g b U_g^*` is the image of `b` under `g`.

The trace of `b U_g` is `0` for `b` in `B` and `g != 1`, because `b` is diagonal and the diagonal part of `U_g` is `0`. So `B` and the `U_g` generate, by uniqueness of the GNS construction, a copy of the crossed product of `L^oo(Y)` by `G`, with the trace preserved, and the action on `Y` is sofic. The projection `e` is `H`-invariant, and `|U_m e U_m^* - e|^2` has trace `delta > 0`. So `m` is not in `H^sof`. ∎

## 5. The remark on the profinite closure

It is not used above. Let `G` be residually finite and `m` outside `HK` for a normal subgroup `K` of finite index. Take a sofic approximation of `G` on `V_n`, let `G` also act on `G/K` by left translation, and let `E_n` be the product of `V_n` with the image of `H` in `G/K`. In the product approximation on `V_n x G/K` this set is `H`-invariant, and `m` moves it by the proportion `2/[G:HK]`. So `m` is not hidden.
