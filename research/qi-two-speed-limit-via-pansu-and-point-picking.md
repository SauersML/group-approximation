---
rg: 2
id: qi-two-speed-limit-via-pansu-and-point-picking
kind: route
title: Bilipschitz maps of the cone keep the cosets of the abelian ideal; choose the slow speed as the size of the bending, choose scales by point-picking, and pass to the limit
target: qi-two-speed-limits-give-conservation-laws
requires: []
---
Notation as in the target. `C_0` stands for constants that depend only on `f`, `G`, `H`; they may grow from line to line.

## 1. The cone

**Lemma 1.** Every automorphism of `c` maps `V` to `V`. If `F` is a bilipschitz homeomorphism of `C`, then `F` maps every coset `p exp(V)` onto a coset of `exp(V)`; and for `b` in `B` we have `F(p b^x) = F(p) exp(m(x))` with a bilipschitz curve `m` in `B`, whose constants depend only on those of `F`.

*Proof.* If `V'` is another abelian ideal of codimension 1, then `V ∩ V'` is central and has codimension 1 in `V`, so the rank of `N` is at most 1. This is the first statement. Let `U : C -> R` be the homomorphism with `U(a) = 1`, `U(V) = 0`. By Pansu's theorem `F` has a graded automorphism as derivative almost everywhere, and it maps `B = V ∩ c_1` to `B`. So for `b` in `B`, by Fubini, `U o F` has derivative 0 almost everywhere on almost every line `p b^R`. It is Lipschitz, so it is constant on these lines, and by continuity on all. Let `I` be the closed subgroup of all `g` with `U(F(pg)) = U(F(p))` for all `p`. It contains `exp(B)`.
If `w` in `V_i` has `exp(Rw)` in `I`, then `exp(-tw) a^s exp(tw) a^-s = exp(t(exp(sN) - 1)w)` tends to `exp(xNw)` for `st = x`, `s -> 0`, and along this path `U o F` changes only on the two pieces `a^s`, `a^-s`, by at most `C_0|s|`. So `exp(xNw)` is in `I`. Hence `I` contains `exp(V)`. The same holds for `F^-1`.
So on almost every line `p b^R` the curve `F(p b^x)` is Lipschitz, stays in `F(p) exp(V)`, and has tangents in `B` almost everywhere; as `V` is abelian, it is `F(p) exp(m(x))` with `m` in `B`. By continuity this holds on all lines. The distance of `exp(m)` and `exp(m')`, `m, m'` in `B`, is `|m - m'|` for a suitable norm. QED

## 2. Coordinates and rescaling

Choose `a` in `g` over the class of `a`, and a linear isomorphism of `c` with `g` that sends `a` to `a`, `V` to `n_g`, `V_i + V_(i+1) + ...` to `n_g ∩ g^i`, and induces the given identification of the graded algebras. From now on `g` is the space `Ra + V` with a second bracket:

`[a,v] = Nv + ` terms in `V_k`, `k >= i+2`; `[v,w] = psi_G(v,w) + ` terms in `V_k`, `k > i+j+e`; for `v` in `V_i`, `w` in `V_j`.

(For `e < e(G)` the term `psi_G` is 0.) Every element is uniquely `exp(sum v_k) a^U`, `v_k` in `V_k`. `S_r` multiplies `v_k` by `r^k` and `U` by `r`. For `S, T >= 1` let `D = D_(S,T)` multiply `a` by `S` and `V_i` by `T S^(i-1)`. In the bracket for which `D` is an isomorphism onto `g`, a term of `[a,v]` in `V_k`, `v` in `V_i`, gets the factor `S^(i+1-k)`, and a term of `[v,w]` in `V_k` gets the factor `T/S^(k-i-j+1)`. So

(1) if `S -> infinity`, `S/T -> 0`, `T/S^(e+1) -> kappa`, then the rescaled groups `G_(S,T)` converge to `G'`; for `S = T -> infinity` they converge to `C`.

**Lemma 2 (short products).** Let nilpotent Lie brackets on the space `Ra + V` converge to a bracket for which `a` and `B` generate. There is a number `q`, and for every `rho > 0` a `delta > 0`, such that in all groups late in the sequence every element with coordinates of size at most `delta` is a product of at most `q` elements `a^x`, `b^x` with `|x| <= rho` and unit vectors `b` in `B`.

*Proof.* In the limit group a product map of such elements with parameters `|x_i| < rho` is a submersion at some point; the length can be chosen independent of `rho`, because the product maps are polynomial. Multiply by the inverse of the product at that point. The product maps of the sequence converge with their derivatives, so their images contain a fixed neighbourhood of 1. QED

**Lemma 3.** Let `f_z(g) = f(z)^-1 f(zg)`. For every `eps > 0` there is an `r_0` such that for all `z` in `G`, `r >= r_0` and all unit vectors `b` in `B`, in the coordinates of `H` and for all `|x| <= 1`,

- `S_(1/r) f_z(b^(rx))` differs by at most `eps` from `exp(m(x))`, where `m` is a curve in `B` with `m(0) = 0` that is bilipschitz with constant `C_0`;
- `S_(1/r) f_z(a^(rx))` has `U`-coordinate within `eps` of `s(x)`, where `s` is bilipschitz with constant `C_0`, `s(0) = 0`; its other coordinates are bounded by `C_0`.

*Proof.* If not, take `z_k`, `b_k` and `r_k -> infinity` that violate it. Left translations are isometries, so all maps `f_z` are quasi-isometries with the same constants as `f`. So by Pansu's theorem the maps `S_(1/r_k) f_(z_k) S_(r_k)` have a subsequence that converges, uniformly on compact sets, to a bilipschitz homeomorphism `F` of `C`, `F(1) = 1`. Now use Lemma 1; since `F` maps cosets of `exp(V)` onto cosets, it induces a bilipschitz map `s` of `C/exp(V) = R`. QED

*Remark.* This is the step that needs a quasi-isometry. `G` and `C` are always equivalent by a map with sublinear errors (Cornulier). For such a map the errors of `f_z` at scale `r` need not be small when `z` is far away compared with `r`, and the lemma can fail.

## 3. The two speeds

For `T >= 1` let `E(T)` be the supremum of `|U(f(z b^t)) - U(f(z))|` over all `z` in `G`, all unit vectors `b` in `B`, and `|t| <= T`. Let `M(T) = max(E(T), T^(1/(e+1)))` and `gamma = 1/(2e+2)`. `E` is nondecreasing and finite, and `E(T)/T -> 0` by Lemma 3. So `M(T)/T -> 0` and `M(T)/T^(gamma) -> infinity`.

**Lemma 4.** There are `T_m -> infinity` with `M(R T_m) <= 3R M(T_m)` for `R >= 1` and `M(theta T_m) <= 9 theta^(gamma) M(T_m)` for `1/T_m <= theta <= 1`.

*Proof.* Let `k(tau) = log M(exp tau)`, a function that is bounded on bounded sets. Then `k(tau) - gamma tau -> infinity` and `k(tau) - tau -> -infinity`. For given `L` choose `tau_0` in `[0,L]` with `k(tau) - gamma tau <= k(tau_0) - gamma tau_0 + 1` on `[0,L]`; then `tau_0 -> infinity` with `L`. Choose `tau_1 >= tau_0` with `k(tau) - tau <= k(tau_1) - tau_1 + 1` for all `tau >= tau_0`. Put `T = exp(tau_1)`. For `tau >= tau_1` this is the first inequality (`2.718... < 3`). For `tau_0 <= tau <= tau_1` it gives `k(tau) <= k(tau_1) - gamma(tau_1 - tau) + 1`; and for `tau <= tau_0`,
`k(tau) <= k(tau_0) - gamma(tau_0 - tau) + 1 <= k(tau_1) - gamma(tau_1 - tau) + 2`. QED

Put `S_m = M(T_m)`. Then `S_m -> infinity`, `S_m/T_m -> 0`, `T_m/S_m^(e+1)` is in `(0,1]`; pass to a subsequence with `T_m/S_m^(e+1) -> kappa`. If `S_m = E(T_m)` for infinitely many `m`, keep only these and choose `z_m` in `G`, a unit vector `b_m` and `|t| <= T_m` with

(2) `|U(f(z_m b_m^t)) - U(f(z_m))| >= S_m/2`.

Otherwise `kappa = 1`, and `z_m` is arbitrary. Let `D_m = D_(S_m,T_m)` and `Phi_m = D_m^-1 f_(z_m) D_m`, a map from `G_(S_m,T_m)` to `H_(S_m,T_m)`.

## 4. The limit

We look at increments `Phi_m(p)^-1 Phi_m(pg) = D_m^-1 f_z D_m(g)` with `z = z_m D_m(p)`. All estimates are uniform in `z`.

*Direction `a`.* `D_m a^x = a^(S_m x)`. By Lemma 3 with `r = R S_m`, for `|x| <= R`, the `U`-coordinate of the increment is `s(x) + o(1)` with a bilipschitz `s`, and the coordinate in `V_k` is `O(S_m^k/(T_m S_m^(k-1))) = O(S_m/T_m)`, which tends to 0.

*Direction `b`.* `D_m b^x = b^(T_m x)`. For `|x| <= X` cut the segment into at most `X T_m/S_m + 1` pieces of length `S_m` (the last one may be shorter). By Lemma 3 with `r = S_m` the image of the `l`-th piece is, after `D_m^-1`, a displacement with coordinate `(S_m/T_m)(m_l + o(1))` in `B`, with bounded `m_l` in `B`, with coordinates `(S_m/T_m) o(1)` in the other `V_k`, and with `U`-coordinate `o(1)`. Let `u_l` be the `U`-coordinate of the increment up to the beginning of the `l`-th piece. The rule for products is `(nu a^u)(nu' a^(u')) = nu exp(exp(u N_m) log nu') a^(u+u')`, where `N_m`, the operator `ad(a)` of the rescaled group, tends to `N`. So the part of the increment in `exp(V)` is the product over `l`, in this order, of

(3) `exp( (S_m/T_m)( exp(u_l N) m_l + o(1) ) )`,

as long as the `u_l` are bounded. They are: by Lemma 4, `|u_l| <= E(X T_m)/S_m <= 3X` for `X >= 1`, and `<= 9 X^(gamma)` for `1/T_m <= X <= 1`; for `X < 1/T_m` the bound at `1/T_m` holds, since `E` is nondecreasing.

*Compactness.* So the increments along `a^x` and `b^x` are bounded for bounded `x`, and small if `x` is small and `m` is large. By Lemma 2 for the groups `G_(S_m,T_m)` this holds for increments along all `g` in a small neighbourhood of 1, and those along `g` in a compact set are bounded, uniformly in the base point. So the `Phi_m` are bounded on compact sets and equicontinuous up to errors that tend to 0. A subsequence converges, uniformly on compact sets, to a continuous map `Phi : G' -> H'`.

*Statements 1, 2, 4.* Statement 1 is the limit of the direction `a`. Along `b` the `u_l` converge uniformly to `u(p b^x) - u(p)`, and a subsequence of the step functions with the values `m_l` converges weakly-* to a bounded function `beta` with values in `B`. The product (3) is, up to `o(1)`, the solution at `x` of `nu^-1 dnu/dx = exp(u_l N) m_l` on a nilpotent group, which is a polynomial in iterated integrals of the coefficients. The coefficients converge weakly-*, so their primitives converge uniformly, and so do the iterated integrals. This is the equation in 2. The `B`-coordinate of `nu(x)` is the integral of `beta`. By Lemma 3 with `r = R T_m` it is a bilipschitz curve `R m(x/R)` for `|x| <= R`. This is the last statement in 2. Statement 4 is the bound for `u_l` above.

*Statement 3.* If `kappa < 1`, then `S_m = E(T_m)` for all large `m`, and (2) gives `|u(b^x)| >= 1/2` for a limit `b` of the `b_m` and some `|x| <= 1`.

*The equation.* In `H'` the `V`-coordinates modulo `kappa psi_H(V,V)` are additive in `exp(V)`, and `kappa psi_H(V,V)` is invariant under `N`, since `N` is a derivation. So `l(h(p a^x)) = l(h(p))`, and `l(h(p b^x)) - l(h(p))` is the integral of `l(exp(u(p b^y) N) beta(y))` from 0 to `x`. For `l` on `B = V_1` (brackets lie in `V_k`, `k >= 3`) this says that `beta(y)` is the derivative of `h_1` along the line. This gives `~a l(h) = 0` and `A_b = l(exp(uN) beta_b)`. For distributions `[~v,~w] = ~[v,w]`. Apply this to `l(h)`, with `[a,v] = Nv` and `[v,w] = kappa psi_G(v,w)` in `G'`. QED

**Sources.** P. Pansu, Ergodic Theory Dynam. Systems 3 (1983), 415-445 and Ann. of Math. 129 (1989), 1-60. That quasiconformal maps preserve the cosets of a subgroup in many Carnot groups of this kind is due to X. Xie, https://arxiv.org/abs/1308.3031; Lemma 1 is a direct proof in our case. For the model filiform cone the argument is in `filiform-cone-invariant-via-two-speed-rescaling`.
