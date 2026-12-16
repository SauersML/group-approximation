VERDICT: correct
REVIEWER: ref-rigid-1
PROVER: ga-recognize

Scope: Sections 1 to 5 of the route. The reviewer is an AI. The changes that the final report asks for were made after it, in the words it gives or nearly so; the changed sentences were not read again.

# Final report, on the text as it stands

VERDICT: correct (Sections 1 to 5 as they stand now; two sentences must be reworded, W1 and W2; no step of the proof changes)

Second reading, by hand, of the changed places in Sections 1 to 5 and of parts 1 and 2 of the theorem. Sections 6 and 7 and the list of cones were not refereed.

**The seven gaps of r1.md are closed.** G1: the norm is now the Carnot-Caratheodory distance. G2: `chi` depends on `A` (but see W2). G3: `theta < 1/k_1`, `delta' < delta`; the final choice respects this, as `k_1` comes first. G4: Borel partition. G5, G7: see below. G6: said in the proof. The new assumption `|w_1| <= S` for `|p| <= 2k_0 l` is right and is met in Proposition 1 if `k_1 >= 1 + 2k_0`, and in Proposition 2 by the global bound.

**`|X_j Y_m| <= C_0`, after (4): correct.** `y = w_1 - w_1^m` does not depend on `L`. For `L = 0`, `X_j w_1 = Gamma_(j,1)` is bounded, a shortest curve from `p` to `ph` has length at most `k_0 m`, and (2) gives `(C_0/m) C_0 m`.

**The logarithm: correct.** Proposition 2 gives `|D_i| <= C_0`, so `|Y_(2^i)| <= C_0(1+i)`. With `m >= (1+|p|)^(4/3)` the error `|p| m^(-3/4)` is at most 1, and `i <= 1 + (4/3) log_2(1+|p|)`. The formula for `v_o` holds at every point of `O`, not only almost everywhere, so no measure enters. The passage from `p` to `g` uses `|p| <= C_0|g|` for `|g| >= 1` and a bounded `p` for `|g| < 1`. The passage from the smoothed map to the given `f` costs a constant, and `log(2+|g|) >= log 2`. So part 1 is proved as claimed, for every quasi-isometry `f`.

**"The logarithm in 1 is needed": correct.** I checked the example in class 2. With `a = u(zg) - u(z)`, `u = log(2+|z|)`, one has `|a| (1+|z|) <= C` for `|g| <= 1`, so the map is Lipschitz. For large `|g| = r` the change in the second layer is `O(r log r)`, small against `r^2`, so the lower bound holds. The map is onto by a proper homotopy to the identity. The map `z -> z exp(y(z))` is also a quasi-isometry (class at least 2).

**Part 2 for Lipschitz `f`: correct.** The smoothed map is Lipschitz, so "every quasi-isometry is at bounded distance from such a map" is proved in Section 2. For Lipschitz `f` and `f'` the closure of the pairs is compact and metrizable, `G` acts continuously, and the projection is onto. The fixed point argument is right, and the errors of `f` and `f'` differ by a bounded function on the closure. The bound does not depend on the measure; the claim could say so.

**Must change**

W1. Before Lemma 1. "has only finitely many solutions" is false (the solutions form a vector space), and left-invariant fields do not have constant coefficients. New text:
"The next lemma is a case of a known principle in the theory of overdetermined systems (V. Guillemin, D. Quillen, S. Sternberg, J. Analyse Math. 18 (1967), 107-112; D. Spencer, Bull. Amer. Math. Soc. 75 (1969), 179-239): a system without complex characteristic directions has a space of solutions of finite dimension. On `C` the equations `R_(k,j) = 0` are those of the contact vector fields, and there the lemma is close to the theorem of Ottazzi and Warhurst quoted in the target. We give a short proof."
Source for the credit: Kleiner, Mueller and Xie (src/2004.09271.txt, before Theorem 1.10) say that Ottazzi and Warhurst build on these two papers. I have not read the two papers.

W2. Lemma 5. Proposition 1 moves a derivative to `chi`, so a bound on `chi` alone is not enough. The proof gives more. New text:
"For every `A` in `AA` there are test functions `chi_(k,j)` with values in `Hom(V_k,V_1)`, `2 <= k <= s`, all with integral 0 and with support in `|p| <= k_0`, which are bounded uniformly in `A` together with each of their derivatives, such that for all `w_k` as in Lemma 4 with `L` the restriction of `A`"

**Better, not necessary**

W3. Section 2, *Translates*: "`Gamma_j(o)`, the derivative of `t -> o(exp(t x_j))` at `t = 0`, is a continuous bounded function on `O`, and the derivative of `t -> o(g)^-1 o(g exp(t x_j))` at `t = 0` is `Gamma_j(og)`."

W4. Claim, part 2, last words: "the functions `F -> F(g)_1 - L g_1` are bounded in every `L^p`, `p < infinity`, uniformly in `g`, with a bound that does not depend on the measure."

# First report, before the repairs

VERDICT: correct (Sections 1 to 5 of rigid-route.md only; seven small gaps, all filled below)

Scope: `out/rigid-route.md`, Sections 1 to 5, line by line. All by hand; nothing was computed or compiled. I did not referee Sections 6 and 7 or the lift lemma. I take from the literature without re-proof: Pansu's theorem, the Taylor inequality on stratified groups (Folland-Stein), Calderon-Zygmund theory on homogeneous groups, transference (Coifman-Weiss). I did not look these up again.

# A. Small gaps, with repairs

**G1. Lemma 4, "by integration along horizontal curves from 1".** The bound on `w_1` is assumed only for `|p| <= k_0 l`. For a general homogeneous norm the horizontal curve from 1 to `p` can leave this ball, and then nothing is known on it. The step is used for `w_2` and again for every `w_k`.
Repair: let `|p|` be the Carnot-Caratheodory distance from 1 to `p`. It is a homogeneous norm, a shortest curve from 1 to `p` stays in the ball of radius `|p|`, and `|ph| <= |p| + |h|`. No other step needs a smooth norm. This should be said where `|p|` is introduced.

**G2. Lemma 5, the order of the quantifiers.** The text says that there are `chi_(k,j)` that serve all `L` from `AA`. The proof gives functions that depend on the automorphism: `chi^A_(k,j) = A|V_1 o chi_(k,j) o A^-1|V_k`. As stated the lemma is not proved (I expect it to be false).
Harmless: Proposition 1 uses only bounds on the `chi`, which are uniform for `A` in the compact set `AA`, and Proposition 2 uses only `L = 1`. Say "for each `A` in `AA` there are ..., bounded uniformly in `A`, with supports in `|p| <= k_0`".

**G3. Inequality (6), range of the parameters.** The text allows all `theta, delta, delta'` in `(0,1)`. It needs `delta' <= delta` (for `m <= l`) and `theta <= 1/k_1` (Taylor's formula is used only on `|q| <= R/k_1`). For `theta > 1/k_1`, (6) is trivial with `C_1 >= k_1^2`, as `E` is nondecreasing. In the final choice both conditions can be met. With the norm of G1, `k_1 >= max(1 + 2k_0, b^N)` is enough, `b` the constant in Taylor's formula.

**G4. Smoothing.** A quasi-isometry need not be measurable, so the averages may not exist. Repair: first make `f` constant on the cells of a countable Borel partition of `G` into sets of bounded diameter. This moves `f` by a bounded distance.

**G5. `|X_j Y_m| <= C_0`, "because `X_j w_1` is bounded".** The left-invariant derivative does not commute with `v -> v^m`, so this is not immediate. Repair: `Y_m` does not depend on `L`, so take `L = 0`. Then `v` is Lipschitz along horizontal curves with a constant `C_0`, so `sup |v(ph) - v(p)| <= C_0 k_0 m` for `|h| <= k_0 m`, and (2) gives `|X_j v^m| <= C_0`. Subtract from `X_j v`.

**G6. Proposition 2, small `i`.** Lemma 4 needs `S <= l`. With `S = C_0 l^(1/4)` this fails for finitely many `i`. For these `i` both sides of the proposition are bounded, so they go into the error term.

**G7. Part 2 for the given map `f` (end of Section 5).** Two things are missing.
(i) The statement is about an invariant measure `mu` on the closure for `f`. One needs an invariant measure on the closure of the pairs that projects to `mu`. It exists: the measures on the compact space of pairs that project to `mu` form a nonempty compact convex set, `G` acts on it, and `G` is amenable also as a discrete group.
(ii) With pointwise convergence on a countable dense subgroup only that subgroup acts, and a limit has no values at other `g`; so "invariant under `G`" and "uniformly in `g`" have no meaning there. Repair: use pointwise convergence on all of `G`. The closure is compact (Tychonoff), every `g` acts by a homeomorphism, and `F -> F(g)_1` is continuous. The projection to `O` gives a `G`-invariant measure on `O`, and Proposition 3 applies. The two errors differ by a bounded function.
The claim should name the topology, or assume that `f` is continuous.

# B. What I checked

**Lemma 1 (M is finite-dimensional): correct.**
- Degrees: `deg V_k* = 1-k` makes the relations homogeneous, and `N = deg a + 1 + (1-k)` gives `deg a = N+k-2 >= N > 0`.
- (a) An infinite-dimensional finitely generated graded `S(V_1)`-module has a point `xi`, not 0, in its support. The dual of the fibre there is the system `xi(x) w_k = [w_(k-1),x]`. If `w_1 = 0` then all `w_k = 0`. `w_(s+1) = 0` is consistent because `V_s` is central. The two Jacobi computations are right, the induction runs over all `j` at once, as it must, and `ad w_1` has rank at most 1. This contradicts (B) exactly as (B) is stated, over the complex numbers.
- (b) `z` lies in `[nn,nn]`, so `(M/zM)/[.,.]` is `M/[nn,nn]M`. Graded Nakayama gives finite generation over `C[z]`. The torsion is a submodule because `z` is central. The trace argument is right.
- Passing from complex to real coefficients is linear algebra.

**Lemma 2: correct.** `Y* = -Y` because Haar measure is bi-invariant. The step `sum m_I X^I = 0` implies `sum m_I (X^I)* b = 0` holds because the adjoint is an anti-automorphism of `UU`. The pairing of homogeneous polynomials of degree `n` with `UU_n` is perfect.

**`eta` and (2): correct.** I derived `X^I v^m(q) = (-1)^N m^-N` times the integral of `v(q d_m p) (X^(R,I) eta)(p)`. The right-invariant fields also lower the degree by 1, so `psi^I` kills all polynomials of degree less than `N`.

**Section 2: correct up to G4.** Existence, uniqueness and left-equivariance of the centre; the action on `O`; (3); compactness of `O`; continuity of `Gamma_j` on `O` (bounds on all derivatives turn uniform into smooth convergence). In Lemma 3 the uniformity in `o` holds since all `o` have the same constants.

**Lemma 4 (frame): correct up to G1.** From `o = A W' e^(w_1)`:
`Gamma_j = Ad(e^(-w_1)) [ Ad(W'^-1) L x_j + W'^-1 X_j W' ] + e^(-w_1) X_j e^(w_1)`.
Apply `Ad(e^(w_1))`; this is the formula in the text. The series `X_j w_1 + [w_1,X_j w_1]/2 + [w_1,[w_1,X_j w_1]]/6 + ...` is `((e^ad - 1)/ad)(X_j w_1)`, with the right signs. The layer `V_2` gives
`X_j w_2 = Gamma_(j,2) + [w_1, L x_j] + [w_1,X_j w_1] - [w_1,X_j w_1]/2`, as claimed.
No term mixes `w_1` with `w_i`, `i >= 2`. That is what the conjugation is for, and it is why the list of four classes is complete. In layer `V_k`, `k >= 3`:

| class | size | why at most `l^(k-3) S^2` |
|---|---|---|
| `(ad w_1)^n` on `X_j w_1` or `Gamma_j`, `n+1 <= k` | `S^(k-1)` | `S <= l`, `S >= 1` |
| `[w_i, L x_j]`, `i <= k-2`, not in `c` | `l^(i-1) S` | `i-1 <= k-3`, `S >= 1` |
| degree `m >= 2` in `w_i`, one `L x_j` | `l^(k-1-m) S^m` | equals `l^(k-3) S^2 (S/l)^(m-2)` |
| degree `m >= 1` in `w_i`, one `X_j w_i` | `l^(k-2-m) S^(m+1)` | equals `l^(k-3) S^2 (S/l)^(m-1)` |

Then `|X_j w_k| <= C_0 l^(k-2) S` and `|w_k| <= C_0 l^(k-1) S`. The induction uses only indices below `k`.

**Lemma 5: correct up to G2.** The defect of `w^_k` is `l^(2-k)` times the defect of `w_k`. For `k >= 3` this gives `l^(2-k) l^(k-3) S^2 = S^2/l`; for `k = 2` the power of `l` is 0. The `chi` have integral 0 because the `a^I` have positive degree. The extra error for `L` near `AA` is `l^(2-k) eps l^(k-2) S = eps S`, also for `k = 2`.

**(4), (5): correct** (for the derivative bound see G5).

**Inequality (6): correct up to G3.** The terms of (5), after integration against `chi`:
- `[w^m, X w^m]`, `[y, X w^m]`, `[X w^m, y]`: `C_0 S (S/m)`;
- `X_j[w^m, y]`: `C_0 S^2/l`, at most `C_0 S^2/m`;
- `[y, X_j y]`: `C_0 E(k_0 delta' R)`, with no factor `S`. This is the decisive point, and it is right.

As `S^2/m = S (S/(delta' R))` and `S/R -> 0`, this is `o(1) S` for fixed `delta'`. The step from `v(q d_l p)` to the displacement of `oPi(q)` uses that `psi^I` kills constants (not said in the text). The Taylor error on `|q| <= theta R` is `C_0 (theta/delta)^N D`, at most `C_0 theta^2 delta^-N D` as `N >= 2`. The components of `P` of degree `d >= 2` gain `theta^d`. The part of degree at most 1 is affine in `q_1`, so it can be moved into `L`.

**Choice of scales: correct.** The constants are `e <= 3` and `e^2 <= 9`. The step for `tau_0 <= tau <= tau_1` uses `beta < 1`. `k(tau_1) >= k(tau_0) + tau_1 - tau_0 - 1` tends to infinity. After division by `E(T_i)` the first term is `C_1 theta^2 * 3 k_1/theta = 3 C_1 k_1 theta`. The order `theta`, `delta`, `delta'`, `i` is allowed by the dependences in Part C.

**Part 1: correct.** The sum over dyadic scales converges for `beta < 1`; `L_(og) = L_o` by (3); `L_o` is a limit of the minimizers, so it does not depend on `beta`.

**Proposition 2: correct up to G6.** With `l = 2^i`: the error of Lemma 5 is `S^2/l = l^(-1/2)`; the first four terms of (5) are `l^(1/4 - 3/4)` or `l^(1/2)/l`. The telescoping identity is right. The remaining brackets are `O(2^(-n/2))`, so the series converges uniformly with tail `O(l^(-1/2))`. The sum of `[D_n, Y_(2^n)]`, `n < i`, is `O(l^(1/2))`, and its derivative costs `1/l`. So
`h_j = Gamma_(j,2) + (1/2)( [Y_1,X_j Y_1] + the sum over all n of the brackets )`.
It is bounded, continuous, and the same for all `i`, which Proposition 3 needs. The argument works for every `beta < 1/2`.

**Proposition 3: correct.** The substitution gives the kernel `2^(-nQ) chi_j(d_(2^-n) p)`. `u -> integral of K(q) u(pq) dq` is a right convolution, bounded on `L^p(F)`, `1 < p < infinity`, uniformly in `i`. `K_(i,j)` has compact support, so transference applies to the action of `F` through `Pi`. `p = 1` follows from `p = 2`. The formula with `O(|p| m^(-3/4))` is right (here the bound on `X_j v^m` is global, so G1 does not matter). Weak limits commute with the action, and the norm bounds pass to the limit.

# C. Constants

| constant | the text says | true? |
|---|---|---|
| `N`, `eta`, `chi`, `k_0` | choices made once | yes; they depend on `c` only. `k_0` comes before `k_1` and `C_0` |
| `k_1` | fixed | yes; depends on `k_0` and Taylor's formula |
| `C_0` in Lemma 4 | independent of `o, l, S`, and of `L` for bounded `L` | yes, after G1 |
| `C_0` in Lemma 5 | uniform over `AA` | yes; the functions `chi` are not (G2) |
| `C_0` in `D` | independent of `delta, delta'` | yes |
| `o(1)` | depends on `delta, delta'` | yes; uniform in `o` and `q`, which is needed |
| `C_1` in (6) | independent of `theta, delta, delta'` | yes |
| `C_delta` in (6) | independent of `delta'` | yes; it is `C_0 delta^-N`, and independent of `theta` too |
| `C_beta` | depends on `beta` | yes; found by contradiction, so no explicit value |
| `C_0` in Section 5 | as before | it now contains `C_beta` for `beta = 1/4`; say so |
| the errors in Proposition 2 | uniform on `O` | yes |
| the `L^p` bound in Proposition 3 | independent of `i` | yes; also independent of `mu` |

# D. Claims, credits, unclear places

- Claims: part 1 is proved as stated. Part 2 is proved for the smoothed map, and for the given `f` after G7. One can say more: the bound in part 2 does not depend on the measure.
- The theorem of Ottazzi and Warhurst quoted under (B) is not used in Sections 1 to 5. Only (B) itself is.
- Credits (from memory, not looked up): Lemma 1 says that a system of finite type is recognized by its characteristic variety. This is close to known work on Tanaka prolongations and on systems of finite type (Spencer; Guillemin, Quillen, Sternberg). A sentence on this would be fair.
- `Gamma_j = f^-1 x_j f` looks like a conjugation. Write `f(z)^-1 (d/dt) f(z exp(t x_j))` at `t = 0`.
- Say that `X_j Y_m` means the derivative along the action of `F` on `O`, and that it is continuous on `O`.
- `w^_k` (rescaled) and `w_1^m` (smoothed) look too much alike.
