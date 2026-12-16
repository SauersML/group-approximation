VERDICT: correct
REVIEWER: ga-qi-referee-2
PROVER: ga-recognize

Reviewed: `out/route.md` (all sections) and `out/claim.md`. I tried to break the method first and then checked every line. I found no error and no gap in the proof of the theorem. One sentence in `claim.md` about a third-party paper is not supported by that paper and must change (section 8). The other changes are optional and small.

Sections 1 to 8 are about the first version of the two files (`v1/`); section 9 is about the final text. I used three small exact-arithmetic scripts, `ref2/check_algebra.py`, `ref2/check_tests.py` and `ref2/check_lemma2.py`. All their checks pass.

## 1. Consistency tests of the method

**Target G instead of H.** The term `dV^p` in (3) is absent, so (11) has right side 0. A constant `g` satisfies it. The only conclusion is that `S_k = s(T_k)` is impossible for large `k`, so `s(T_k) < T_k^(1/2) = S_k`. No contradiction, as it should be.

- *Identity, left translations.* `f_z(t,x) = b^t c^x`, `U_z = 0`, `s = 1`, `M(T) = T^(1/2)`, `kappa_k = 1`, `u = 0`. No contradiction.
- *Automorphisms.* They preserve `A`, so `U_z = 0`. The same.
- *Maps not close to affine.* `F_h(U,V,W,Y,Z) = (U, V+h(U), W+int U h', Y+int (1/2)U^2 h', Z+int (1/6)U^3 h')` with `h` Lipschitz. It pulls the coframe back to `(alpha, beta + h' alpha, gamma, delta, eps_G)` (checked exactly), so it is bilipschitz. `U_z = 0`, no contradiction.
- *A map that does not qualify.* `z -> z h(U(z))` with `h` Lipschitz into `A` is in general not a quasi-isometry: the `a`-derivative contains `h' + [a,h]`. For `h(U) = b^U` one gets `W(f(z)^-1 f(za)) = U + 1`, unbounded. It is one when `h' + [a, log h]` is bounded, for example for `h` into the centre. Then `U_z = 0` again.

**How much does the method prove for G -> G?** With `kappa` absent one may put `M = max(s(T), T^eps)` for any `eps` in `(0,1)` (replace the exponent 1/4 in (5) by `eps/2`). The argument then says: for a self-quasi-isometry of `G` and every `eps`, `s(T) <= T^eps` for arbitrarily large `T`. This is the strongest "extra" theorem the method yields, so I looked for a counterexample.

- The plane map `(t,x) -> a^L b^t c^x`, `L = (1/2) log(1+t^2+x^2)`, has `p = dx + t dL`, `q = x dL`, `r_G = 0` (checked exactly). All coefficients are bounded, and `U = L` is unbounded. So logarithmic growth is compatible with all local constraints, and the method correctly does not exclude it.
- Linearised constraints on the plane: `U = d_t X_3 + O(1) = d_x X_4 + O(1)` with `d_x X_3` and `d_t X_4` bounded. Averages of `U` over neighbouring `T x T` squares then differ by `O(1)`, so `U = O(log)`. This agrees with the bound `T^eps`. The method proves nothing false here.

**The coordinate identity G -> H.** Here `U = 0`, `V = t`, `W = x`, `Y = 0`, `Z = -(vx + uvt + (1/2)ut^2)`, and `r = -(v+t)dx - u(v+t)dt` (checked exactly). The coefficients of `r` are unbounded. If one ignored this, one would get `u = 0`, `kappa = 1` and the false statement `0 = int phi`. The line that excludes the map is the one after the definition of `p, q, r` ("the coefficients of dU, dV, p, q, r ... are bounded"), which rests on the smoothing step. It enters through `dV_k^r_k = O(1/S_k^2)` and `p_k^r_k = O(1/S_k^3)` in (9).

**Source H instead of G (identity of H).** `b^t c^x` is not a commuting plane. The tangent vector in the direction `t` is `b` plus a multiple `x` of `e`, so `r` is again unbounded. Excluded by the same line.

**Weaker equivalences.** `G` and `H` are `L^p` orbit equivalent for some `p > 1`, so an argument that needed only averaged bounds would be wrong. This one uses the uniform bound: the supremum over all `z` in `E(T,S)` and the `O(1)` in (9). It does not apply to `L^p` couplings.

**Other bracket constants.** With `[b,c] = lambda e` the right side of (11) is `lambda kappa int phi`: a contradiction for every `lambda != 0`, none for `lambda = 0`. This is right, since all `lambda != 0` give `H`. For `[b,c] = lambda d` with the brackets completed by Jacobi, the group is isomorphic to `G` (take `b - lambda a` for `b`). There the extra term has the same weight as `d`, Lemma 2 fails in these coordinates, and no contradiction arises.

**Threshold.** `r = O(1)` on a `T x TS` rectangle forces `S` to be at least of order `T^(1/2)`. This is exactly where `kappa` is of order 1. The choice `M = max(s, T^(1/2))` is the natural one.

## 2. The passage to the limit (section 5)

No product of two merely weakly convergent quantities occurs.

- `d_x' V_k = S_k d_x V` can be of size `S_k`. But `dV_k` occurs only in the 2-forms of (9), each of which is bounded or tends to 0 uniformly. The factor `dt^dx = T_k^2 S_k dt'^dx'` gives all five bounds: `T_k^2 S_k` divided by `T_k^2 S_k`, `T_k^2 S_k^2`, `T_k^2 S_k^3`, `T_k^2 S_k^3`, `T_k^2 S_k^4`.
- `d phi_k = phi_V dV_k + phi_W (p_k + u_k dV_k)`. The large part of `d phi_k` is a multiple of `dV_k`, so `d phi_k^q_k = O(1/S_k)` and `d phi_k^r_k = O(1/S_k^2)`. Test functions of `(V_k,W_k)` do remove the problem. A test function of `(t',x')` would not.
- The left sides of both laws have the form `int F(Phi_k, u_k) dV_k^dW_k`. The 2-form is bounded, `u_k - g o Phi_k -> 0` uniformly (7), and what is left is exactly (8) with `h = phi_V g + (1/2)phi_W g^2`, or `h = (1/2)phi_V g^2 + (1/3)phi_W g^3`. Both are continuous with support in `supp phi`. So (7), (8), (9) suffice for (10) and (11). The sign `n` cancels.
- (8): `Psi(boundary of K)` has positive distance from `supp phi`. So for large `k` the maps `Phi_k` and `Psi` have the same degree over each point of `supp phi`, and it is `+1` or `-1` because `Psi` is a homeomorphism.
- The identities `d q_k = -du_k^p_k`, `du_k^q_k = -dr_k - kappa_k dV_k^dW_k`, `A_1 = dY_k - q_k`, `dA_2 = -d(u_k q_k + r_k) - kappa_k dV_k^dW_k` were checked exactly on random polynomial maps, with `kappa = T/S^2`.

## 3. The scales (section 3)

- `E` is nondecreasing in both variables. (E1) gives `s(T) <= C_2 T`, so `s` is finite and locally bounded. `s` is nondecreasing because `{S : E(T,S) <= S}` shrinks as `T` grows. (E3) gives `s(T) <= max(1, eta T)` for `T >= T(eta)`, so `s(T)/T -> 0`.
- (E2): at most `S'/S + 1` steps, each changing `U` by at most `S`, total `S' + S <= 2S'`. Right. (4) follows, also at `S = s(T)`.
- (5): `m(tau) >= tau/2`, so `m - tau/4 -> infinity`, near-maxima on `[0,N]` exist and tend to infinity. `m - tau -> -infinity` gives `tau_1`. The three ranges of `tau` give the constants `e` and `e^2` as stated. Also tested on a staircase `M` with long flat pieces and steep jumps.
- (a): `R^2 T_k S_k = (R T_k)(R S_k) <= (R T_k)(e R S_k)`, so `|u_k| <= 2eR` on `|t'| <= R`, `|x'| <= R^2`; these sets exhaust the plane. For the modulus of continuity `S = e^2 theta^(1/4) S_k >= M(theta T_k)`, and the allowed `x`-step is `e^2 theta^(5/4) T_k S_k`. Below `theta = 1/T_k` the error is at most `2 e^2 T_k^(-1/4)`. This is equicontinuity on every compact set.
- The selection is what forbids shocks: a jump of `u` would mean `M(theta T_k)` comparable with `M(T_k)` for all small `theta`, against (5).

## 4. The homeomorphism (b), (c)

- Lemma 2 allows any base points and any `rho_k -> infinity`, with one constant `C`. So moving base points `z' = z_k b^t c^(x_1)` and the scale `rho_k = (T_k S_k)^(1/2)` are allowed. `S_rho(c^(x')) = c^(rho^2 x')`, so `W(h)/(T_k S_k)` is `W(F_k(c^(x_2'-x_1')))`.
- The correction `U(g_1)(V(g_2)-V(g_1))` divided by `T_k S_k` is `O((S_k/T_k)^(1/2)) -> 0`.
- The subsequence in this use of Lemma 2 may depend on `(t', x_1', x_2')`. This is harmless, since the limit `w` already exists and the bound passes to it. So `C^-2 |x_2'-x_1'| <= |w(t',x_2') - w(t',x_1')| <= C^2 |x_2'-x_1'|`: injective and proper.
- `Psi` is a continuous bijection of the plane, hence a homeomorphism.

## 5. Lemma 3: a full proof

Let `g` be continuous on `R^2` with `g_V + (g^2/2)_W = 0` in the sense of distributions.

*Balance.* Let `xi < eta` be `C^1` on `[V_1,V_2]`. Then `int_xi^eta g dW` at `V_2` minus the same at `V_1` equals `int_(V_1)^(V_2) ( [eta' g - g^2/2](V,eta) - [xi' g - g^2/2](V,xi) ) dV`. Proof: mollify. `g*rho_d` and `(g^2)*rho_d` are smooth and satisfy `(g*rho_d)_V + (1/2)((g^2)*rho_d)_W = 0` pointwise. Apply Green's formula and let `d -> 0`; the convergence is locally uniform.

*Characteristics.* Let `xi' = g(V,xi)` on `[V_1,V_2]` (Peano). With `eta = xi + eps` the integrand is `g_0(g_+ - g_0) - (1/2)(g_+^2 - g_0^2) = -(1/2)(g_+ - g_0)^2 <= 0`. Divide by `eps`, let `eps -> 0`: `g(V,xi(V))` is nonincreasing. For the strip from `xi - eps` to `xi` it is `+(1/2)(g_0 - g_-)^2 >= 0`: nondecreasing. So `g` is constant on `xi`, and `xi` is a segment of slope `m = g`.

*Extension.* Take a maximal characteristic through the point, on `(V_-,V_+)`. If `V_+` is finite, the segment has an end point `P`, `g(P) = m` by continuity, and Peano at `P` gives a characteristic through `P`. It has slope `m` by the previous step and extends the first one. Contradiction. The same for `V_-`.

*End.* Through every point passes a full line on which `g` equals its slope. Two lines of different slopes meet, which is impossible. So all slopes agree and `g` is constant. QED

The whole plane is needed: `g = W/V` is a nonconstant continuous solution on `V > 0`. The proof in the route is right; it only leaves the mollification and the extension to the reader.

## 6. Lemma 1: an independent derivation of part 3

Parts 1 and 2 are right. The four commutator formulas were checked exactly. The step that fails for the Heisenberg group (there a graded automorphism need not preserve `Rb`) is correctly based on `[a,c] != 0`.

Part 3 follows from 1 and 2 without the elements `K` and `k`. A `D_c`-Lipschitz curve is horizontal almost everywhere, so along it `W` changes by `int U dV`. Let `y` be in `A`, `sigma > 0`, `t = x/sigma`. Follow the image under `F` of the path from `y` along `a^sigma`, `b^t`, `a^-sigma`, `b^-t`:

- on the two `a`-pieces `|U| <= C sigma` and the length is at most `C sigma`, so `W` changes by at most `C^2 sigma^2` on each;
- on the first `b`-piece `U = s(sigma)` is constant and `V` changes by `v(t)`, so `W` changes by exactly `s(sigma) v_(y a^sigma)(x/sigma)`;
- on the last `b`-piece `U = 0`, so `W` does not change.

The end point is `y exp(xc + (1/2)x sigma d + (1/6)x sigma^2 e)`, which tends to `y c^x`. Hence `W(F(y c^x)) - W(F(y)) = lim s(sigma) v_(y a^sigma)(x/sigma)`, with absolute value between `C^-2|x|` and `C^2|x|` and the constant sign given in the route. This confirms part 3.

Tests: for the automorphism `a -> l a, b -> m b` the difference is `l m x`. For the shears `F_h` it is `x`. For `a -> a + nu b` it is `x`. All agree with the lemma.

## 7. The rest, line by line

- Section 1: associativity of both laws, invariance of both coframes, formula (1), the dual basis: checked exactly. (2) is right in both groups. The smoothing is right: the system for `m` is triangular, `m` is equivariant, and on a fundamental domain of `L` the data stay in a compact set.
- Lemma 2: the extra term of `H` is `r^3/r^4` after rescaling. The associated graded algebra of `H` is that of `G`, and the limit norm on the span of `a, b` is the orthonormal one. The quasi-inverse argument gives a bijection.
- (6) and section 7: `kappa = 0` forces `S_k > T_k^(1/2)`, so `S_k = s(T_k)`, and `z_k` was chosen by (6). `|u| >= 1/2` somewhere on `|t'| <= 1`, `|x'| <= 1/2`, while `u` is constant and `u(0,0) = 0`. Right.

## 8. Wordings

**Must change (`claim.md`, last paragraph).** "Its proof uses the statement that every distal system is equicontinuous (Remark 2.23), which is false." Remark 2.23 does say this and it is false. But I found no use of it: it is not cited again, and sections 4 to 7 of that paper work with the maximal equicontinuous factor because the system need not be equicontinuous. The step that fails is Lemma 5.1. It says that the action of `Gamma x Lambda` on the one-point compactification of the coupling space `X` is distal, because `inf_g d(gx, infinity) > 0`. But `Gamma` is infinite and acts properly discontinuously, so `gx` leaves every compact set and the infimum is 0. This action is also not minimal, since `infinity` is a fixed point, although section 7 says it is. Proposed text: "Its proof uses Lemma 5.1, that the action on the one-point compactification of the coupling space is distal; this is false, because orbits in the coupling space leave every compact set." I read sections 4 to 7 and the statements before them, not every line of the paper.

**Checked and right in `claim.md`.** Conjecture 19.114 and the "smallest open case" in Cornulier's survey, with the isomorphic cohomology algebras; the settlement of all other pairs of dimension at most 5; the Dehn function `n^5` for both groups in Table 1 of Llosa Isenrich, Pallier and Tessera; Theorem 1.4 of Delabie, Llosa Isenrich and Tessera, and that it contradicts the main theorem of the Das paper, which assumes only integrable measure equivalence; the removal of the result in version 2 of Kyed and Petersen (the arXiv comment says "due to a flaw in the proof"). I did not repeat the search for earlier proofs.

**Optional (`route.md`).**

1. (E3): say `T(eta) >= 1/eta`, since `E(T,S)` is defined only for `S >= 1`.
2. Section 4 (a): "`|u_k|` changes by at most" should be "`u_k` changes by at most". The proof gives this and it is what is used.
3. Section 4 (c): add "after passing to a further subsequence, which may depend on `t', x_1', x_2'`; the bound for the limit does not".
4. Lemma 3: add "(mollify `g` and `g^2` and use Green's formula)" and one sentence for the extension to a whole line, as in section 5 above.
5. Lemma 1(3): the path argument of section 6 above is shorter and can replace the proof.
6. Section 3: `f_z` is `f` on the plane followed by a left translation of `H`; say this where `p, q, r` are called pullbacks.
7. Title and id: the scales go to infinity, so "rescale" is more accurate than "blow up".

## 9. Final text

I compared the final `out/route.md` and `out/claim.md` with the first version, change by change, and read both in full again. The verdict stands: the proof of the theorem in the final text is correct. One word group is missing in the title of `claim.md` (below); it does not touch the theorem or the proof.

**Lemma 1(1).** The added reason is right: the Pansu derivative of a bilipschitz map is an injective graded endomorphism, so an automorphism; it sends `c` to a nonzero multiple of `c`, and so preserves `Rb`.

**Lemma 1(3).** Right as it stands, for `x` of either sign. On the second `a`-piece the point has source coordinate `sigma - tau`, so `|U| <= C sigma` there too. The last piece lies in `A`, so `U = 0` on its image. The end point is as stated, and `W o F` is continuous. *Disclosure:* this path argument is my own suggestion (section 6), so my check of it is not independent. The proof in the first version, by another method, was the prover's, and I checked it separately; it is also right.

**Lemma 2.** The direct proof of `D_r -> D_c` is right, for `G` and for `H`.

- `(1/r) S_r^*` of the coframe is `alpha, beta, r gamma, r^2 delta, r^3 (eps_G - (1/r) V dW)` for `H`, and the same without the last term for `G` (checked exactly).
- First inequality: `gamma`, `delta`, `eps` have integrals `O(1/r)`, `O(1/r^2)`, `O(1/r^3)`. `V` and the integral of `|dW|` are bounded, so `eps_G` has integral `O(1/r)`. The deviation from the horizontal path satisfies `dW' = gamma`, `dY' = delta + U gamma`, `dZ' = eps_G + U delta + (1/2)U^2 gamma` (checked exactly), so it is `O(1/r)`. On compact sets `D_c` is at most a constant times the coordinate distance to the power 1/4. This gives `O(r^(-1/4))`.
- Second inequality: the end points differ only in `Z`, by the integral of `(1/r) V dW`, which is `O(1/r)`; for `G` they agree. After `S_r` this is `r^4 O(1/r) = O(r^3)`. In both groups `exp(s^4 e)` is the fourfold commutator of `a^s, a^s, a^s, b^s` (checked exactly), so its length is `O(s)`. This gives `O(r^(3/4))` in `D` and `O(r^(-1/4))` in `D_r`.
- Optional: in the first inequality say that the path has length at most `D_r(g,h) + 1/r`, and that `D_r` is bounded on compact sets by the second inequality.

**Section 3, section 4 (a) and (c).** The three small changes are right.

**Lemma 3.** Right and complete. The set of points of the line through the given point at which `g` equals the slope is closed by continuity; Peano's theorem at an end point of a maximal segment extends it.

**"Idea of the proof" in `claim.md`.** Right. The two cases are `kappa > 0` (energy loss) and `kappa = 0` (then `S_k = s(T_k)` and (6) makes `u` nonconstant). (11) says `(g^2/2)_V + (g^3/3)_W = -kappa`, so the energy is indeed lost in the direction `V`.

**Must change: the title of `claim.md`.** "quasi-isometric nilpotent Lie groups of dimension at most five are isomorphic" is false without "simply connected": the line and the product of the line with a circle are quasi-isometric. The corollary in the text is stated correctly.

**Literature in `claim.md`.** The sentence about the paper of Das now names Lemma 5.1 and is right. The sentences about Kyed and Petersen and about lattices in `l_{5,3}` and `l_{5,5}` are right. Section 5 of Kivioja, Le Donne and Nicolussi Golo does say that this pair is the only one left open, among simply connected solvable Lie groups of polynomial growth in dimension 5. I did not repeat the search for earlier proofs.
