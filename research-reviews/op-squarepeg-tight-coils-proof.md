VERDICT: correct
REVIEWER: op-squarepeg-rev8
PROVER: op-squarepeg

I rederived every step by hand and ran one small numerical script (`rev8/check.py`). No gap found. The literature paragraph and the sentence on
Liouville regular curves (it depends on another file) were not checked.

**Step 1.** With `r_k` the values of the linear map, `s = (r_0+r_2)/4`, `x = (r_0-r_2)/4`, `y = (r_1/2 - s - x cos tau)/sin tau`; the inverse has norm at most
`K = 1.7/sin tau`. With `v = zeta conj(c_k)`: `|q_k| <= (4/3)|v|^2`, `|grad q_k| <= (8/3)|v|`, `|grad arg(1+v)| <= 4/3`. So the map sends the ball of radius
`2K delta` strictly inside itself once `(16/3) K^2 delta < 1`, and has Lipschitz constant `K delta (4/3 + 16K/3)`. All constants depend on `tau` only, not on `n_1, n_3`; this matters,
since `n_1, n_3` are chosen after `delta`. The same estimate with `delta'` gives the pointwise bound. `|zeta'| <= 4K delta`, so `u_k' >= 1/2`, also for `k = 3`.
Sheets: `arg(1+zeta/c_k)` is at most `arcsin(1/4) < 0.26`, so `u_k` is a true lift of `arg z_k`, lies in the window of (1), and `z_k = z(u_k)` for `k = 0, 1, 2`. As (1) is assumed
for every `psi >= psi_1`, the family exists for all these `psi`.

**Step 2.** The identity is right (`sum (-1)^k = 0`, `sum (-1)^k c_k = 0`, `|c_k| = 1`), and so is `Phi' = E u_3'`. Numerically: residual below 4e-10 on three random families, and
`Phi' = 1.577024e-5 = E u_3'` for `g = 1/theta`. Second check: `|z_0|^2 + |z_2|^2 = |z_1|^2 + |z_3|^2`, so `E = g(u_0) - g(u_1) + g(u_2) - g(u_3)`. For `1/theta` this and (3)
give leading-order sign changes of `Phi` near `psi = o_1 o_3/kappa` and of `E` near `2 o_1 o_3/kappa`, consistent with each other.

**Step 3.** `o_2 - o_3 = o_1 + 2 pi - 2 tau`. The lengths are `o_1 + o(1)` and `o_1 + kappa + o(1)`, the signs are as stated, `Phi = g(psi)(kappa + o(1))`. Uses `kappa > 0`, i.e. `tau < pi`.

**Step 4.** Order of choices `delta, n_1, epsilon, X, B, (psi*, t*), n_3`: not circular. `S` is finite, `epsilon`-Lipschitz and unbounded, so `B` exists; for large `psi` the difference is
below `delta/4`, so the supremum is a maximum over a compact set. `t* >= 8(L+20) > pi + tau`, so `n_3 >= 0` exists. Condition (1) holds for all `psi >= psi_1`, because `S` is a supremum over
all `psi >= X`; `4 pi + 1 < 20` and `2 pi epsilon < delta`. The first interval lies within `L + 1/4` of `psi_1`; the second within `L + 4 pi + 1/4 < L + 12.9` of `psi_1 + t*`.
`e^{-x} <= 1 - 6x/7` holds for `x <= 2/7`, and `7 delta/16 <= 7/32`. The coefficient of `delta L` is `1/16 - 3/8 = -5/16`, and `5*27/16 = 8.4375 > 2 pi + 2 = 8.2832`: true, with little room.

**Step 5.** Constant sign of `E` makes `Phi` strictly monotone; negative, then positive, then limit `0` is impossible in either direction. At a zero of `E` the corners are `m + c_k d`, `d != 0`, with
`c_k` distinct, so there are four distinct points and four distinct parameters, all `>= psi_1 - 1 >= Theta`. The angle is exactly `tau`, any `tau` in `(0, pi)`.

**Hypotheses.** `g -> 0`: `S -> oo` and `Phi -> 0`. `g'/g -> 0`: choice of `X`, attainment, Step 3. Hypothesis 2: only the upper bound in condition (1), as the proof says, and injectivity of the arm.

**Test functions.**
- `e^{-c theta}`: here `zeta` is constant and `E = -c Phi`, `Phi = Phi_0 e^{-c psi}`. For small `c` Steps 1, 2 and 4 still work, but Step 3 fails: `Phi` keeps its sign for ever. So the proof
  breaks exactly where `g'/g -> 0` is needed. Numerically (`c = 0.01`) `Phi < 0 < E` throughout in the five of six cases where the solver converged; it did not converge in the sixth.
- `1/theta` and `(1 + theta^{-1/2} sin theta)/theta` (not monotone; satisfies 1 and 2 for large `theta`): three values of `tau`, two choices of `(n_1, n_3)` each. `Phi` goes from negative to
  positive, `Phi/g` approaches `kappa`, `E` changes sign, and the four points at the zero form a rectangle on the arm with the right angle to about 1e-13.
- `e^{-sqrt(theta)}`: the same in two of six cases. In the other four `Phi` was still negative at the end of the tested range (`psi` about 47000), where the leading-order estimate
  `sqrt(psi) = o_1 o_3/(2 kappa)` puts the change close to or beyond that end. No conflict with the claim.
These runs used moderate `(n_1, n_3)`, not the very large ones of Step 4, so they illustrate the mechanism and do not test the constants.

**Jordan curve sentence.** Follows: the arm is injective by hypothesis 2, the rectangle for `Theta` lies in `|z| <= sup_{s >= Theta} sqrt(g(s)) -> 0`, and each rectangle has positive size, so there are
infinitely many in each neighbourhood of `0`.

**Weakest point.** The global `C^1` branch in Step 1 is stated briefly, see wording 1. It is routine, not a gap.

**Wording (all optional).**
1. Step 1: say that the fixed point lies in the interior of the ball, so the local implicit-function branch coincides with it for nearby `psi`.
2. Step 1: "(1) holds at a single `psi` with `delta'`" should say that only the second half of (1) is meant.
3. Step 1: say explicitly that `delta_0` and `C` do not depend on `n_1, n_3`.
4. Add the one-line argument for the Jordan curve sentence; the proof file does not give it.
5. The formula `E = g(u_0) - g(u_1) + g(u_2) - g(u_3)` could be added as a remark.

Edited wording checked: correct. I reread the whole edited file. Step 1 (constants independent of `n_1, n_3`; ball mapped into its interior, so the implicit-function branch is the solution; "second half of (1)"), the matching phrase in Step 3 and the new paragraph on Jordan curves are right and settle wordings 1-4. The rest of the argument reads as before; the verdict stands.
