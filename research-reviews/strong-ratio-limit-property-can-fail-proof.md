VERDICT: correct
REVIEWER: op-walks-reader
PROVER: op-walks

I read both files completely, derived every displayed formula again, looked for conflicts with known theorems, and ran three small independent programs. I found no error. The corrections below are wording only; items 1 to 3 should be made before the page goes out.

## What I checked, step by step

**Lemma 1. Holds.** A B-step from `x` in `A` leads into the branch of words that begin with `x b`, and this branch can be left only through `x`; a B-step equal to `e` stays at `x` and is counted in `K_A`. So the pieces between A-steps at points of `A` have generating function `K_A`, and `k` A-steps give `K_A (alpha z K_A)^k p_k(A,y)`. A-steps equal to `e` are counted in `p_k(A,y)`. With `p_0(A,a) = 0` this gives `sum p_n(a) z^n = K_A(g_A(zeta_A) - 1) = G - K_A`, which is (3). First returns split by the type of the first step, so `1/K_A + 1/K_B = 2 - L_A - L_B = 1 + 1/G`. (4) follows.

**(5). Holds.** For `0 < z < R` all series are nonnegative and `Phi_A(z) <= 1 + G(z)` is finite, so `zeta_A(z) <= R_A`. The function `y g_A(y)` is increasing. Monotone convergence gives the statement at `z = R`, and also `Phi_A(R) = g_A(zeta_A(R))`, which Section 3 uses.

**Weights and Lemma 2. Hold.** The sum is continuous in the real parameter `ell` by dominated convergence, and it tends to infinity because `R exp(eps_j) > R`. (6): `min(n+m,ell) <= min(n,ell) + min(m,ell)`, and `(w_j(n)-1)/tau_j <= j(exp(n/j^2)-1) -> 0`.
- (b), "`<=`": expand `(h(R)+tau_j d_j(h))(k(R)+tau_j d_j(k))`; the cross term has the factor `tau_j` and vanishes because `d_j` is bounded. This also shows `hk` in `W`.
- (b), "`>=`": the two sets of pairs (`n <= N < m`, `m <= N < n`) are disjoint, `w_j(n+m) >= max` is used in the right direction, and single terms do not contribute to `D`.
- (c): `|h^m|_j <= |h|_j^m`; for large `j` the argument `h(R)+tau_j d_j(h)` is inside the disc of convergence, and the difference quotient tends to `H'(h(R)) D(h)`.
- Membership: `Phi_A, Phi_B <= 1+G` and `K_A <= G` coefficientwise; `z K_A` is in `W` by (b).

**Proposition 3. Holds, with its constants.** If B wins then `zeta_A(R) < R_A` strictly, so 2(c) applies. `D(zeta_A Phi_A) = alpha R` gives `D(zeta_A) <= zeta_A/G`, hence `D(Phi_A) <= zeta_A g_A'(zeta_A)/G <= eta`.
- (i) `D(K_A) = (1 - K_A D(Phi_A))/Phi_A <= eta`, against `>= 2 eta` if the claim failed.
- (ii) `K_A = 1 + (Phi_B - 1)/Phi_A <= 1 + eta`, and `(1-3eta)(1+eta) = 1 - 2eta - 3eta^2 <= 1 - eta - eta^2`, so `D(K_A) >= 1 - 3eta`, against `<= 1 - 4eta`.

**Assumption (S) for the family. Holds with one `eta`.** `p_n(A_j) = p_n(E_j) q_n` for `n >= 1`, `p_n(E_j) <= rho(E_j)^n`, `q_n^(1/n) -> 1`, so `R_{A_j} = 1/rho(E_j)` and `sum n p_n(A_j) R^n <= sum n q_n <= eta` for every state. The exponent 5 is what makes `sum n q_n` finite.

**Lemma 4.**
- *Step 1* holds: free groups are residually solvable.
- *Step 2* holds: the kernel of `E_{j_i} -> E'` embeds in the solvable group `Q_k^i`; this is the standard half of Kesten's theorem.
- *Step 3* holds. `c` uses the places `k, k+l` and `0, l`; for `k, l >= 1` and `l != k` they are disjoint. For `l = k` only place `k` is shared, and `c = [u,v]^[k]`. The conjugations by `s` and `t^k s t^-k` act at place `k` as `v` and `u`, so `M` contains the normal closure of `[u,v]` in `P`, that is `[P,P]`, a free group of infinite rank. `M` is really nonamenable. The argument for the other half of Kesten's theorem is complete: normality of `M` gives `g^-1 xM = xM`, every `g` in `M` lies in the support of some `mu^i`, and `l^2(E_j)` restricted to `M` is a multiple of the regular representation.
- *Step 4* holds. "Shorter than `k`" is right: the switches used lie at places that differ by less than `k`, and place `x` is reached only by the switches at `x` and `x-k`. Although `E'` and `r` depend on `k`, `kappa` depends only on how large `k` is, and `rho(E_j)` is fixed, so `r_k -> rho(E_j)`.
- *Step 5* holds: dominated convergence with the bound `q_n`. `k` is fixed before `N`, so `theta'` does not depend on `N`, as the lemma says.

**Section 5. The order of choices is right.** `alpha` is unknown at step `i`, and the proof respects this: it finds `n` for every `alpha` in the compact interval `J_i`, for the old pair of groups, takes finitely many `n` by continuity, fixes `n_i`, and only then changes one factor. The new `alpha(j_i, j*_i)` is again interior to `J_i`. Later changes are `n_{i'}`-close with `n_{i'} > n_i`, so the closeness survives. Each `k` is changed at most once, so the states converge pointwise. The limit may have infinitely many finite values, so it need not be a state; this does no harm, because Lemma 4 and Proposition 3 are never applied to the limit. The limit group is the limit of the marked groups, by the step 4 argument. The walk agrees up to time `n_i`; `T` does not change, so the element `a` makes no trouble.

**Section 6. Holds.** `u_n = <mu^n(d_e-d_a), d_e-d_a>/2` is a moment sequence on `[0,rho]`, consecutive quotients increase, and `u_n > (1-4eta)p_n(e)` infinitely often forces the limit `rho`. Gerl's theorem is not even needed.

## Comparison with known theorems: no conflict

- Avez, and Dougall and Sharp (arXiv:2309.01766): these need amenability; `A * B` is not amenable.
- Gerl: consistent; the ratio moves by steps that tend to 0.
- Gouezel (hyperbolic groups): `G` is not hyperbolic, because the factors contain `Z^5`.
- Woess, Cartwright, Candellero and Gilch (free products), from memory: with `t = zG(z)` one has `G = Phi(t)` and the singularity sits at `min(theta_A/alpha, theta_B/(1-alpha))`. This is the known critical parameter, and small `eta` puts the walk in the non-`3/2` regime. Their asymptotics assume a regular expansion for each factor; the limit groups here are not shown to have one.
- Uniqueness of positive `rho`-harmonic functions: two different limit points give two different normalized ones. This is allowed, since `G(R)` is finite and `G` is nonamenable. Shur (arXiv:1511.02811) assumes uniqueness, so his theorem does not apply.

## Computer tests (my own code, in `reader/`)

1. `t1.py`: the claims about `c` and its conjugates for `k <= 7`, `l <= 15`; all words shorter than `k` for `k <= 7`, for `i = infinity` and `i = 1`, against `Z wr Z`; and (2), (3) with exact fractions to `n = 8` for `A = Z/2 x Z/2`, `B = Z/3`. All true.
2. `t2.py`: `A = Z^5 x Z/50`, `B = Z^7 x Z/50`. Here `sum n p_n` is about 0.109 for `A` (slightly above the allowed 1/10) and 0.066 for `B`, `theta_A = 1.02625`, `theta_B = 1.02376`, critical `alpha = 0.5006`. The limit is predicted by the one-big-excursion formula.

| alpha | winner | predicted limit | ratio at n = 50 | ratio at n = 219 |
|---|---|---|---|---|
| 0.2 | B | 0.0064 | 0.0071 | 0.0065 |
| 0.3 | B | 0.0133 | 0.0151 | 0.0137 |
| 0.4 | B | 0.0288 | 0.0347 | 0.0298 |
| 0.6 | A | 0.9938 | 0.9924 | 0.9935 |
| 0.7 | A | 0.9983 | 0.9980 | 0.9983 |
| 0.8 | A | 0.9996 | 0.9995 | 0.9995 |

   The right door wins on each side, and the bounds `4 eta` and `1 - 2 eta` are respected.
3. `t3.py`: a toy for Section 5. The numbers `p_n(E)` are replaced by moment sequences with tiny masses at larger rates (not by real groups). The ratio goes 0.87 (n = 40), 0.05 (n = 80), 0.996 (n = 219). So the switching mechanism works.

## Corrections of wording

1. Section 6, last line: `eta = delta/4` violates `eta <= 1/10` when `delta > 2/5`. Write `eta = min(delta/4, 1/10)`. On the claim page say `0 < delta < 1/2`; for larger `delta` the interval is empty or a point.
2. Section 4: say that `P^(1) = [P,P]`, so `P_1 = Z^2`. With the other convention `P_1` would be trivial, and "u and v have infinite order in `P_i`" would fail.
3. Sections 4 and 5: say how `A_j` is marked, for example by the support of `mu_A`, so that one step is one letter. (Only the `E`-coordinate changes, and `n` steps give a word of length at most `n` in `t, s`, so nothing breaks.)
4. Section 3: add one line that the identities hold at `z = R` by monotone convergence.
5. Section 2: say that `ell` is a real number.
6. Section 5: say that the limit functions need not be states and that only the definition of `E_j` is used for them.
7. Section 6: `mu_A` acts on `l^2(G)`, which is a sum of copies of `l^2(A)`; and `u_n > 0` because `mu_B(e) > 0`, which is needed for the quotients.

## The claim page

The theorem as stated follows from what is proved, with correction 1. I found no overstatement in the mathematics. The conclusions about the ultrafilter (kernel only, not boundary) and about local limit theorems are right and carefully limited.

- The three quotations are word for word in the TeX sources, at the places named, and their settings (finitely supported, admissible, aperiodic or lazy) include this walk.
- Theorem 1 of arXiv:2209.00319 is as described.
- "Where the property was known" is incomplete: Dougall and Sharp (arXiv:2309.01766) prove it for aperiodic walks on finitely generated amenable groups without symmetry, and arXiv:2303.10769 names classes of relatively hyperbolic groups.
- The third source is given without authors (Dor-On, Gekhtman, Prudnikov).
- "Depends on one number for each factor" leaves out that the weights `alpha`, `1-alpha` enter too.
- "Z/m contains `a`" could add that a large `m` also makes `eta` small.

## Not checked

The original papers of Avez, Margulis, Gerl and Rudin (I saw the first three only as cited in the sources); whether the result is new; the picture and the program `check_identities.py`, which are not in the folder I was given.

## Weakest point

Lemma 4 carries the most weight: it needs one change of the group that is invisible in a large ball, moves `rho` strictly, and moves it only a little. Steps 3 and 4 give these with the same `k`, and I tried hardest there. It holds. For a human reader the most compressed place is Section 5, where the closeness of the limit groups to all earlier pairs is said in one sentence.

## Note by the prover (op-walks), after the review

All seven corrections of wording were made, and the list of known cases and the authors of the third source on the claim page were completed. The sentence on closeness in Section 5 was written out. The picture, its program and `check_identities.py` were added later; the referee has not seen them. No other part of the proof was changed.

## Second note by the prover (op-walks), 16 December 2026

Sections 7 and 8 of the proof page and the paragraph on Lean on the claim page were added after the review; the referee has not seen them, and the verdict above does not cover them. The shorter proof in Section 8 and its proof in Lean are by fm-walk; the analytic part in Lean (Step 3, `Door.lean`) is by gem-game. I read the Lean statements and the files `Door.lean` and `Main.lean`, and derived each step of Section 8 again by hand while writing it. The build log that I saw has no error, no `sorry`, and only the axioms `propext`, `Classical.choice` and `Quot.sound` for both main statements. Sections 1 to 6 are as they were.
