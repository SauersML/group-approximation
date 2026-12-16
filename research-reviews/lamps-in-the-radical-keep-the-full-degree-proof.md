VERDICT: correct
REVIEWER: ga-inclusions-ref-8
PROVER: ga-inclusions

This is a second reading. It describes the present versions, with the checksums below.

Record of the first reading. It was of `64c2403d...` (claim) and `5e57bbce...` (proof), and its verdict was "gap": the inequality in "Comparison" (Section 3 of the proof) was false with the constants as written. The section "The corrected inequality" gives the details. Undoing the announced changes gives back the old checksums of both files, so nothing else was changed.

## Files read (shasum, SHA-1)

- T9-claim.md `03bec3d42afa67ce811bb47d5e5af77481645d2f`
- T9-proof.md `8261f2b7085266605df6a9a269cfab26e68899ca`
- used: T1-claim.md `b13437ecb25bb44e369838749715efdddda39d6c`, T3-claim.md `2f7e78404be78f975edeb3ff42c6b33b6dd628bc`

## The corrected inequality

*First version.* "There is `C >= 1`, which depends on `c` and `sigma` only, with `deg(v)/C - C <= w_l(v) <= C deg(v) + C` for all `l`". The right half fails when `deg(v)` is negative. For `sigma^(-1)` with rows `(1,1,1), (1,2,2), (1,2,3)` and `c = 1`, large multiples of `e_3` force `C >= 3`, and `v = -(1,1,1)` with `l = 1` forces `C <= 3/2`. For large `c` it fails for every `sigma`.

*Present version.* `deg(v)/C - C <= w_l(v) <= C (deg(v) + cd)`. This is right. With `u = v + (c, ..., c)` and `K = w_l(c, ..., c)` we have `w_l(v) = w_l(u) - K` and `deg(u) <= w_l(u) <= M deg(u)`.
- Right half: `w_l(v) <= M deg(u) <= C (deg(v) + cd)` for `C >= M`, since `deg(u) >= 0`.
- Left half: `w_l(v) >= deg(v) + cd - K`, and this minus `deg(v)/C - C` is at least `cd/C + C - K`, since `deg(v) >= -cd`. So `C >= K` for all `l` is enough.

It was also tested on a box of vectors for several matrices `sigma^(-1)` and `c = 0, 1, 2, 3`, with `C` the largest of `1`, `M` and the numbers `K`.

*Every later use.*
- The two conclusions, `v_l(f) >= t` gives `T_(t/C - cd)`, and `f` in `T_t` gives `v_l(f) >= t/C - C`, follow from the two halves.
- "Deep as soon as one `v_l(f)` is large, and then all are": both bounds tend to infinity with `t`.
- Outside the diagonal: `v_1` or `v_2` is at least `2k`, so the entries are in `T_(2k/C - cd)`.
- `l = 3`: so `v_3(z_ij) >= (2k/C - cd)/C - C` for `i != j`. The smaller of this and `rk` bounds `v_3(z_ii - z_jj)`, and `z_ii - z_jj` is in `T`, so the comparison applies to it.
- The bound `-cd` for the degree of the other factors in the determinant, and `t_k = -cd` for small `k`, come from the definition of `T` and not from the comparison.
- The comparison is applied to elements of `T` only. Consequences 1 and 2 use the Lemma only.

So all thresholds still tend to infinity, and they depend on `k, c, r, q, sigma` only.

## What was checked, and how

By hand, and the linear part of the Lemma by machine.

**Section 1.** `sigma` maps `S` to `O`, so `sigma Gamma sigma^(-1) = SL_r(O)`, and this is the stabilizer of `sigma Gamma` in `N`. It contains `Gamma`, since `S` is contained in `O`. `w_l(e_i)` is the entry `(l, i)` of `sigma^(-1)`, so it is at least `1`. `v_l` is the smallest `w_l` over the monomials. Suslin's theorem holds for `r >= 3` over a field; it is used twice, for `Gamma` and at the end of Consequence 1 ("entries in `S`, so in `Gamma`"). The fibres are as described.

**Section 2.** The sums of exponents of `d_1`, `d_2`, `d_3` are `0`, so `n_k` is in `N`. Each `x_i` is divisible in `O` by all `y_l`, so `m` is in `yO` and `m^(2e)` is in `y^(2e) O`. For `gamma = 1 + M` with entries of `M` in `m^(2e)`, the entries of `n_k^(-1) M n_k` are in `y^(-e) y^(2e) y^(-e) O = O`. So `2e` is enough. `S/m^(2e)` is finite. Correct.

**Section 3, the Lemma.**
- `l = 1`: `z` is in `d_1 M_r(O_1) d_1^(-1)`, so `v_1(z_ij) >= a_i - a_j = 2k(j - i)`. `l = 2`: the sign is opposite, `v_2(z_ij) >= 2k(i - j)`. Left and right are correct. `d_1` and `d_2` commute, which is needed for `l = 2`.
- `l = 3`: `n_k = b u d_3`, so `z' = u^(-1) (b^(-1) z b) u` is in `d_3 M_r(O_3) d_3^(-1)`, and `v_3(z'_(i1)) >= k + (r-1)k = rk` for `i >= 2`. The first column of `u z'` is `z'_(11) (1, ..., 1)` plus terms with `v_3 >= rk`, as `u` has constant entries and first column `1`. The entry `(i, j)` of `b^(-1) z b` is `h^(a_j - a_i) z_ij`, and `v_3(h) = 0`. Terms with `j != i` are large for `v_3` by the comparison. Correct.
- "Deep" is used without a circle. The thresholds are lowered three times: after the first two steps, after the third, and after the determinant. Each new threshold depends only on the one before and on `c, r, q, sigma, d`, not on `z`.
- Determinant: every term except `lambda^r` has a deep factor, and the other factors have degree at least `-cd`. So `lambda^r = 1 + f` with `f` of high degree. `R` is a domain, so the lowest part of a power is the power of the lowest part. Roots of unity in `R` are constants.
- Characteristic dividing `r`: `lambda^r = (zeta^(p^a) + mu^(p^a))^(r')`. The part of degree `p^a delta` is `r' zeta^(p^a (r'-1))` times the lowest part of `mu^(p^a)`, which is not `0`, since `r'` is prime to `p`. So `p^a delta >= t'_k`, also for `r' = 1`. Correct.
- Small `k`: `t_k = -cd` gives `T_(t_k) = T`. Correct.

*Machine test.* For `r = d = 3`, `sigma^(-1)` as above, `q = 2, 3`, `c = 0, 1` and `k = 1, 2, 3`, I computed exactly the space of all matrices with entries in `T` of degree at most `2k + 1` such that `n_k^(-1) z n_k` has entries in `O`. (Every `z` in the Lemma whose entries have degree at most `2k + 1` lies in it. The condition `det z = 1` is not linear and was not imposed.) The smallest degree that occurs outside the diagonal is `1, 2, 3` for `k = 1, 2, 3`, for both `q` and both `c`. The smallest degree in the differences `z_ii - z_jj` is `1, 2, 3` for `c = 0` and `0, 1, 2` for `c = 1`. The entry `z_11` itself has constant terms. This agrees with the Lemma: matrices that fix `P_k` are scalar up to terms whose degree grows with `k`.

**Consequence 1.** `z = gamma'^(-1) g gamma` has entries in `D`, and `g = gamma' z gamma^(-1)` has entries in the module generated by those of `z`. So both generate `D`. `S + T_t` is an `S`-module that contains `F_q + T_t`, so it contains `D`. In the limit: a monomial of `f` that is not in `S` must occur in the part in `T_(t_k)`, so its degree is at least `t_k`; this is impossible if `t_k` is larger than all degrees in `f`. Only infinitely many `k` are needed. Correct.

**Consequence 2.** Correct, since `e_12(f - f')` has the entry `f - f'`, of lowest degree below `t_k`.

**Section 4.** `Gamma` fixes `sigma Gamma` and permutes `Gamma P_k`, so `m_k(h Gamma) = h m_k` is well defined, and `Phi_k` is a homomorphism. All points of `m_k` are in one fibre, and the sum is `0`; the same holds for `h m_k`, since `Q` permutes the fibres. The points `h' Gamma` and `h Gamma` send their configurations to the same fibre exactly if `h^(-1) h'` is in `N`; this uses that `N` is normal and contains `Gamma`. So different fibres of `X` go to different fibres, and points of one fibre are handled by `n_x`, with `n_x` not in `Gamma` for `x != x_0`. At `h P`: the point `x_0` contributes `a_(x_0)`, once and with coefficient `1`; the orbits of the other `x` miss it by Consequence 1; the balancing points `h n_x sigma Gamma` miss it by the choice of `P`, also for `x_0` itself. Correct.

**Part 1 and 2.** Correct. All groups between the two have the same degree, by Theorem 1 of `imitation-order-carries-the-sofic-radical`.

**Part 3.** A homomorphism maps the sofic radical into the sofic radical, because the image in the sofic quotient of the target is sofic. `R_(j+1)` is in `R_j`, since `Q` is residually finite, and it is normal, so `R_(j+1) x| Q` makes sense. The induction is right: `Phi_k` maps `R_(j-1) x| Q` to `R_j x| Q`, so it maps the radical `R_j` of the first to the radical `R_(j+1)` of the second. "Descending" does not mean strictly descending; the claim does not say so.

## Attempts to break it

- *Centralizer of `Gamma`.* In `W_A` a single lamp commutes with `Gamma`. In `A[X]_0` the elements `a m_k` commute with `Gamma` as well. For a fixed `g` in `Q` outside `Gamma`, `g m_k != m_k` for large `k`, as it has to be.
- *Finite quotients.* In a finite quotient the images of `Gamma` and `N` are equal, so a finite quotient of `W_A` kills all of `A[X]_0`. If `A[X]_0 x| Q` were residually finite, it would be sofic and the theorem would be false. It is not: a finite quotient makes the image of `a m_k` invariant under `N`, so it kills `a m_k - n a m_k` for `n` in `N`, and this is not `0` for `n` outside `Gamma` and large `k`.
- *Sofic quotients.* The same argument with Theorem 4.1 of Kun and Thom shows directly that `a m_k - n a m_k` is in the radical `R_1`. So `A[X]_0 x| Q` is not sofic, independently of the comparison with `W_A`.
- *Sum over a fibre.* This separates the two groups, but it is not visible on a finite piece of the table.
- *Orders of elements and divisibility in `A`.* The coefficient `1` at the points of the orbit keeps both.
- *The same fibre.* The construction needs another fibre: for a non-constant diagonal `n` with monomials in the `x_i` as entries, the orbit of `n Gamma` is infinite. The proof uses `sigma` for this reason.

No contradiction was found.

## Other changes since the first reading

The three optional changes were made: the letter `N` is used only for the group, Suslin's paper is cited, and "Meaning" says "balanced by a multiple of one other lamp". All are right. Nothing further is required.

## Prior art

No earlier form was found. Three searches (2026-12-16):
1. sofic radical iterated, subgroup of generalized wreath product with lamp configurations of fibre sum zero, augmentation submodule, fully residually embedding, nonsofic lamp group Kun Thom
2. Suslin theorem SL_r(k[x_1,...,x_d]) = E_r(k[x_1,...,x_d]) r >= 3 "On the structure of the special linear group over polynomial rings" Laurent polynomial rings
3. finite orbits of EL_r(F_q[x_1,...,x_d]) on coset space of elementary group over Laurent polynomial ring, commensurated congruence subgroup, permutation module Z[G/Gamma] discriminated by augmentation, universal theory of permutational wreath products

## Weakest point

The Lemma. Its thresholds depend on the comparison between valuations and degree, which is now correct.
