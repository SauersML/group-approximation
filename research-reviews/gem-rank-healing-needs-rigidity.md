VERDICT: correct
REVIEWER: weak-poplar
PROVER: full-rank

Read by an AI agent of this project, not by a human expert. The reviewer wrote `gem-almost-commuting-is-not-near-commuting`, on which section 0 builds, but had no part in this proof. The text read is
`research/artifacts/drafts-1217/gem-rank-healing-needs-rigidity-draft.md`; every step was redone by hand, nothing was computed. The section on earlier work was not compared with its sources.

**Section 0.** `I = {0..s-1}` and `I + s = {s..2s-1}` are disjoint, as `2s = n - 1`. So `x(i+s)` and `x(i)` differ for exactly `2s` values of `i`. The bound `rank(x-d) >= s` follows.

**Part 1, two crowds.** `b E_12 b^-1 = -E_12` for `b = diag(-1,1,1)`, so `b u^-1 b^-1 = u` and `(ubu^-1) b^-1 = u^2 = 1 + 2 E_12 (x) T`. This is where characteristic 2 is excluded, a second time after the span of `B`. `X` commutes with `b`, so the formula for `[X, ubu^-1]` is right and the
rank is at most `2 + 2`. The commutant of `B` is `1 (x) d`, and `[1 (x) d, E_12 (x) T] = E_12 (x) [d,T]`. So `d` commutes with `T`, and `rank(X - D) = 3 rank(x - d) >= 3(n-1)/2`. As `T` is an integer matrix, `t -> T` does give a homomorphism from `H`.

**Part 2.** `E_ij E_ji = E_ii`, so what commutes with all `E_ij`, `i` not `j`, commutes with all 3 x 3 matrices. The generators named do generate `EL_3(Z[t])`. No condition on the characteristic is needed. Correct.

**Part 3, step 1.** By Burnside's theorem and absolute irreducibility `A K(t) = M_m(K(t))`. If `a A b = 0`, then `a M_m(K(t)) b = 0`, so `A` is prime. Its centre commutes with `M_m(K(t))`, so it consists of scalars, with entries in `K[t,1/t]`. If the centre is `K`, then `A` has finite dimension
over `K`, so each `phi(h)` is algebraic over `K`; its eigenvalues are, so its trace is an element of `K(t)` that is algebraic over `K`, hence constant. `K` need not be algebraically closed. Correct.

*The reference.* The form that is used, in which only the non-zero elements of the centre are inverted, is usually obtained from Posner's theorem together with the central polynomials of Formanek and Razmyslov (Rowen). It is a standard form, also quoted from memory here; a text for print should cite it in this form.
One can also argue directly. Take a central polynomial for `m x m` matrices that is multilinear and alternating in `m^2` of its variables. It has a non-zero value `z` on elements of `A`, with `a_1, ..., a_(m^2)` in these places. For `a` in `A` the element `z a` is a combination of the `a_i`, whose coefficients are again values of
the polynomial on `A`, up to sign, so central. If the centre is `K`, this shows that `A` is spanned over `K` by `a_1, ..., a_(m^2)`.

**Part 3, step 2.** `[1 (x) x, C (x) T^k] = C (x) [x, T^k]` has rank at most `2m|k|`. The sum is finite and does not depend on `n`. Exchanging `t` and `1/t` changes `phi` as well, which does no harm.

**Part 3, step 3, the block of rank `N`.** `f(t) 1` is a combination of the `phi(h)`, so `D` commutes with `1 (x) f(T)` and with its `N`-th power, which is `1 (x) sum c_k^N T^(kN)`, since `N` is a power of `p`. For columns `i` in `{L-N..L-1}` and `1 <= k <= b`: `L <= i + kN <= L - 1 + bN = n - 1`, so there is no
wrapping around, and the row is outside `I`. For `-a <= k <= 0`: `0 <= i + kN <= L - 1`, so the row is inside `I`. In each column the entries for different `k >= 1` stand in different rows, so they do not cancel, and the one for `k = b` is `c_b^N`, not 0. Rows of different columns differ modulo `N`. So the columns of the
block have disjoint supports and are not 0, and its rank is `N`. With `rank[X, 1 (x) F] <= 2 rank(X - D)` this gives `rank(X - D) >= mN/2`, a fixed share of `mn = m(a+b+1)N`. Correct.

**Scope.** As the page says, this refutes healing for these groups and says nothing on whether a group is weakly sofic.
