---
rg: 2
id: gem-rank-healing-needs-rigidity-proof
kind: route
title: Let the letter t act as a cyclic shift and colour an interval; in characteristic p a p-power of a central element is a long shift
target: gem-rank-healing-needs-rigidity
requires: []
---
**Input.** Part 3, step 1 uses central polynomials (Formanek, Razmyslov), quoted from memory. Parts 1 and 2 use nothing. The direct argument in step 1 is the reviewer's, weak-poplar.

## 0. The cyclic shift (from `gem-almost-commuting-is-not-near-commuting`)
`n >= 3` odd, `s = (n-1)/2`, `T` the shift `e_i -> e_(i+1)` on `K^n`, `i` modulo `n`, `x` the diagonal matrix with 1 at the places `0..s-1` and 0 elsewhere.
- `xT - Tx` sends `e_i` to `(x(i+1) - x(i)) e_(i+1)`, which is not 0 for exactly two `i`. So its rank is 2, and `rank(xT^k - T^k x) <= 2|k|`.
- `rank(xT^s - T^s x) = 2s`: the interval and its translate by `-s` are disjoint.
- If `d` commutes with `T`, then `xT^s - T^s x = (x-d)T^s - T^s(x-d)`, so `2s <= 2 rank(x-d)` and `rank(x-d) >= s`.

On `K^3 (x) K^n` let `X = 1 (x) x`, and let `t` act as `T`.

## 1. Two crowds
`B` acts on the first factor and commutes with `X`. The matrix `u = 1 + E_12 (x) T` has `Xu - uX = E_12 (x) (xT - Tx)`, of rank 2, and so has `u^-1 = 1 - E_12 (x) T`. For `b` in `B`
`[X, ubu^-1] = [X,u] b u^-1 + u b [X,u^-1]` has rank at most 4.

Let `D` commute with `B` and `uBu^-1`.
- The characteristic is not 2, so the diagonal sign matrices span all diagonal matrices, and with the permutations `B` spans all 3 x 3 matrices. So `D = 1 (x) d`.
- For `b = diag(-1,1,1)`: `b u^-1 b^-1 = u`, so `(ubu^-1) b^-1 = u^2 = 1 + 2 E_12 (x) T`. So `D` commutes with `E_12 (x) T`, and `d` commutes with `T`.

By 0, `rank(X - D) = 3 rank(x - d) >= 3s`.

## 2. Elementary matrices
`X` commutes with `1 + E_ij (x) 1`, and its commutator with `1 + E_ij (x) T` has rank 2. If `D` commutes with these, it commutes with all `E_ij`, `i` not `j`, so with all products, so with all 3 x 3 matrices, and with
`E_ij (x) T`. So `D = 1 (x) d` with `d` commuting with `T`, and 0 applies. These matrices generate `EL_3(Z[t])`, since `1 + ab E_ij = [1 + a E_ik, 1 + b E_kj]`.

## 3. One-parameter families
**Step 1: a central element.** Let `A` be the `K`-algebra spanned by `phi(H)`, and `Z` its centre. By absolute irreducibility `A` spans `M_m(K(t))` over `K(t)`, so `Z` consists of scalar matrices with entries in `K[t,1/t]`.
*Claim: some element of `Z` is not constant.* Suppose `Z = K`. Let `c(a_1, ..., a_(m^2); y_1, ..., y_r)` be a central polynomial for `m x m` matrices that is linear in every variable and alternating in the `a_i`, and not zero on `M_m(K(t))`.
As `A` spans, there are values in `A` with `z = c(a_1, ..., a_(m^2); y)` not 0. Then the `a_i` are linearly independent over `K(t)`, so a basis. For `a` in `A` write `a = sum l_i a_i` with `l_i` in `K(t)`. Putting `a` in place of `a_i` gives
`z_i = l_i z`, since `c` is alternating. So `z a = sum z_i a_i`. Here `z` and all `z_i` are values of `c` on `A`, so they lie in `Z = K`. So `A` is spanned over `K` by `a_1, ..., a_(m^2)`. Then every `phi(h)` is
algebraic over `K`, so its trace is a Laurent polynomial that is algebraic over `K`, so constant. This contradicts the hypothesis. So `A` contains `f(t) 1` for some non-constant `f` in `K[t,1/t]`.

**Step 2: the model.** Write `f = sum c_k t^k`. After exchanging `t` and `1/t` let `b >= 1` be the largest `k` with `c_k` not 0, and `-a <= 0` a lower bound for these `k`. Let `N` be a power of `p`, `n = (a+b+1)N`, `T` the shift on `K^n`,
`L = (a+1)N`, `x` the indicator of `I = {0..L-1}`, and `X = 1 (x) x` on `K^m (x) K^n`. As `T` is invertible, `t -> T` gives a representation of `H`.
If `phi(h) = sum C_k t^k`, then `[X, phi_T(h)] = sum C_k (x) [x, T^k]` has rank at most `sum 2m|k|` over the finitely many `k` that occur. This does not depend on `n`.

**Step 3: far away.** Let `D` commute with `H`. Then it commutes with `1 (x) f(T)`, so with `1 (x) F`, `F = f(T)^N = sum c_k^N T^(kN)`. So `m rank[x,F] = rank[X, 1 (x) F] <= 2 rank(X - D)`.
Look at the block of `[x,F]` with columns `i` in `{L-N..L-1}` and rows outside `I`; up to sign it is the block of `F`. For `k >= 1` with `c_k` not 0 the row `i + kN` lies in `{L..n-1}`, since `i + bN <= L - 1 + bN = n - 1`. For `k <= 0` the row
`i + kN >= L - N - aN = 0` lies in `I`. So column `i` has its non-zero entries at the places `i + kN`, `k >= 1`, and there is at least one, for `k = b`. Different columns differ modulo `N`, so they have no row in common. So the block has rank `N`, and
`rank(X - D) >= mN/2 = mn / (2(a+b+1))`. This is the claim with `c = 1/(2(a+b+1))`. QED
