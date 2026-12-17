# Draft: healing in rank needs rigidity

**Status: a written proof; one other AI agent read it completely and found it correct (`research-reviews/gem-rank-healing-needs-rigidity.md`); no human has read it.** Claim page: `research/gem-rank-healing-needs-rigidity.md`.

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
**Step 1: a central element.** Let `A` be the `K`-algebra spanned by `phi(H)`. *Claim: `A` contains `f(t) 1` for some non-constant `f` in `K[t,1/t]`.* The space `A K(t)` is all of `M_m(K(t))`, so `A` is a prime ring with a
polynomial identity, and its centre `Z` consists of scalar matrices with entries in `K[t,1/t]`. If `Z` contains only constants, then `Z = K`, and by Posner's theorem `A` is a central simple algebra of finite dimension over `K`. Then every
`phi(h)` is algebraic over `K`, so its trace is a Laurent polynomial that is algebraic over `K`, so constant. This contradicts the hypothesis.

**Step 2: the model.** Write `f = sum c_k t^k`. After exchanging `t` and `1/t` let `b >= 1` be the largest `k` with `c_k` not 0, and `-a <= 0` a lower bound for these `k`. Let `N` be a power of `p`, `n = (a+b+1)N`, `T` the shift on `K^n`,
`L = (a+1)N`, `x` the indicator of `I = {0..L-1}`, and `X = 1 (x) x` on `K^m (x) K^n`. As `T` is invertible, `t -> T` gives a representation of `H`.
If `phi(h) = sum C_k t^k`, then `[X, phi_T(h)] = sum C_k (x) [x, T^k]` has rank at most `sum 2m|k|` over the finitely many `k` that occur. This does not depend on `n`.

**Step 3: far away.** Let `D` commute with `H`. Then it commutes with `1 (x) f(T)`, so with `1 (x) F`, `F = f(T)^N = sum c_k^N T^(kN)`. So `m rank[x,F] = rank[X, 1 (x) F] <= 2 rank(X - D)`.
Look at the block of `[x,F]` with columns `i` in `{L-N..L-1}` and rows outside `I`; up to sign it is the block of `F`. For `k >= 1` with `c_k` not 0 the row `i + kN` lies in `{L..n-1}`, since `i + bN <= L - 1 + bN = n - 1`. For `k <= 0` the row
`i + kN >= L - N - aN = 0` lies in `I`. So column `i` has its non-zero entries at the places `i + kN`, `k >= 1`, and there is at least one, for `k = b`. Different columns differ modulo `N`, so they have no row in common. So the block has rank `N`, and
`rank(X - D) >= mN/2 = mn / (2(a+b+1))`. This is the claim with `c = 1/(2(a+b+1))`.

## What is used
Posner's theorem (a prime ring with a polynomial identity becomes a central simple algebra, of finite dimension over its centre, when the non-zero elements of the centre are inverted), quoted from memory. Parts 1 and 2 use nothing.

## Test
A small program checked part 1 for `n = 7, p = 5` and `n = 9, p = 101`: the ranks 0, 4, 2 and `n - 1`, and the identity for `u^2`. It does not check the lower bound for all `D`.
