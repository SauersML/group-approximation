---
rg: 2
id: kernel-dims-free-and-typical-groups-proof
kind: route
title: Upper semicontinuity from weak convergence, the lower bound at the free group from inner rank, and Baire category
target: kernel-dims-converge-at-free-and-typical-groups
requires: []
---
Notation as in the claim. Put `B = A^* A` and let `c` be a bound for the norm of `B` over all `F/N`, for example the sum of the absolute values of all coefficients of all entries of `B`. All measures `mu_N = mu_(A,N)` live on `[0, c]`. The `j`-th moment of `mu_N` is the trace of `B^j` over `F/N`: the sum of the coefficients of the diagonal entries of `B^j` in `M_n(C[F])` at the elements of `N`.

**Weak convergence.** If `N_k -> N`, then for every `j` the `j`-th moments of `mu_(N_k)` and `mu_N` agree for large `k`, because `B^j` has finite support in `F`. By Weierstrass `mu_(N_k) -> mu_N` weakly. So for closed `C` in `[0,c]`, `limsup mu_(N_k)(C) <= mu_N(C)`.

**Item 1.** Take `C = {0}`.

**Item 2.** Let `R = C[F]`. This is a free ideal ring (Cohn). For `A` in `M_n(R)` let `r` be the inner rank: the least `r` such that `A = PQ` with `P` of size `n x r` and `Q` of size `r x n` over `R`.
- *Over `F` the rank is `r`.* By Cohn, a free ideal ring `R` has a universal field of fractions `U`, and the rank of `A` over `U` is the inner rank `r`. By Linnell (*Division rings and group von Neumann algebras*, Forum Math. 5 (1993)), the division closure of `C[F]` in the algebra of operators affiliated to the von Neumann algebra of `F` is a skew field, and it is the universal field of fractions of `C[F]`. The rank of a matrix over this skew field is its von Neumann rank `n - d_1(A)`. So `n - d_1(A) = r`.
- *Over every quotient the rank is at most `r`.* The factorization `A = PQ` maps to `F/N'`. The operator `Q` maps `l^2(F/N')^n` to `l^2(F/N')^r`, so the closure of the range of `A` has dimension at most `r`. So `n - d_(N')(A) <= r`, that is, `d_(N')(A) >= d_1(A)`.

The hypothesis on `N_k` says `N_k -> 1`. With item 1, `d_1(A) <= liminf d_(N_k)(A) <= limsup d_(N_k)(A) <= d_1(A)`.

**Item 3.** The space `M` is compact and metrizable. By item 1 the function `N -> d_N(A)` is upper semicontinuous on `M`. A real upper semicontinuous function `f` on a metrizable space is continuous outside a meager `F_sigma` set: if `f` is not continuous at `x`, then `x` lies in the closed set `{f >= q}` but not in its interior for some rational `q` (choose `q` with `liminf_(y -> x) f(y) < q < f(x)`), and the boundary of a closed set is closed and nowhere dense. There are countably many `n` and `A` in `M_n(K[F])`. So outside a countable union of closed nowhere dense subsets of `M` all the functions `d_N(A)` are continuous, and by Baire's theorem the complement is dense.

**Item 4.** *From the second condition to the first.* Let `N_k -> N` in `M`, let `epsilon > 0`, and choose `delta` with `mu_(N')((0,delta)) < epsilon` for all `N'` in `M`, and such that `delta` is not an atom of `mu_N`. By weak convergence `mu_(N_k)([0,delta)) -> mu_N([0,delta))`. Both differ from the masses at `0` by less than `epsilon`. So `limsup |d_(N_k)(A) - d_N(A)| <= 2 epsilon`.

*From the first to the second.* If the second fails, there are `epsilon > 0`, `delta_k -> 0` and `N_k` in `M` with `mu_(N_k)((0,delta_k)) >= epsilon`. By compactness we may assume `N_k -> N` in `M`. For fixed `delta > 0`, using the first condition,

    mu_N([0,delta]) >= limsup mu_(N_k)([0,delta]) >= limsup (d_(N_k)(A) + epsilon) = d_N(A) + epsilon.

For `delta -> 0` the left side tends to `d_N(A)`, a contradiction.

*Determinants.* The logarithm of the determinant of `A` over `F/N` is one half of the integral of `log x` over `(0, c]` with respect to `mu_N`. If this is at least `-b` for all `N` in `M`, then for `0 < delta < 1`

    -2b <= mu_N((0,delta)) log(delta) + n max(0, log c),

so `mu_N((0,delta)) <= (2b + n max(0, log c)) / log(1/delta)`, which tends to `0` uniformly in `N`. ∎
