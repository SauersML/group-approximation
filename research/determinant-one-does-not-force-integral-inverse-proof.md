---
rg: 2
id: determinant-one-does-not-force-integral-inverse-proof
kind: route
title: The matrix [p, Y; -X, (1-XY)/p] is a product of shears and diag(p, 1/p), and its inverse is integral only if YX = 1 mod p
target: determinant-one-does-not-force-integral-inverse
requires:
  - direct-finiteness-fails-in-every-positive-char
---
Complete proof. Matrices act on columns from the left, so images and quotients are right modules over the group ring. The Fuglede--Kadison determinant is multiplicative on invertible matrices over the group von Neumann algebra (Lück, *L^2-Invariants*, Theorem 3.14), and a block triangular matrix with identity blocks on the diagonal has determinant `1`.

**Item 1.** Let `q` be any integer `>= 2` and let `X, Y` in `M_d(Z[G])` satisfy `XY = 1 mod q`. Put `C = (1 - XY)/q` and `A = [ q , Y ; -X , C ]`. Both are integral. Multiplying out,

    A = [ 1 , 0 ; -X/q , 1 ] · [ q , 0 ; 0 , 1/q ] · [ 1 , Y/q ; 0 , 1 ],

because the lower right block of the product is `-XY/q + 1/q = C`. The middle factor has determinant `q^d q^(-d) = 1`. So `det A = 1`. The inverse is

    A^(-1) = [ 1 , -Y/q ; 0 , 1 ] · [ 1/q , 0 ; 0 , q ] · [ 1 , 0 ; X/q , 1 ] = [ (1 - YX)/q , -Y ; X , q ].

All its entries lie in `Z[1/q][G]`, and they are integral if and only if `YX = 1 mod q`. An inverse, also a one-sided one, over `Z[G]` would be this matrix. For `q = p` this is item 1.

**The quotient.** Let `q = p` and write `F = F_p[G]^d` and `e = YX mod p`, so `e^2 = e`. Send `(a, b)` in `Z[G]^d + Z[G]^d` to the class of `a` in `F/YF`. The image of `A` goes to `0`, since the upper entry of `A(u, v)` is `pu + Yv`. Conversely, if `a = pu + Yv`, then `(a, b) - A(u, v) = (0, b')`, and `(0, b') = A(-Y b', p b')`, because `XY + Cp = 1`. So the quotient of `Z[G]^(2d)` by the image of `A` is `F/YF`. Now `YF = eF`, because `Y = YXY` and `e = YX` over `F_p`. So the quotient is `N = (1 - e)F`. Multiplication by `X` is an isomorphism `eF -> F` with inverse `Y`, hence `F = eF + (1 - e)F` is isomorphic to `F + N`.

**Item 2.** If `F_p[G]` is not stably finite, there are `x, y` in some `M_d(F_p[G])` with `xy = 1` and `yx != 1`. Let `X, Y` be integral lifts. By item 1 the matrix `A` is invertible over `Z[1/p][G]`, which lies in `l^1(G)`, has determinant `1`, and is not invertible over `Z[G]`.

**Item 3.** By `direct-finiteness-fails-in-every-positive-char` there are a group `G_p` as stated and `a, b` in `F_p[G_p]` with `ab = 1` and `ba != 1`. Use item 1 with `d = 1`.

**Item 4.** Let `G = G_p`, with `a, b` as in item 3. If `p` is odd, let `E` be the symmetry group of a square, `m = 4`, and let `rho : E -> GL_2(Z)` be its action on the square by signed permutation matrices. If `p = 2`, let `E` be the symmetric group on three letters, `m = 3`, and let `rho : E -> GL_2(Z)` be its action on the integer vectors of length 3 with sum `0`, in a basis. In both cases `rho` is absolutely irreducible, `m = |E|/2`, and `p` does not divide `m`.

*A matrix that is `1` modulo `m`.* Choose `k` with `q = p^k = 1 mod m`. Let `X_0, Y_0` be integral lifts of `a, b` and `X_0 Y_0 = 1 - pC_0`. With `Y_1 = Y_0 (1 + pC_0 + ... + (pC_0)^(k-1))` one gets `X_0 Y_1 = 1 - (pC_0)^k = 1 mod q`. Choose an integer `c` with `c = 1 mod q` and `c = 0 mod m`, and put `X = cX_0`, `Y = cY_1`. Then `XY = 1 mod q`, and `XY = 0 mod m`. Form `C` and `A` as in item 1 with this `q`. From `qC = 1 - XY` and `q = 1 mod m` we get `C = 1 mod m`. So `A = 1 + mM` with `M` in `M_2(Z[G])`. Modulo `p`, `YX` is `ba != 1`. So `A` is not invertible over `Z[G]`, and `det A = 1`.

*From a matrix to one element.* For a `2 x 2` matrix `T` over `Q[G]` put

    phi(T) = (1/m) sum_(s in E) tr(rho(s)^(-1) T) s    in Q[G x E].

For `G = 1` this is the usual isomorphism from `M_2(Q)` onto the block of `Q[E]` that belongs to `rho`, inverse to `rho` (orthogonality relations). In general it is its `Q[G]`-linear extension, and `Q[G]` commutes with `E`. So `phi` is multiplicative, `rho(phi(T)) = T`, and `z = phi(1)` is a central idempotent with `rho(1 - z) = 0`. The coefficient of `phi(T)` at `1` in `E` is `tr(T)/m`. Put

    f = (1 - z) + phi(A) = 1 + m phi(M).

- `f` has integer coefficients, by the second form, because `rho` has integer entries.
- `f` has the inverse `(1 - z) + phi(A^(-1))`, which has finite support. So `f` is invertible in `l^1`.
- Choose an invertible real `2 x 2` matrix `S` such that `S rho S^(-1)` is orthogonal, and put `psi(T) = phi(S^(-1) T S)`. This is the same map for the orthogonal representation, so it respects `*` and extends to an isomorphism of von Neumann algebras from `M_2(N(G))` onto `z N(G x E)`. The trace of `psi(T)` is `1/m` times the trace of `T`. With `B = S A S^(-1)` we have `f = (1 - z) + psi(B)`, hence `f* f = (1 - z) + psi(B* B)` and `log det f = (1/m) log det B = (1/m) log det A = 0`.
- If `h f = 1` with `h` in `Z[G x E]`, apply `rho`, which maps `Z[G x E]` to `M_2(Z[G])` and `f` to `A`. Then `rho(h) A = 1`, and `A` would have an integral inverse. It has none.

`G x E` is hyperbolic, because it contains the hyperbolic group `G` with finite index. ∎

Checked also by exact computation: the matrix identities of item 1, with `X` and `Y` as non-commuting letters, and for both groups `E` that `phi` is multiplicative, inverse to `rho`, and has the stated coefficients on matrix units.
