---
rg: 2
id: wreath-determinant-bound-forces-stable-finiteness-proof
kind: route
title: A rational projection of trace d + theta that factors mod p through d columns, lifted to an integral matrix (OpenAI's construction, any two primes)
target: wreath-determinant-bound-forces-stable-finiteness
requires: []
artifacts:
  - https://github.com/openai/math/tree/main/preprints/A-Counterexample-to-the-Group-Ring-Determinant-Conjecture-September-23-2026
---
Complete proof, following OpenAI, *A Counterexample to the Group-Ring Determinant Conjecture*, 23 September 2026,
Sections 2 to 5, where `p = 2` and `l = 3`. Step 0 and its use in Step 5 replace their Lemmas 4.1 and 4.2.

**Conventions.** `tau` is the sum over the diagonal of the coefficients at `1`, so `tau(I_n) = n`. The involution `*`
transposes and sends `g` to `g^-1`. For an operator `T` with bounded inverse, `log det(T) = (1/2) tau(log(T* T))`. The
determinants of `T` and `T*` agree, so left and right multiplication give the same values. On invertible elements of
`M_n(N(G))` the determinant is multiplicative (Fuglede–Kadison 1952; Lück, *L^2-Invariants*, Theorem 3.14).

**Step 0. Unipotent matrices.** Let `E_t` be the block matrix with identity diagonal blocks and `tN` as its only other
block. Then `E_s E_t = E_(s+t)`, and `E_2` is conjugate to `E_1` by a block diagonal scalar matrix. So
`det(E_1)^2 = det(E_2) = det(E_1)`, and `det(E_1) = 1`.

**Step 1. The projection.** Put `C = I - YX`. Then `C^2 = C`, `XC = 0`, `CY = 0` and `C != 0`. Choose an entry `C_ij` and
`h_0` in `H` whose coefficient `c_0` in `C_ij` is not `0`. Then

    c_0^-1 h_0^-1 C_ij = 1 + sum_(t in S) c_t t,    S a finite subset of H \ {1}, c_t in F_p nonzero, |S| = s.

For `h` in `H` let `z_h` generate the copy of `C_l` at `h`, with `h z_x h^-1 = z_(hx)`. Put

    e_h = (1/l) (1 + z_h + ... + z_h^(l-1)),    e = e_1 prod_(t in S) (1 - e_t).

The `e_h` are commuting self-adjoint idempotents, so `e = e* = e^2`, and `D e` is integral for `D = l^(1+s)`.

- **`e t e = 0` for `t` in `S`.** `t e t^-1` has the factor `t e_1 t^-1 = e_t`, and `e` has the factor `1 - e_t`. All these
  factors commute, so `e (t e t^-1) = 0`, and `e t e = e (t e t^-1) t = 0`.
- **Trace.** The coordinates `1` and `t` in `S` are distinct, so the coefficient of `e` at `1` is the product of the
  coefficients of the factors at `1`. This is `theta = (1/l)(1 - 1/l)^s > 0`.

Put `P = diag(I_d, e)`, of size `m = d + 1`. Then `P = P* = P^2`, `D P` is integral, and `tau(P) = d + theta`.

**Step 2. Mod `p` the projection factors through `d` columns.** Since `l != p`, `P` has a reduction `P'` over `F_p[G]`. Write
`e'` for the reduction of `e`. By Step 1, `e' c_0^-1 h_0^-1 C_ij e' = e'`. Let `f` be the row of length `d` with entry
`e' c_0^-1 h_0^-1` in place `i` and `0` elsewhere, and `w` the column with entry `e'` in place `j` and `0` elsewhere. Then
`f C w = e'`. Put

    u = [ X ; f C ]  (m rows, d columns),    v = [ Y , C w ]  (d rows, m columns).

Then `u v = [ XY , XCw ; fCY , fCCw ] = diag(I_d, e') = P'`.

**Step 3. The factorization lifts mod `q = p^k`, for any `k >= 1`.** Let `R = (Z/q)[G]`, let `P_q` be the reduction of `P` over `R`, and choose
any lifts `u_0, v_0` of `u, v` over `R`. Put `Z = P_q u_0 v_0 P_q` and `W = P_q - Z`. Mod `p`, `Z` is `P' P' P' = P'`, so all
coefficients of `W` are divisible by `p`, and `W^k = 0`. In the ring `P_q M_m(R) P_q`, whose identity is `P_q`, the element
`Q = P_q + W + ... + W^(k-1)` is a two-sided inverse of `Z = P_q - W`. Hence `u_q = Q P_q u_0` and `v_q = v_0 P_q` satisfy
`u_q v_q = Q Z = P_q`.

**Step 4. The integral matrix.** Choose `k >= 1` with `q = p^k = 1 mod D`, possible since `p` is a unit mod `D`. Let `U, V` be
integral lifts of `u_q, v_q`, of sizes `m x d` and `d x m`. Put

    A = [ q I_d , V ;  U , q^-1 (UV - P - q(I - P)) ].

- `P + q(I - P) = qI + (1 - q)P` is integral, because `D` divides `q - 1`. Mod `q` it is `P_q`, and so is `UV`. Hence the
  last block is integral, and `A` lies in `M_(2d+1)(Z[G])`.
- With `J = -q^-1 P - (I - P)`,

      A = [ I , 0 ; U/q , I ] diag(q I_d, J) [ I , V/q ; 0 , I ].

  `J` has inverse `-qP - (I - P)`. So `A` is invertible over `Q[G]`, and it has a bounded inverse.

**Step 5. The determinant.** By Step 0 and multiplicativity, `det(A) = det(q I_d) det(J)`. Since `J* J = q^-2 P + (I - P)`,
`log det(J) = -tau(P) log q`. Therefore

    log det(A) = d log q - (d + theta) log q = - theta log q < 0.
