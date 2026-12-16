---
rg: 2
id: split-coefficient-maps-kill-steinberg-kernels-proof
kind: route
title: Kernel words become central in a corner, equivalent orthogonal corners give the same element, and splitting a corner then makes that element its own square
target: split-coefficient-maps-kill-steinberg-kernels
requires: []
---

Notation as in the claim. A *root word* is a word in the `x_ij(a)`.

**0. Coefficient maps.** Let `λ : R -> R` be additive and multiplicative. By (S1)–(S3),
`x_ij(a) ↦ x_ij(λ(a))` defines an endomorphism of `St_6(R)`. If a root word has matrix `g`, its image has matrix
`I + λ(g - I)` (entrywise). This is clear on generators, and it passes to products because
`gh - I = (g-I) + (h-I) + (g-I)(h-I)` and `λ` is additive and multiplicative. In particular an element of `ker π`
is sent into `ker π`.

**1. An unused index.** Let `J ⊆ {1,…,6}` and `k ∉ J`. For a column `c` and a row `r` indexed by `J` put
`C_k(c) = ∏_(i∈J) x_ik(c_i)` and `R_k(r) = ∏_(i∈J) x_ki(r_i)`. The factors of each product commute by (S3).
If `w` is a root word using only indices in `J`, with matrix `A` on `J`, then in `St_6(R)`

    w C_k(c) w^(-1) = C_k(A c),      w R_k(r) w^(-1) = R_k(r A^(-1)).          (1)

It suffices to take `w = x_ij(a)`. The only factor of `C_k(c)` that does not commute with it is `x_jk(c_j)`, and
`x_ij(a) x_jk(c_j) x_ij(a)^(-1) = x_ik(a c_j) x_jk(c_j)` by (S2). The only factor of `R_k(r)` that does not commute
with it is `x_ki(r_i)`. From `[x_ki(r_i), x_ij(a)] = x_kj(r_i a)` one gets
`x_ij(a) x_ki(r_i) x_ij(a)^(-1) = x_kj(-r_i a) x_ki(r_i)`. These are `c ↦ (I + a e_ij)c` and
`r ↦ r(I - a e_ij)`.

*Consequence (C).* If `w` omits the index `6` and `π(w) = I`, then `w` is central in `St_6(R)`. By (1) with
`J = {1,…,5}`, `k = 6`, it commutes with all `x_i6(a)` and `x_6i(a)`. These generate `St_6(R)`, since
`x_ij(a) = [x_i6(a), x_6j(1)]` for `i, j ≠ 6`.

**2. Corner words with trivial matrix are central.** Let `E, F ∈ R` be idempotents with `EF = FE = 0`, and let
`d, d* ∈ R` satisfy

    d = F d E,   d* = E d* F,   d* d = E,   d d* = F.                          (2)

*Claim.* Every root word `w` with coefficients in `ERE` and `π(w) = I` is central in `St_6(R)`.

Let `W = x_16(d) x_61(-d*) x_16(d)`. On the indices `(1,6)` its matrix is
`H = [[1-F, d], [-d*, 1-E]]` and `H^(-1) = [[1-F, -d], [d*, 1-E]]`, using `dd* = F`, `d*d = E`, `Fd = d`.
Let `y ∈ ERE` and `k ∉ {1,6}`. Since `EF = FE = 0`, we have `Fy = yF = 0`, `d* y = d*Fy = 0`, `y d = yFd = 0`,
and `(1-E)y = y(1-E) = 0`. So (1), with `J = {1,6}`, gives

    W x_1k(y) W^(-1) = x_1k(y),        W x_6k(y) W^(-1) = x_1k(dy),
    W x_k1(y) W^(-1) = x_k1(y),        W x_k6(y) W^(-1) = x_k1(y d*).

Roots `x_ij(y)` with `i, j ∉ {1,6}` commute with `W` by (S3). For the two remaining positions choose
`k ∉ {1,6}` and write, by (S2), `x_16(y) = [x_1k(y), x_k6(E)]` and `x_61(y) = [x_6k(y), x_k1(E)]`. Their
conjugates by `W` are `[x_1k(y), x_k1(d*)]` and `[x_1k(dy), x_k1(E)]`. So `W w W^(-1)` equals a root word that
omits the index `6`. Its matrix is `I`, so it is central by (C), and then `w` is central.

**3. Equivalent corners give the same element.** Let `E, F, d, d*` be as in step 2, and suppose all four commute
with `ψ(R)`. Then `a ↦ ψ(a)E` and `a ↦ ψ(a)F` are additive and multiplicative, with values in `ERE` and `FRF`.
For `z ∈ ker π` let `z_E` and `z_F` be the images of `z` under the corresponding coefficient maps.

*Claim.* `z_E = z_F`, and it is central.

By step 0 both are represented by root words with trivial matrix and coefficients in `ERE`, resp. `FRF`. By step 2
(for `F`, exchange the roles of `d` and `d*`) both are central. Put `b = d + d* + 1 - E - F`. From (2),
`d² = d*² = 0`, `dd* = F`, `d*d = E`, and `1-E-F` is an idempotent annihilating `d` and `d*` on both sides. Hence
`b² = F + E + (1-E-F) = 1`. Also `bE = d`, and `db = dd* = F`, so `b E b = F`. And `b` commutes with `ψ(R)`.

For a unit `u` of `R` let `h_ij(u) = x_ij(u) x_ji(-u^(-1)) x_ij(u) · x_ij(-1) x_ji(1) x_ij(-1)`. Its matrix on
`(i,j)` is `diag(u, u^(-1))`. Put `D = h_12(b) h_34(b) h_56(b)`. Then

    D x_ij(y) D^(-1) = x_ij(b y b)          for all i ≠ j and y ∈ R.            (3)

The matrix of `h_(i'j')(b)` on its pair is `diag(b, b^(-1)) = diag(b, b)`, since `b^(-1) = b`. So it does not matter whether an
index is the first or the second of its pair. If `i` and `j` lie in different pairs among `{1,2}, {3,4}, {5,6}`, apply (1) to the factor of `D` on the pair of
`i` (with `k = j`) and to the factor on the pair of `j` (with `k = i`). The first multiplies
the coefficient by `b` on the left and the second by `b` on the right. The third factor commutes with `x_ij(y)`.
If `i, j` lie in one pair, choose `k` in another pair and use `x_ij(y) = [x_ik(y), x_kj(1)]` and `b·1·b = 1`.

By (3), `D z_E D^(-1)` is obtained from `z_E` by replacing each coefficient `ψ(a)E` by `bψ(a)Eb = ψ(a)bEb = ψ(a)F`.
So `D z_E D^(-1) = z_F`. Centrality gives `z_E = z_F`.

**4. Orthogonal corners commute.** Let `E, F` be orthogonal idempotents, `a ∈ ERE`, `c ∈ FRF`. Then `ac = ca = 0`,
and any two roots with coefficients `a` and `c` commute. For non-opposite positions this is (S1)–(S3), because the
commutator has coefficient `±ac` or `±ca`. For `x_ij(a)` and `x_ji(c)` take `k ∉ {i,j}` and write
`x_ij(a) = [x_ik(a), x_kj(E)]`. Now `x_ji(c)` commutes with `x_ik(a)` since `ca = 0`, and with `x_kj(E)` since
`Ec = 0`. Therefore, if `λ_1, λ_2` are additive multiplicative maps with values in `ERE` and `FRF`, then
`λ_1 + λ_2` is additive and multiplicative, and its coefficient map is the pointwise product of those of `λ_1` and
`λ_2`.

**5. Conclusion.** Put `E_i = U_i V_i` and `E_0i = U_0 U_i V_i V_0` for `i = 0,1`. All products of the `U`'s and
`V`'s commute with `ψ(R)`. The hypotheses give orthogonal decompositions

    P = E_0 + E_1,        E_0 = U_0 P V_0 = E_00 + E_01.

For `v ∈ {0, 00, 01}` put `U_v = U_0, U_0U_0, U_0U_1` and `V_v = V_0, V_0V_0, V_1V_0` respectively. Then
`V_v U_v = P` and `U_v V_v = E_v`. Here and below we use `P U_i = U_i = U_i P` and `P V_i = V_i = V_i P`, true as `U_i, V_i ∈ PRP`. Each `E_v` is a subidempotent of `E_0`, so it is orthogonal to `E_1`. The
elements `d_v = U_1 V_v`, `d_v* = U_v V_1` satisfy `d_v* d_v = U_v P V_v = E_v` and `d_v d_v* = U_1 P V_1 = E_1`,
so (2) holds with `E = E_v`, `F = E_1`.

Let `z ∈ ker π`. Step 3, applied three times, gives `z_(E_0) = z_(E_1) = z_(E_00) = z_(E_01)`. By step 4 and
`E_0 = E_00 + E_01`, `z_(E_0) = z_(E_00) z_(E_01) = (z_(E_0))²`. So `z_(E_0) = 1`, and `z_(E_1) = 1`. Finally
`ψ(a) = ψ(a)P = ψ(a)E_0 + ψ(a)E_1`, so step 4 gives `θ(z) = z_(E_0) z_(E_1) = 1`. ∎

**Credit.** The argument is that of the source cited in the claim, rewritten here with every step checked. Step 1
is the classical centrality argument for Steinberg kernels.
