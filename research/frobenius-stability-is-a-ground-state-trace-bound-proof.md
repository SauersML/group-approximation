---
rg: 2
id: frobenius-stability-is-a-ground-state-trace-bound-proof
kind: route
title: Write the best dilation as a minimum over completely positive maps, dualize it, and use that a bounded dilation error already gives stability
target: frobenius-stability-is-a-ground-state-trace-bound
requires: [schatten-stability-always-has-a-linear-rate]
---
Let `A = C*(Gamma)`. All 2-norms are unnormalized.

**1. Dilations and completely positive maps.** Let `Psi` be a unitary representation on `H` and `W : C^k -> H` an isometry. Then
`Phi(a) = W^* Psi(a) W` is a unital completely positive map `A -> M_k`, and by Stinespring every such map has this form. As `Psi(s) W` and
`W phi(s)` are isometries,

    ||Psi(s) W - W phi(s)||_2^2 = 2 Re tr(1 - phi(s)^* Phi(s)).                                   (1)

The unital completely positive maps `Phi : A -> M_k` correspond to the positive functionals `F` on `M_k (x) A` with
`F(y (x) 1) = tr y` for `y in M_k`, by `F(e_ij (x) a) = Phi(a)_ij` (Paulsen, Completely bounded maps and operator algebras, Theorem 6.1). For
`T in M_k` this gives `F(T (x) a) = sum T_ij Phi(a)_ij = tr(T^t Phi(a))`. With `T = phi^c(s)` we have `T^t = phi(s)^*`. As `phi^c(s) (x) s` is
unitary, `Delta_phi = sum_s (2 - phi^c(s) (x) s - (phi^c(s) (x) s)^*)`. So the sum of (1) over `s in S` is `F(Delta_phi)`. The smallest
value of the sum in the statement is

    m(phi) = min { F(Delta_phi) : F >= 0 on M_k (x) A,  F(y (x) 1) = tr y for all y in M_k }.

The set of these `F` is compact in the weak* topology, so the minimum is attained.

**2. Duality.** If `Y (x) 1 <= Delta_phi`, then `tr Y = F(Y (x) 1) <= F(Delta_phi)`. So every such `tr Y` is at most `m(phi)`. The set of Hermitian `Y` with
`Y (x) 1 <= Delta_phi` is closed and contains 0. Those with `tr Y >= 0` satisfy `Y <= ||Delta_phi||`. An upper bound together with a lower bound for the trace bounds all eigenvalues, so they form a
compact set. So the maximum `E(phi)` exists and `E(phi) <= m(phi)`.

For the converse let `L` be the real span of `Delta_phi` and the elements `y (x) 1` with `y` Hermitian. If `Delta_phi` is itself of the form `y (x) 1`, then
`E(phi) = tr y = m(phi)`. Otherwise define `F` on `L` by `F(y (x) 1) = tr y` and `F(Delta_phi) = E(phi)`. It is positive on `L`: let
`y (x) 1 + c Delta_phi >= 0`. For `c = 0` this is clear. For `c > 0` we have `(-y/c) (x) 1 <= Delta_phi`, so `tr(-y/c) <= E(phi)`. For `c < 0` we have
`Delta_phi <= (y/|c|) (x) 1`. Every `Y` with `Y (x) 1 <= Delta_phi` then satisfies `Y <= y/|c|`, so `E(phi) <= tr(y)/|c|`. In all cases
`tr y + c E(phi) >= 0`. As `L` contains the order unit `1 (x) 1`, the extension theorem of M. Riesz extends `F` to a positive functional on the Hermitian part of
`M_k (x) A`. So `m(phi) <= E(phi)`.

*Direct sums.* `Delta_(phi + phi')` is block diagonal with blocks `Delta_phi` and `Delta_phi'`. If `Y` and `Y'` are admissible for the summands, `Y + Y'` is
admissible for the sum. If `Z` is admissible for the sum, its two diagonal blocks are admissible for the summands, by compression. This proves item 1.

**3. The equivalence.** (a) implies (b): by `schatten-stability-always-has-a-linear-rate` with `p = 2` there are `eta, C_0` such that for
`def(phi) <= eta` there is a homomorphism `psi : Gamma -> U(k)` with `||phi(s) - psi(s)||_2 <= C_0 def(phi)` for `s in S`. Take `Psi = psi` and `W = 1` in item 1. So
`E(phi) <= |S| C_0^2 def(phi)^2`. (b) implies (c) with `K = C eta^2`. (c) implies (a): by item 1 there are `Psi` and `W` with
`||Psi(s) W - W phi(s)||_2 <= K^(1/2)` for all `s in S`. This is condition (d) of `schatten-stability-always-has-a-linear-rate`, which implies (a).

**4. Ground states.** `Y = lambda(phi) 1` is admissible, so `k lambda(phi) <= E(phi)`. With (b) this is item 3.

**5. The example.** *Let `U, V` be unitaries on a Hilbert space with `V U = q U V`, `q = exp(i theta)`, `0 < |theta| <= 1/5`. Then
`|1 - U|^2 + |1 - V|^2 >= |theta|/2`.* Let `xi` be a unit vector and `e^2 = ||(1 - U) xi||^2 + ||(1 - V) xi||^2`. Put `x = (U - U^*)/2i`, `y = (V - V^*)/2i`. As `U` is normal,
`||(1 - U^*) xi|| = ||(1 - U) xi||`, so `||x xi|| <= ||(1 - U) xi||`; the same holds for `y` and `V`. So `|<[x, y] xi, xi>| <= 2 ||x xi|| ||y xi|| <= e^2`. From `V U = q U V` one gets
`V U^* = q^(-1) U^* V`, `V^* U = q^(-1) U V^*` and `V^* U^* = q U^* V^*`. So

    [x, y] = -(1/4) ( (1 - q)(U V + U^* V^*) - (1 - q^(-1))(U V^* + U^* V) ).

If the four products are replaced by 1, the right side becomes `(q - q^(-1))/2 = i sin(theta)`. For each product, for example `U V`, we have
`|<U V xi, xi> - 1| <= ||(1 - V) xi|| + ||(1 - U^*) xi|| <= 2^(1/2) e`. As `|1 - q| <= |theta|`, this gives
`e^2 >= |sin theta| - 2^(1/2) |theta| e`. If `e^2 < |theta|/2`, the right side is larger than `|sin theta| - |theta|^(3/2) >= |theta| (0.99 - 0.45) > |theta|/2`, a contradiction.

Now let `u e_j = exp(2 pi i j/n) e_j` and `v e_j = e_(j+1)`, `j in Z/n`, and `phi_n(a) = u`, `phi_n(b) = v`, where `Z^2 = <a, b | a b a^(-1) b^(-1)>`. Then
`def(phi_n) = n^(1/2) |1 - exp(2 pi i/n)| <= 2 pi n^(-1/2)`. In every representation of `M_n (x) C*(Z^2)` the unitaries `U = u^c (x) a` and `V = v^c (x) b` satisfy
`V U = q U V` with `q = exp(i theta)`, `|theta| = 2 pi/n <= 1/5`. So `Delta_(phi_n) >= pi/n`, and `lambda(phi_n) >= pi/n`. So `E(phi_n) >= n pi/n = pi`, and (b) fails. QED
