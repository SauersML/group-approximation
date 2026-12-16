---
rg: 2
id: pretzel-twisted-polynomial-as-one-determinant-proof
kind: route
title: Fixed points of meridians turn the four twist regions into one equation (X(x) - Y(y)) μ = 0
target: pretzel-twisted-polynomial-as-one-determinant
requires: []
artifacts:
  - research/artifacts/op-knots/verify7.py
  - research/artifacts/op-knots/verify7.log
---

**External input** (Kirk-Livingston; for order 2 see C. Livingston, arXiv:0807.0765, Theorem 5.4, and
A. N. Miller, arXiv:1502.05077, Theorem 2.4). If `K` is topologically slice, there is an invariant
metabolizer `N` of the linking form on `M` such that for every `χ: M -> Z/2` vanishing on `N` the reduced
twisted polynomial is a norm `λ t^j G(t) Ḡ(1/t)` in `C[t^±1]`. Used only in Step 6.

**Step 1: fixed points.** Let `Φ` be a representation of the knot group over a field in which every
meridian `g` has `det(1-g) != 0`. A 1-cocycle `z` lets `g` act by the affine map `u -> g u + z(g)`. Write
`v_g` for the fixed point, so `z(g) = (1-g) v_g`. For a crossing with over strand `g`, the under strands `h`
and `h' = g h g^-1` satisfy `v_h' = g v_h + (1-g) v_g`. The Fox row of `g h g^-1 h'^-1`, applied to `z`, is
`(1-h')(g v_h + (1-g) v_g - v_h')`. All meridians have the same `det(1-g)`. So, up to units, the Fox
determinant with one relation and one generator deleted equals the determinant of the linear system for the
fixed points, with one equation deleted and one fixed point set to `0`.

**Step 2: a twist region.** Two strands enter at the top, both read downwards, with linear parts `g, g'`,
fixed points `u, u'`, and `δ = u' - u`. One crossing with the left strand over sends the pair of affine maps
`(A, B)` to `(A B A^-1, A)`. After `q` crossings (`q < 0`: the inverse move) the bottom fixed points are
`u + L δ` and `u' + R δ`. A strand that is directed upwards is read downwards with `g^-1` for `g`.
- `g = g'`: one crossing replaces `δ` by `-g δ`. So for all `q` in `Z`,
  `L = g (1 - (-g)^q) / (1+g)` and `R = -(1 - (-g)^q) / (1+g)`.
- `q = 2k+1`: put `C = AB`. The bottom pair is `(G B G^-1, G A G^-1)` with `G = C^k A`, whose linear part is
  `ρ = (g g')^k g`. The fixed point `c` of `C` has `c - u = z g (1-g') δ`, `z = (1 - g g')^-1`. The bottom fixed
  points are `G(u')` and `G(u) = C^k(u)`. If `ρ g' = g ρ`, this gives
  `L = z g (1-g')(1+ρ)` and `R = -z (1-g)(1+ρ)`. Here `R - L = -(1+ρ)`, so `δ` becomes `-ρ δ`.
- `q = -(2k+1)`: inverting the previous case gives the same formulas with `1 + ρ^-1` for `1 + ρ`.

**Step 3: the four columns.** Direct both strands of columns 1 and 3 downwards and of columns 2 and 4
upwards. The top and bottom arcs join neighbouring columns, so this is an orientation of `K`. Column `i` has the top
arcs `i, i+1`, with fixed points `v_i`, and `δ_i = v_(i+1) - v_i`, so `δ_1 + δ_2 + δ_3 + δ_4 = 0`. Give the top
arcs `1, 2` the linear part `x` and `3, 4` the linear part `y = α x α`. Let positive columns have the left
strand over; the other convention gives the mirror image, that is `1/t` for `t`.

`(x^-1 α)^p = t^-1` because `α` has an even number of signs `-1`, and `x^-1 y^-1 = (x^-1 α)^2`. So in column 2
`ρ = (x^-1 α)^m α = τ^-1 α`, and in column 4 also `ρ = τ^-1 α`. As `α` exchanges `x` and `y`, the condition
`ρ g' = g ρ` holds, and the bottom arcs again have the linear parts `x, x, y, y`. So `Φ` is a representation.
Put `z = (1 - x^-1 y^-1)^-1`, `z' = (1 - y^-1 x^-1)^-1` and

`E = z x^-1 (1-y^-1)`, `H = z (1-x^-1)`, `E' = z' y^-1 (1-x^-1)`, `H' = z' (1-y^-1)`; `E + H = 1 = E' + H'`.

- Column 1: `L_1 = x (1-x^(2n)) / (1+x)`, `R_1 = -x^-1 L_1`.
- Column 2: `L_2 = E (1 + τ^-1 α)`, `R_2 = -H (1 + τ^-1 α)`.
- Column 3: `L_3 = y (1 + y^(-2n-1)) / (1+y)`, `R_3 = -y^-1 L_3`.
- Column 4: `L_4 = E' (1 + τ α)`, `R_4 = -H' (1 + τ α)`.

Equating the two descriptions of each bottom arc gives `L_i δ_i = R_(i-1) δ_(i-1)`, `i` mod 4. All
inverses exist over `Q(t)`: the eigenvalues of `x` and `y` are the `p`-th roots of `t`, those of `x^-1 α` are
the `p`-th roots of `t^-1`, and those of `τ α` are `±τ`.

**Step 4: Claim 1.** By transfer, `1 + t + ... + t^(p-1)` kills `M`, so `M` is a finite `R`-module. For a finite
`V`-module `W`, the element `1-t` is invertible on `W`, so `Hom_R(M, W)` is the set of colourings (systems of
fixed points) in `W` with `v_1 = 0`. Over `W` the same formulas hold with every meridian acting as `t`. Here
`1-t` and `1+t` are equal and are units, since `1 + t + ... + t^(p-1)` is `1` at `t = 1` modulo 2. In columns 2
and 4, `ρ = t^(-m) = 1`, so `1 + ρ^±1 = 0` and `L = R = 0`. `L_1, R_1, L_3, R_3` are units, because `p` does
not divide `2n` or `2n+1`. So the equations say `δ_1 = δ_3 = 0`. The colourings with `v_1 = 0` are
`(0, 0, κ, κ)`, and `|Hom_R(M, W)| = |W|`. Taking for `W` the fields `R/P`, each occurs once in `M/2M`, and
`V` is their product as 2 is unramified. So `M/2M = V`, and `κ = 1` gives the isomorphism.

**Step 5: Claims 2, 3, 4.** The knot group acts through `V` extended by `t`; the character `χ` induces the
representation with `t -> x` and `v -> diag((-1)^(χ(t^i v)))`. The meridian of colour `1` goes to
`α x α^-1 = y`. So this is the `Φ` of Step 3. By Shapiro's lemma, which does not
need `V` to be irreducible, the twisted polynomial of the cover is that of `(K, Φ)`. As `χ` is not zero,
the twisted `H_0` of the cover vanishes, and the reduced polynomial is `W / (t-1)^2`, where `W` is the determinant of Step 1.

*Computing `W`.* Use the equations `i = 2, 3, 4` and the unknowns `δ_1, δ_2, δ_3`. Put
`η = (1 + τ^-1 α) δ_2` and `η' = (1 + τ α) δ_4`. As `α^2 = 1`, `(1 + τ^-1 α)^-1 + (1 + τ α)^-1 = 1`.
- The equations are `E η = R_1 δ_1`, `L_3 δ_3 = -H η`, `E' η' = R_3 δ_3 = -y^-1 L_3 δ_3`.
- `y^-1 z = z' y^-1`, so `y^-1 H = E'`. Modulo the second equation, the third is `E'(η' - η) = 0`. Also
  `η' - η = (1 + τ α)(δ_4 - (1 + τ α)^-1 η) = -(1 + τ α)(δ_1 + δ_3 + η)`.
- Eliminating `δ_1` and `δ_3` from the first two equations and `δ_1 + δ_3 + η = 0` gives, up to sign,
  `W = det(1 + τ^-1 α) det(1 + τ α) det(E') det(R_1) det(L_3) det(1 + R_1^-1 E - L_3^-1 H)`.
- Let `B = 1/(x-1) + y/(y-1)`. Then `E = (x-1)^-1 B^-1` and `H = (1-y^-1)^-1 B^-1`, since
  `E^-1 = 1 + (y-1)^-1 y (x-1)` and `H^-1 = 1 + (x-1)^-1 (1-y^-1)`. Hence
  `(1 + R_1^-1 E - L_3^-1 H) B = B - (1+x)/((1-x^(2n))(x-1)) - (1+y) y^(2n+1)/((1+y^(2n+1))(y-1))`
  `= Y(y) - X(x)`.
- `det(E') = 1/(1+t)` and `det(B^-1) = det(x-1) det(E) = (t-1)/(1+t)` up to units, as
  `det(1 - x^-1 y^-1) = det(1 - x^-1 α) det(1 + x^-1 α) = (1-t^-1)(1+t^-1)`.
- `X(z) - Y(z) = z^(2n) (1+z)^2 / ((1-z^(2n))(1+z^(2n+1))(z-1))`, and `R_1(z) L_3(z)` is
  `-1/((X(z)-Y(z))(z-1))`. So `det(R_1) det(L_3) = ± 1/((t-1) det(X(x)-Y(x)))`.

Together `W = ± t^j F_α det(1 + τ^-1 α) det(1 + τ α) / (1+t)^2`. The last two determinants multiply to
`± t^j ((1+τ)^(p-w) (1-τ)^w)^2`. This is Claim 2. `h` is a nonzero polynomial, since `m/p` and `p-w` are odd.

*Claim 3.* `x^(2n) = T x^a`. Multiply `X(x) - α Y(x) α` on the left by `(1 - T x^a)(x-1)` and on the right by
`α (1 + T x^(a+1))(x-1) α`. Dropping the last `α` does not change the determinant, as `det α = 1`; this gives
`N_α`. For `det(X(x)-Y(x))` use the formula for `X(z) - Y(z)` above, with
`det(x^(2n)) = T^p t^a`, `det(1+x) = 1+t`, `det(x-1) = t-1`.

*Claim 4.* For `|t| = |T| = 1` the matrix `x` is unitary. If `z = e^(iφ)` is an eigenvalue and
`z^(2n) := T z^a = e^(2iν)`, then `X = cos(ν - φ/2) / (2 sin ν sin(φ/2))` and
`Y = -sin ν / (2 cos(ν + φ/2) sin(φ/2))` are real. So `X - α Y α` is Hermitian and `F_α` is real. As
`(t-1)(1+t)^2 = 8i t^(3/2) sin(θ/2) cos^2(θ/2)`, the function `M_α` is real. `N_α` has integer coefficients, so
complex conjugation changes `(θ, ψ)` to `(-θ, -ψ)` and `2i M_α` to `-2i M_α`.

**Step 6: the criterion.** The 2-part of `M` is `R/J`, by Claim 1 and Nakayama. Let `f >= 1` be the exponent of
`P` in `J`; the form shows that `P̄` has the same exponent. If `K` is slice, take `N` as in the external input; its 2-part is `I/J`. The form satisfies
`λ(rx, y) = λ(x, r̄y)`, so `N = N^⊥` says that the exponents of `P` and `P̄` in `I` add up to `f`. One of them
is positive. As 2 lies in `P`, the odd part of `M` lies in `PM`. So `N` lies in `PM` or in `P̄M`.
- If `N` lies in `PM`, then `χ` vanishes on `N`. By Claim 2, `F_α h^2 / (t-1)^2` is a norm in `C[t^±1]`, so
  every root on the unit circle has even multiplicity. Then `F_α` does not change sign for `0 < θ < π`.
- If `N` lies in `P̄M`, use `χ̄(v) = χ(v̄)`, which vanishes on `P̄V`. Its word is the reversed word, so its sign
  matrix is `J_0 α J_0` up to a cyclic shift, `J_0` the reversal permutation. A cyclic shift is
  conjugation by a power of `x`, which commutes with `X(x), Y(x)`, so `F` does not change. And
  `J_0 x J_0 = x^T`, so `X(x) - J_0 α J_0 Y(x) J_0 α J_0` is conjugate by `J_0` to the transpose of
  `X(x) - α Y(x) α`. Hence `F_χ̄ = F_α`, and we conclude as before. QED

**Evidence only.** `verify7.py` compares Claims 2 and 3 with the determinant taken from the knot diagram,
modulo a prime at five values of `t`, for `p = 7`, a word of weight 4 and eight knots. All agree.

**A symmetry** (found by the reviewer `op-knots-ref-5`). With `q = z^(2n)`, the substitution `q -> -1/(zq)`
sends `X` to `1 - Y` and `Y` to `1 - X`. So `F_α` for the residue `a` at `(t, T)` equals `F_α` for `p-1-a` at
`(t, -1/(tT))`.
