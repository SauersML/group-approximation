---
rg: 2
id: three-subspaces-dimensions-copied-proof
kind: route
title: Small subspaces fall into blocks of at most four lines; full contact is a sum of three operators, where Horn's inequalities decide
target: three-subspaces-dimensions-copied-in-two-cases
requires: []
---

Write `a, b, c` for `cos α, cos β, cos γ`.

# Part 1

## 1.1 Notation and inequalities

Let `x, y, z` be the traces of `p, q, r` and `n_1 = τ(p_1)`, `n_2 = τ(q_2)`, `n_3 = τ(r_3)`. The operator `U_1 = pq/a` satisfies `U_1U_1* = p_1`, so it is a partial isometry from some `q_1 ≤ q` onto `p_1 ≤ p`. In the same way `U_2 = qr/b` goes from some `r_2 ≤ r` onto `q_2 ≤ q`, and `U_3 = rp/c` from some `p_3 ≤ p` onto `r_3 ≤ r`. So `τ(q_1) = n_1`, `τ(r_2) = n_2`, `τ(p_3) = n_3`, and

`n_1 ≤ min(x, y)`, `n_2 ≤ min(y, z)`, `n_3 ≤ min(z, x)`.

We call `PQ` the pair with the angle `α` and `n_1`, `QR` the pair with `β` and `n_2`, `RP` the pair with `γ` and `n_3`. The situation is symmetric in the three subspaces.

**Lemma 1.** *(i) If `β + γ < π/2`, then `τ(r_2 ∧ r_3) ≤ n_1`. (ii) If `α > β + γ`, then `r_2 ∧ r_3 = 0`. The same holds for the other two subspaces, with the angles permuted.*

*Proof.* Let `ζ` be a unit vector in the range of `r_2 ∧ r_3`, `η = U_2ζ` in `q` and `ξ = U_3*ζ` in `p`. These are unit vectors with `⟨η, ζ⟩ = b`, since `bη = qζ` and so `⟨η, ζ⟩ = ⟨η, qζ⟩ = b`, and `⟨ξ, ζ⟩ = c`. Also `⟨ξ, η⟩ = ⟨ξ, pqη⟩ = a⟨ξ, U_1η⟩`. In the real Hilbert space with the inner product `Re ⟨., .⟩` the angles between unit vectors satisfy the triangle inequality. So the angle between `ξ` and `η` is at most `β + γ`, and

`a Re ⟨U_3*ζ, U_1U_2ζ⟩ ≥ cos(β + γ)`.   (1)

(i) If `cos(β + γ) > 0`, (1) says that `U_1U_2` is injective on the range of `r_2 ∧ r_3`. Hence `U_1` is injective on the image, and `τ(r_2 ∧ r_3) ≤ τ(U_1U_1*) = n_1`. (ii) The left side of (1) is at most `a = cos α`, and `cos α < cos(β + γ)` if `α > β + γ` (then `β + γ < π/2`). So there is no `ζ`. ∎

By the parallelogram law `τ(r_2 ∧ r_3) ≥ n_2 + n_3 - z`, and similarly for `p` and `q`.

## 1.2 Blocks

A *block* is a triple of projections in a matrix algebra that satisfies the equations of part 1. We use blocks in which `p, q, r` have the ranks `(d_P, d_Q, d_R)` and the size is `d_P + d_Q + d_R`. Direct sums of blocks satisfy the equations too. In the following blocks `p, q, r` are spanned by the given unit vectors, and pairs that are not mentioned are orthogonal.

- *Points*: one of the three has rank 1, the others are 0.
- *Pairs*: `PQ`, `QR` or `RP`, two lines at the angle of this pair.
- *Triangle*: three lines with the angles `α, β, γ`. Three unit vectors in `R^3` with these angles exist if each angle is at most the sum of the other two (`α + β + γ < 2π` holds).
- *Chain* with middle `R`: lines in `q, r, p` with the angles `β` and `γ` at `r`, and `p` orthogonal to `q`. It exists if `b^2 + c^2 ≤ 1`, that is, `β + γ ≥ π/2`. The same for the other middles.
- *Square*, if `γ > α + β`: a line `ξ` in `p`, a line `ζ` in `r`, and a plane `q`, in dimension 4. Let `ξ = aη + (1 - a^2)^{1/2}ν`, `ζ = bη' + (1 - b^2)^{1/2}ν'` with unit vectors `η, η'` in the plane `q` and `ν, ν'` in its orthogonal complement. Then `p` and `q` meet at `α`, `q` and `r` at `β`, and `⟨ξ, ζ⟩ = ab⟨η, η'⟩ + ((1 - a^2)(1 - b^2))^{1/2}⟨ν, ν'⟩` can be any number between `-cos(α - β)` and `cos(α - β)`. Since `γ > α + β ≥ |α - β|`, it can be `cos γ`. So `p` and `r` meet at `γ`.

If the numbers `x, y, z, n_1, n_2, n_3` are the sums of the numbers of blocks with coefficients `≥ 0`, then, as `x + y + z ≤ 1`, we approximate the coefficients by rational numbers `≥ 0`, take a direct sum of copies of the blocks and a zero part, and part 1 is proved. It remains to find such coefficients.

## 1.3 Each angle is at most the sum of the other two

By symmetry let `n_1` be the smallest of the `n_i`, and put `m = n_1`. Let

`o = max(0, (n_2 - m) + (n_3 - m) - (z - m)) = max(0, n_2 + n_3 - z - m)`.

If `β + γ < π/2`, then `n_2 + n_3 - z ≤ τ(r_2 ∧ r_3) ≤ n_1 = m` by Lemma 1, so `o = 0`. Take

`m` triangles, `o` chains with middle `R`, `n_2 - m - o` pairs `QR`, `n_3 - m - o` pairs `RP`, and points: `x - n_3` in `P`, `y - n_2` in `Q`, `z - m - (n_2 - m) - (n_3 - m) + o` in `R`.

All these numbers are `≥ 0`: `o ≤ n_2 - m` because `n_3 ≤ z`, and `o ≤ n_3 - m` because `n_2 ≤ z`; the last number is `≥ 0` by the choice of `o`. The sums are right: there are `m = n_1` pairs `PQ`, `m + o + (n_2 - m - o) = n_2` pairs `QR`, `n_3` pairs `RP`, and `x, y, z` lines in `P, Q, R`.

## 1.4 One angle is larger than the sum of the other two

By symmetry let `γ > α + β`. By Lemma 1 (ii), applied to `q`, `q_1 ∧ q_2 = 0`, so `n_1 + n_2 ≤ y`. Let

`o_P = max(0, n_1 + n_3 - x)`,  `o_R = max(0, n_2 + n_3 - z)`.

Then `o_P ≤ min(n_1, n_3)` and `o_R ≤ min(n_2, n_3)`. By Lemma 1 (i): if `α + γ < π/2`, then `o_P ≤ n_2`; if `β + γ < π/2`, then `o_R ≤ n_1`. We look for numbers `s` of squares, `s_P` of chains with middle `P`, `s_R` of chains with middle `R`, all `≥ 0`, with `s_P = 0` if `α + γ < π/2`, `s_R = 0` if `β + γ < π/2`, and with `g_P = s + s_P`, `g_R = s + s_R`:

`o_P ≤ g_P ≤ min(n_1, n_3)`,  `o_R ≤ g_R ≤ min(n_2, n_3)`,  `s + s_P + s_R ≤ n_3`.   (2)

- If `α + γ ≥ π/2` and `β + γ ≥ π/2`: `s = max(0, o_P + o_R - n_3)`, `s_P = o_P - s`, `s_R = o_R - s`.
- If `α + γ < π/2 ≤ β + γ`: `s = o_P`, `s_P = 0`, `s_R = max(0, o_R - o_P)`. Here `o_P ≤ n_2`.
- If `β + γ < π/2 ≤ α + γ`: `s = o_R`, `s_R = 0`, `s_P = max(0, o_P - o_R)`. Here `o_R ≤ n_1`.
- If both are `< π/2`: `s = max(o_P, o_R)`, `s_P = s_R = 0`. Here `o_P ≤ n_2` and `o_R ≤ n_1`.

In each case (2) is easily checked. Now take these squares and chains, `n_1 - g_P` pairs `PQ`, `n_2 - g_R` pairs `QR`, `n_3 - s - s_P - s_R` pairs `RP`, and points: `x - n_1 - n_3 + g_P` in `P`, `z - n_2 - n_3 + g_R` in `R`, `y - n_1 - n_2` in `Q`. All numbers are `≥ 0` by (2). A square contains one pair of each kind and two dimensions of `q`, one for its contact with `p` and one for its contact with `r`. So the sums are right. ∎

# Part 2

Now `pqp = a^2p`, `qrq = b^2q`, `prp = c^2p`. Let `b' = (1 - b^2)^{1/2}`, `c' = (1 - c^2)^{1/2}`, and `x, y, z` the traces of `p, q, r`. Let `p ≠ 0`, as the case of two projections is known. We may enlarge `N` to a II_1 factor, for instance `N * L(F_2)`.

## 2.1 Three operators

Let `v = rq/b`. Then `v*v = q`, and `r_2 = vv* ≤ r`. As `qv = qrq/b = bq`, the operator `κ = (v - bq)/b'` maps `q` isometrically into `1 - q`: `κ*κ = (v*v - b^2q)/b'^2 = q`. Put `v' = -b'q + bκ`. Then `v'*v' = q`, `v*v' = (bq + b'κ)*(-b'q + bκ) = 0` and `q = bv - b'v'`. Let `g = v'v'*`, a projection of trace `y`. We have `g ⊥ r_2`. Also `q(r - r_2) = 0`, because `qr = bv*` and `qr_2 = qvv* = bv*`. So `r - r_2` is orthogonal to `q` and `r_2`, hence to `g`. So `g ⊥ r`, and `y + z ≤ 1`. Also `z ≥ τ(r_2) = y`, and `x ≤ y`, since `qp/a` maps `p` isometrically into `q`. Let

`T_1 = qp`,  `T_3 = v*p`,  `T_4 = v'*p`   in `qNp`.

Then

`T_1 = bT_3 - b'T_4`.   (3)

- `T_1*T_1 = pqp = a^2p`.
- `c^2p - T_3*T_3 = p(r - r_2)p ≥ 0`, and its support has trace at most `τ(r - r_2) = z - y`.
- `c'^2p - T_4*T_4 = p(1 - r - g)p ≥ 0`, and its support has trace at most `1 - y - z`.

## 2.2 Horn's inequalities

For `T` in `qNp` let `T^ = (0, T*; T, 0)`, a selfadjoint element of the II_1 factor `(p ⊕ q)M_2(N)(p ⊕ q)`, on which we take the trace with the total mass `x + y`. The decreasing rearrangement `λ` of `T^` on `[0, x + y]` satisfies `λ(x + y - t) = -λ(t)` almost everywhere, and `λ = 0` on `[x, y]`; on `[0, x]` it is the decreasing rearrangement of `|T|`. By (3) the operators `bT_3^`, `-b'T_4^`, `-T_1^` have the sum 0.

For large `n` let `m = ⌈nx/(x + y)⌉` and `m' = n - m`; if `x = y`, let `n` be even and `m = m' = n/2`. Then `m ≤ m'`. For a decreasing function `λ` on `[0, x + y]` let `λ^(n)` be the list of its mean values on the `n` intervals of equal length. By Theorem 0.2 of Bercovici, Collins, Dykema, Li and Timotin there are Hermitian `n × n` matrices with sum 0 whose eigenvalues are the lists of `bT_3^`, `-b'T_4^`, `-T_1^`. So these lists satisfy Horn's inequalities. By the symmetry of `λ` each list is symmetric under `t -> -t`. The intervals with the numbers `m + 1, ..., m'` lie in `[x, y]`, so there the list is 0. So each list has the form `s_1 ≥ ... ≥ s_m ≥ 0 = ... = 0 ≥ -s_m ≥ ... ≥ -s_1` with `m' - m` zeros in the middle. By Fulton's Theorem 15 (O'Shea and Sjamaar) there are `m' × m` matrices `T_1^(n), T_3^(n), T_4^(n)` with

`T_1^(n) = bT_3^(n) - b'T_4^(n)`

and the singular values from these lists. For `n -> ∞` the distribution of the singular values of `T_i^(n)` tends to that of `|T_i|`, and `m/n -> x/(x + y)`. So in an ultraproduct of the matrix algebras, which embeds into `R^ω`, we get projections `p°, q°` with `p° + q° = 1`, whose traces are in the ratio `x : y`, and operators `T_i°` in `q°(.)p°` such that (3) holds and `|T_i°|` in `p°(.)p°` has the same distribution as `|T_i|`.

## 2.3 Back to projections

Let `𝓡` be a II_1 factor of the form `R^ω` or a matrix algebra over it, or a corner of one, large enough for the following. We normalize its trace so that `τ(p°) = x`, `τ(q°) = y`. There are projections `q°, q'', r', s'` in `𝓡`, orthogonal to each other, with the traces `y, y, z - y, 1 - y - z`, and a partial isometry `κ°` from `q°` onto `q''`. Let `E = q° + q'' + r' + s'`. So `τ(E) = 1`. By 2.1 the supports of `c^2p° - T_3°*T_3° ≥ 0` and `c'^2p° - T_4°*T_4° ≥ 0` have traces at most `z - y` and `1 - y - z`. So there are operators `C` in `r'𝓡p°` and `D` in `s'𝓡p°` with

`C*C = c^2p° - T_3°*T_3°`,  `D*D = c'^2p° - T_4°*T_4°`.

(If `p°` is not in `𝓡`, work in `M_2(𝓡)`.) Put `v = bq° + b'κ°`, `v' = -b'q° + bκ°`; then `v*v = v'*v' = q°` and `v*v' = 0`. Let

`Ξ = vT_3° + v'T_4° + C + D`.

The four terms have orthogonal ranges. So `Ξ*Ξ = T_3°*T_3° + T_4°*T_4° + C*C + D*D = (c^2 + c'^2)p° = p°`, and `p := ΞΞ*`, `q := q°`, `r := vv* + r'` are projections in `E𝓡E` with the traces `x, y, z`. Now

- `qΞ = bT_3° - b'T_4° = T_1°`, so `Ξ*qΞ = T_1°*T_1° = a^2p°` and `pqp = a^2p`;
- `rΞ = vT_3° + C`, so `Ξ*rΞ = c^2p°` and `prp = c^2p`;
- `qrq = q°vv*q° = b^2q`.

The algebra `E𝓡E` with the trace of total mass 1 embeds into `R^ω`. ∎
