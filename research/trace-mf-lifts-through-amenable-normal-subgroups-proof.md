---
rg: 2
id: trace-mf-lifts-through-amenable-normal-subgroups-proof
kind: route
title: Fell absorption over the amenable normal subgroup, faithfulness of the canonical trace, and exactness of the quotient algebra
target: trace-mf-lifts-through-amenable-normal-subgroups
requires: []
---

`tau_G` is the canonical trace of `C*_r(G)`; it is faithful. For a sequence `D = (D_i)` write
`Q_D = prod_i M_(D_i) / sum_i M_(D_i)`, where `sum` is the ideal of sequences with norms tending to `0`. The norm of
the class of `(y_i)` in `Q_D` is `limsup_i ||y_i||`. Unitaries of `Q_D` lift to sequences of unitaries.

## Part (a)

Let `alpha : C*_r(G) -> Q_D` be an injective *-homomorphism. The projection `alpha(1)` lifts to projections `e_i`.
Infinitely many `e_i` are nonzero, because `alpha(1) != 0`. Drop the indices with `e_i = 0` and replace `M_(D_i)` by `e_i M_(D_i) e_i`. So `alpha` is unital. Lift `alpha(g)` to
unitaries `alpha_i(g)`.

*Traces.* For a nonprincipal ultrafilter `w`, `x -> lim_w tr(alpha(x)_i)` is a tracial state on `C*_r(G)`. Since the
amenable radical is trivial, `tau_G` is the only one (Breuillard, Kalantar, Kennedy and Ozawa, https://arxiv.org/abs/1410.2518, Theorem 4.1:
every tracial state on `C*_r(G)` vanishes at `g` outside the amenable radical). This holds for every `w`, so
`tr alpha_i(g) -> 0` for `g != 1`.

*Norms.* We have `limsup_i ||alpha_i(x)|| = ||x||` for `x` in `C[G]`, where `alpha_i` is extended linearly. Given a
finite set `F` in `C[G]`, a finite set `T` in `G` and `eps > 0`, all large `i` satisfy `||alpha_i(x)|| <= ||x|| + eps` for
`x` in `F`, `||alpha_i(gh) - alpha_i(g) alpha_i(h)|| <= eps` for `g, h` in `T`, and `|tr alpha_i(g)| <= eps` for `g != 1` in `T`.
Choose a finite set `I` of such indices with `max_(i in I) ||alpha_i(x)|| >= ||x|| - eps` for `x` in `F`. The direct sum of
the `alpha_i`, `i` in `I`, satisfies all of these estimates with two-sided norm control; its trace is a convex combination
of the traces. Now let `F` run through finite subsets of the group ring over the field of Gaussian rationals, which is countable, let `T` grow and `eps -> 0`. Condition 2
passes from that group ring to `C[G]` because both sides are bounded by the `l^1` norm. This gives `theta_n`.

## Part (b)

Write `q : E -> S`, `A = C*_r(S)`, and let `rho : E -> U(Q_D)` be the homomorphism with lifts `rho_i`. We may take
`rho_i(1) = 1`: since `rho_i(1)` is unitary and `||rho_i(1)^2 - rho_i(1)|| -> 0`, it tends to `1` in norm. Fix a faithful unital representation of `Q_D` on a Hilbert space `H`. For `x` in `C[E]` put

```text
Phi(x) = sum_g x_g lambda_S(q(g)) (x) rho(g)   in  A (x)_min Q_D.
```

**Step 1: `||Phi(x)|| <= ||x||_(C*_r(E))`.** `lambda_S o q` is the representation induced from the trivial representation
of `N`. So `(lambda_S o q) (x) rho` is induced from `rho|_N`. As `N` is amenable, `rho|_N` is weakly contained in
`lambda_N`. Induction preserves weak containment, and `lambda_N` induces to `lambda_E`. So `Phi` extends to a
*-homomorphism `C*_r(E) -> A (x)_min Q_D`.

**Step 2: `Phi` is isometric.** Let `w` be a nonprincipal ultrafilter and `t_w` the tracial state `lim_w tr` on `Q_D`. The
product state `tau_S (x) t_w` on `A (x)_min Q_D` takes the value `tau_S(q(g)) t_w(rho(g))` at `Phi(g)`. This is `0` if `g`
is not in `N`; it is `lim_w tr rho_i(g) = 0` if `g != 1` lies in `N`; it is `1` at `g = 1`. So
`(tau_S (x) t_w) o Phi = tau_E`. If `Phi(y) = 0` then `tau_E(y* y) = 0`, hence `y = 0`. An injective *-homomorphism
is isometric.

**Step 3: exactness.** Since `A` is exact, the kernel of `A (x)_min prod M_(D_i) -> A (x)_min Q_D` is
`J = A (x)_min sum M_(D_i)`. Let `p_m` be the projection of `prod M_(D_i)` onto the first `m` blocks. The elements `1 (x) p_m`
are central in `A (x)_min prod M_(D_i)` and form an approximate unit of `J`. So for `y` in `A (x)_min prod M_(D_i)` the
quotient norm is `lim_m ||y (1 - 1 (x) p_m)||`. Also `A (x)_min prod M_(D_i)` sits isometrically in `prod (A (x) M_(D_i))`,
because `prod M_(D_i)` acts faithfully and block-diagonally on the direct sum of the spaces `C^(D_i)`. Apply this to the
lift `y = sum_g x_g lambda_S(q(g)) (x) (rho_i(g))_i` of `Phi(x)`. With Step 2,

```text
||x||_(C*_r(E)) = limsup_i ||x_i||,    x_i = sum_g x_g lambda_S(q(g)) (x) rho_i(g)  in  A (x) M_(D_i).
```

**Step 4: matrices for the first leg.** Let `alpha_j : S -> U(e_j)` be maps as in the definition of reduced trace-MF for
`S`. For each infinite set of indices `j`, the maps `alpha_j` define an isometric, so injective, *-homomorphism from `A` to
the corona over that set. Tensoring with the fixed matrix algebra `M_(D_i)` keeps it injective, and
`M_(D_i) (x) Q_e = prod_j M_(D_i e_j) / sum_j M_(D_i e_j)`. So for fixed `i`, along every infinite set of `j`, the limsup
of `||sum_g x_g alpha_j(q(g)) (x) rho_i(g)||` equals `||x_i||`; hence the limit over all `j` exists and equals `||x_i||`.

**Step 5: conclusion.** Put `theta_(i,j)(g) = alpha_j(q(g)) (x) rho_i(g)`, a unitary. Fix finite sets `F` in `C[E]`, `T` in
`E`, and `eps > 0`.

* For large `i`: `||x_i|| <= ||x|| + eps` on `F`, the multiplicativity defect of `rho_i` on `T` is at most `eps`, and
  `|tr rho_i(n)| <= eps` for `n != 1` in `N` and `T`. Pick a finite set `I` of such `i` with
  `max_(i in I) ||x_i|| >= ||x|| - eps` for `x` in `F`.
* For each `i` in `I` pick `j(i)` so large that the norm in Step 4 is within `eps` of `||x_i||` for `x` in `F`, the defect of
  `alpha_(j(i))` on `q(T)` is at most `eps`, and `|tr alpha_(j(i))(s)| <= eps` for `s != 1` in `q(T)`.

Let `theta` be the direct sum over `i` in `I` of `theta_(i, j(i))`. Its norms on `F` are within `2 eps` of the norms in
`C*_r(E)`. Its multiplicativity defect on `T` is at most `2 eps`. Its trace at `g` is a convex combination of the numbers
`tr alpha_(j(i))(q(g)) tr rho_i(g)`. For `g` in `T` outside `N` each has modulus at most `eps`, by the first factor. For
`g != 1` in `N`, the first factor is a number of modulus at most `1` and the second has modulus at most `eps`. A diagonal
choice as in Part (a) gives `theta_n`. QED
