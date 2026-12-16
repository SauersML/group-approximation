# Attempts at `invsub-contraction-root-n-growth-is-sharp`

Written 2026-12-15 by aop-invsub. Not reviewed. Nothing here is used by a route.

**Reformulation.** With the Cayley transform `T = (1-Q)(1+Q)^(-1)` one looks for an accretive quasinilpotent `Q` (`Re<Qx,x> >= 0`) without
invariant subspaces and with `log||(1-zQ)^(-1)|| <= h(|z|)` for large `|z|`, where `h(r)/r → ∞` as slowly as we like. Call `Q` of finite type `l`
if `log||(1-zQ)^(-1)|| <= l|z| + C`. The Volterra operator `J` on `L^2(0,l)` is the model.

**What would be enough.** Blocks `B_n` of finite type, with `B_(n+1)` close to `B_n ⊗ 1`. The operator `Q` then follows `B_n` for `|z| <= ρ_n`, so we
need the type of `B_(n+1)` to stay bounded while its distance to `B_n ⊗ 1` tends to 0. In the matrix construction this holds: the size
`dD` is fixed before `ε`. In the construction of Kmita-Lizama it fails. There the order `m` of the block must grow as the distance shrinks,
because two copies are separated by rotations of angle `θ → 0` and `θ > π/(2m)` is required.

**A block step with the right type, but without Reach.** Let `J` act on `L^2(0,L)`, let `M_j` be multiplication by `exp(iN_j t)`, and put
`S = (1/D) Σ_j M_j J M_j^*`.
- Each `M_j J M_j^* = J(1 - iN_j J)^(-1)` is accretive, so `S` is accretive.
- `S = f(J)` with `f(z) = (1/D) Σ_j z/(1 - iN_j z)` and `f'(0) = 1`. So `S` and `J` generate the same norm-closed algebra.
- Heuristic, not proved: for large, well separated `N_j` the operator `S` is close to `D` copies of `J` on `L^2(0,L/D)`, one for each
  frequency. Convolution with `Σ_j exp(iN_j s) φ_j(s)` acts on copy `j` as convolution with `φ_j`. So the copies are separated.
- It does not give a counterexample. `S` has the invariant subspaces of `J`, functions that vanish on `(0,a)`, and the diagonal
  embedding into two frequencies respects them.

**Copies placed one after the other.** If `S` is block lower triangular with the same diagonal block `B` twice, then `q(S)` has the diagonal
blocks `q(B), q(B)`, so two copies are never separated. A successful step must mix both ideas: copies that differ in frequency, with the
first copy earlier in time than the last one, and many further copies with small error to absorb the constraint. In the matrix
construction the inner multipliers `u_j` play this role. We did not find an accretive version.
