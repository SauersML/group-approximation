---
rg: 2
id: neutral-line-bundles-exclude-proper-actions
kind: claim
title: Groups with large expanding spaces on the base of an equivariant line bundle do not act properly
---
**Setting.** `Y` is a finite-dimensional real affine space with translation space `E`. `X → Y` is a smooth principal bundle with group `(R,+)`; we write `ψ_r` for the action of `r in R` on `X`. A group `Γ` acts on `X` by diffeomorphisms that commute with all `ψ_r`, and the induced action on `Y` is affine. For `g in Γ` let `λ(g) in GL(E)` be the linear part on `Y`. If `λ(g)` has no eigenvalue of absolute value `1`, let `E = E^+(g) ⊕ E^-(g)` be the splitting into the expanding and the contracting subspace.

**Statement.** Suppose there are `g, t in Γ` such that `λ(g)` has no eigenvalue of absolute value `1` and

`E^+(g) + λ(t)E^+(g) = E`, `λ(t)E^+(g) != E^+(g)`.

Then the action of `Γ` on `X` is not properly discontinuous.

**Example.** Let `Γ` act on `R^d × R` by maps `(y, r) ↦ (Ay + v, r + f(y))` with `A in SL_d(R)`, `v in R^d` and polynomials `f` of any degree. If the matrices `A` that occur are Zariski dense in `SL_d(R)`, `d >= 2`, the action is not properly discontinuous. No compactness of the quotient is assumed.

For affine actions this is due to Abels, Margulis and Soifer (https://arxiv.org/abs/2011.12788, Proposition 2.9), and to Tomanov in small dimensions. The proof here is theirs; the point is that it survives when the fibre coordinate is changed by arbitrary smooth functions of `y`.
