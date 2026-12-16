---
rg: 2
id: two-neutral-directions-exclude-proper-actions
kind: claim
title: SL and Sp acting on their standard module with two trivial directions above it have no proper action
---
**Statement.** Let `d >= 2` be even and `E = R^d`. Let `Γ` be a group that acts on `X = E × R × R` by maps

`γ(y, x, z) = (A_γy + a_γ, x + f_γ(y), z + h_γ(y, x))`

with `A_γ in L`, where `L = SL_d(R)` or `L = Sp_d(R)`, and polynomials `f_γ`, `h_γ` of any degree. If the matrices `A_γ` are Zariski dense in `L`, then the action is not properly discontinuous.

No compactness is assumed.

**Remarks.** If `h_γ` does not depend on `x`, this follows from the argument of [[neutral-line-bundles-exclude-proper-actions]]. The new point is the dependence on `x`. Over a fixed point of `A_γy + a_γ` the element `γ` then acts on the plane `R × R` by `(x, z) ↦ (x + s, z + P(x))`, and not by a translation. An element and a conjugate of its inverse are not enough; the proof uses a product of four powers.

For affine actions the statement follows from Proposition 2.10 of Abels, Margulis and Soifer, https://arxiv.org/abs/2011.12788. There `h_γ` depends on `x` through a term `c(γ)x` with a homomorphism `c`, which vanishes on the commutator subgroup.
