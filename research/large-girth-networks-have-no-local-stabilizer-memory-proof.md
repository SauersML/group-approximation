---
rg: 2
id: large-girth-networks-have-no-local-stabilizer-memory-proof
kind: route
title: A logical operator that commutes with all local ones can be cut at every edge at the price of a local correction, so it is a product of local ones
target: large-girth-networks-have-no-local-stabilizer-memory
requires: []
---

Up to phases the Pauli operators of finite support form a vector space `P = ⊕_v P_v` over the field with `p` elements, `p` the dimension of a qudit, with a symplectic form `<,>` that vanishes exactly on commuting pairs. It is nondegenerate on each finite-dimensional `P(b) = ⊕_(v ∈ b) P_v`, `b` finite. The checks span a subspace `S` with `<S, S> = 0`, and `L` is the
span of all elements of `S^⊥` that are supported in a ball of radius `4r + 1`. In particular `S ⊂ L ⊂ S^⊥`. For `x` in `P` and a set `A` of vertices let `x|A` be the part of `x` on `A`.

Let `ℓ` be in `L^⊥`. Since `S ⊂ L`, `ℓ` is in `S^⊥`. We show that `ℓ` is in `L`.

**Cutting at an edge.** Let `e = uv` be an edge and let `B_s(e)` be the set of vertices at distance at most `s` from `u` or `v`. Put `R = 6r + 2` and `B = B_R(e)`. Since the girth is more than `2R + 2`, the graph induced on `B` is a tree. Without `e` it falls into two sides, `B_u` with `u` and `B_v` with `v`. Let `b = B_(2r)(e)`.

*(1) A check whose ball lies in `B` and meets both sides is supported in `b`.* The ball is connected, so it contains `e`, its centre is at distance at most `r` from `u` and from `v`, and the ball lies in `B_(2r)(e)`. In particular this holds for all checks that meet `B_(4r)(e)` and both sides, since their balls lie in `B_(6r)(e)`.

*(2) There is `m` in `P(b)` with `<ℓ|B_u + m, t> = 0` for all checks `t` whose ball lies in `B`.* If `t` does not meet `b`, then by (1) its ball lies on one side, and `<ℓ|B_u, t>` is `<ℓ, t> = 0` or `0`, while `<m, t> = 0` for every `m` in `P(b)`. The checks `t_i` that meet `b` have their balls in `B_(4r)(e)`. For them we need `m` in `P(b)` with
`<m, t_i> = -<ℓ|B_u, t_i>`. Since the form is nondegenerate on `P(b)`, such an `m` exists if for every linear combination `τ` of the `t_i` with `τ|b = 0` we have `<ℓ|B_u, τ> = 0`.

Let `τ` be such a combination. It is in `S`, and it is supported in `B_(4r)(e) - b`. Let `τ_u` be its part on `B_u` and `τ_v` its part on `B_v`. We claim that `τ_u` is in `S^⊥`. Let `t` be a check. If `t` does not meet the support of `τ_u`, then `<τ_u, t> = 0`. If it does, it meets `B_(4r)(e)` outside `b`, so by (1) it does not meet `B_v`, hence
`<τ_u, t> = <τ, t> = 0`. Now `τ_u` is supported in `B_(4r)(e)`, a part of the ball of radius `4r + 1` around `u`. So `τ_u` is in `L`, and `<ℓ|B_u, τ> = <ℓ|B_u, τ_u> = <ℓ, τ_u> = 0`. This proves (2).

Choose such an `m` and call it `m(e,u)`, and put `m(e,v) = -m(e,u)`. For the checks `t` with ball in `B` we have `<ℓ|B_v + m(e,v), t> = <ℓ, t> - <ℓ|B_u + m(e,u), t> = 0`. So (2) holds for both sides of every edge.

**Local pieces.** For a vertex `v` let

`ℓ_v = ℓ|{v} + Σ_(e ∋ v) m(e,v)`.

It is supported in the ball of radius `2r + 1` around `v`. *It is in `S^⊥`.* Let `t` be a check that meets this ball. The ball of `t` lies in the ball `B'` of radius `4r + 1` around `v`, which is a tree and lies in `B_R(e)` for every edge `e` at `v`. Without `v` it falls into branches, one for each edge `e = vw`, and the branch at `e` is the part of `B'` on the
side `w` of `e`. So

`<ℓ|{v}, t> = <ℓ, t> - Σ_(e = vw) <ℓ|B_w(e), t> = Σ_(e = vw) <m(e,w), t> = - Σ_(e ∋ v) <m(e,v), t>`,

where `B_w(e)` is the side of `w` for the edge `e` and the second equality is (2) for that side. So `<ℓ_v, t> = 0`.

So all `ℓ_v` are in `L`. If `ℓ` vanishes on `B_R(e)`, we take `m(e,u) = 0`. Since `ℓ` has finite support and balls are finite, only finitely many `m(e,u)` and `ℓ_v` are different from `0`. In the sum over all `v` each edge contributes `m(e,u) + m(e,v) = 0`. Hence `ℓ = Σ_v ℓ_v` is in `L`.
