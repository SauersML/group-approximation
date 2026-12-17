---
rg: 2
id: volume-flows-on-s3-across-contact-are-not-minimal-proof
kind: route
title: "Put the flow at the lower end of a thick shell whose upper end is a contact sphere; a twist of one sign gives such a contact structure by averaging directions"
target: volume-flows-on-s3-across-contact-are-not-minimal
requires: []
---

Notation as in the claim. `vol` is the invariant volume form and `w = i_X vol`. It is closed, and `S^3` has no second cohomology, so `w = dl` for a smooth 1-form `l`.

**The theorem used.** J. Fish and H. Hofer, arXiv:1812.06554, Theorem 2: let `W` be a compact exact symplectic four-manifold with boundary `M_+` minus `M_-`, `M_-` connected and `M_+` of contact type. If a component of `M_+` is `S^3`, then the flow that the symplectic form defines on `M_-` is not minimal. *(They also allow overtwisted components, and components with a sphere that is essential in `W`.)*

## Theorem 1

Change the orientation of `S^3` if necessary, and with it the signs of `vol` and `w`, so that `a ^ da > 0`. For `R > 0` let `W = [0,R] x S^3` with

    O = d(l + t a) = w + dt ^ a + t da.

Since `a ^ w = a(X) vol`,

    O ^ O = 2 dt ^ a ^ (w + t da) = 2 dt ^ ( a(X) vol + t a ^ da ) > 0   for all t >= 0.

So `O` is an exact symplectic form. On `{0} x S^3` it restricts to `w`, whose kernel is spanned by `X`. On `{R} x S^3` it restricts to `d(l + R a)`, and

    (l + R a) ^ d(l + R a) = R^2 a ^ da + O(R) > 0   for large R.

So the upper end is a sphere of contact type, and the theorem of Fish and Hofer says that the flow of `X` is not minimal. QED

## Theorem 2

Let all `r(m)` be positive; the other case is the same with the orientation changed.

*A time after which every direction has turned forward.* Fix a frame of `TS^3/X`. For a point `x` and a direction across the flow with angle `u` let `ang_t(x,u)` be the real angle, continuous in `t`, of its image under the derivative of the flow for the time `t`, with `ang_0(x,u) = u`. *There is `T > 0` with `ang_T(x,u) > u` for all `x` and `u`.* If not, there are `T_n -> oo` and `(x_n, u_n)` with `ang_(T_n)(x_n,u_n) <= u_n`. The means over these pieces of orbits, in the space of directions, have a limit that is an invariant measure. It lies over an invariant probability measure `m` of the flow, and its mean speed of turning is `r(m)`, which would be at most 0.

*A direction that the flow overtakes.* Put `G(x,u) = (1/T) int_0^T ang_t(x,u) dt`. It is smooth, strictly increasing in `u`, and `G(x,u+2 pi) = G(x,u) + 2 pi`. So `G(x,u(x)) = 0` defines a smooth function `u`. Start at `x` with the direction `u(x)` and move it with the flow. After the time `s` the value of `G` is `(1/T) int_0^T ang_(s+t)(x,u(x)) dt`, and its derivative at `s = 0` is `(ang_T(x,u(x)) - u(x))/T > 0`. So the moved direction passes the direction `u` at the new point with positive speed.

*The contact structure.* Let `e` be a smooth field in the direction `u(x)`, and `n` a 1-form without zeros with `n(X) = n(e) = 0`. That the flow turns `e` with positive speed means that `n ^ dn` has no zeros. Take a 1-form `a` with `a(X) = 1` and put `b = a + A n`. Then `b(X) = 1`, and `b ^ db = A^2 n ^ dn + O(A)` has no zeros for large `A`. Now use Theorem 1. QED

## Corollary

If the flow is uniquely ergodic, there is only one number `r(m)`. If it were not 0, Theorem 2 would apply. QED

**The helicity is 0.** Let `X` be uniquely ergodic, and suppose that its helicity `int l ^ dl = int l(X) vol` is not 0. Let `l_T` be the mean of the pullbacks of `l` by the flow over the times from 0 to `T`. The flow leaves `dl` invariant, so `dl_T = dl`. By unique ergodicity the functions `l_T(X)` converge uniformly to a constant that is not 0. So for large `T` the form `l_T ^ dl_T = l_T(X) vol` has no zeros, `l_T` is a contact form, and `X` is a multiple of its Reeb field, since `i_X dl_T = 0`. By a theorem of H. Hofer (1993) every Reeb field on `S^3` has a closed orbit. So `X` is not minimal. QED

## The remark on overtwisted structures

On any closed three-manifold on which `w = i_X vol` is exact, the shell of Theorem 1 can be built. If `a` defines an overtwisted contact structure, the upper end is overtwisted, and the theorem of Fish and Hofer applies again. So a smooth minimal flow with exact `w`, such as the horocycle flow on `Sigma(2,3,7)`, is transverse to no overtwisted contact structure.

## Flows that are transverse to no positive contact structure

Give `S^3` its usual orientation. H. Geiges and K. Zehmisch, *Odd-symplectic forms via surgery and minimality in symplectic dynamics* (https://arxiv.org/abs/1711.08322, 2017), Theorem 1.4: there are infinitely many closed 2-forms `w` without zeros on `S^3` for which no compact symplectic four-manifold `(W,O)` has the boundary `S^3` with a positive contact structure `xi` minus `S^3`, such that `O` restricts to `w` on the second sphere and is positive on `xi`.

Take such a `w` and the field `X` with `i_X vol = w`. Suppose that `X` is transverse to a positive contact structure, the kernel of `a`. Replacing `a` by `-a` does not change `a ^ da`, so we may take `a(X) > 0`. Then the shell of Theorem 1 is symplectic for every `R > 0`, it restricts to `w` at the lower end, and at the upper end

    a ^ (w + R da) = a(X) vol + R a ^ da > 0,

so the form is positive on the planes of `a`. This is a four-manifold of the excluded kind. So `X` is transverse to no positive contact structure. For negative ones the orientations do not fit together, and nothing follows.
