---
rg: 2
id: minimal-flow-on-s3-has-no-invariant-plane-field-proof
kind: route
title: "An invariant plane field that contains the flow is integrable and has a compact leaf; a transverse one is a contact structure with the flow as its Reeb flow"
target: minimal-flow-on-s3-has-no-invariant-plane-field
requires: []
---

## Part 1: `E` contains `X` everywhere

`S^3` is simply connected, so `E = ker b` for a `C^1` form `b` without zeros. The flow of `X` preserves `E`, so it multiplies `b` by functions. Since `b(X) = 0`, this gives

    i_X db  =  L_X b  =  f b      for a continuous function f.

Then `i_X(b ^ db) = b(X) db - b ^ i_X db = -f b ^ b = 0`. A 3-form on a three-manifold that is killed by a nonzero vector is 0 at that point. So `b ^ db = 0`, and by Frobenius' theorem, for which `C^1` is enough, `E` is tangent to a foliation by surfaces.

Every foliation of `S^3` by surfaces has a compact leaf (Novikov for smooth foliations, Solodov for topological ones; references on the claim page). `X` is tangent to this leaf, so the leaf is invariant under the flow. It is compact and not all of `S^3`, so the orbits in it are not dense. QED

## Part 2: `E` contains `X` nowhere

Let `α` be the 1-form with kernel `E` and `α(X) = 1`. The flow preserves `E`, so `L_X α = f α` with a function `f`. At `X` this gives `f = X(α(X)) - α([X,X]) = 0`. So `L_X α = 0`, hence `i_X dα = 0` and `L_X dα = 0`. The set where `dα = 0` is therefore closed and invariant. If it is neither empty nor everything, the flow is not minimal. Two cases are left.

- *Everything.* Then `α` is closed, and `α = dh`, because `S^3` is simply connected. But `h` has a maximum, and there `α = 0`, against `α(X) = 1`. So this case does not occur.
- *Empty.* Then `α ^ dα` has no zeros, because `dα` is nowhere 0 and is killed by `X`, while `α(X) = 1`. So `α` is a contact form, and `X` is its Reeb field. By Hofer's theorem (reference on the claim page) `X` has a closed orbit, and the flow is not minimal. QED

## Part 3: all other cases

The set of points where `X` lies in `E` is closed, and it is invariant because the flow preserves both. If it is neither empty nor everything, the flow is not minimal. QED
