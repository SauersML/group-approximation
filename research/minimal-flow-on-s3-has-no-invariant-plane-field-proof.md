---
rg: 2
id: minimal-flow-on-s3-has-no-invariant-plane-field-proof
kind: route
title: "An invariant plane field that contains the flow is integrable, and every foliation of the three-sphere by surfaces has a compact leaf"
target: minimal-flow-on-s3-has-no-invariant-plane-field
requires: []
---

`S^3` is simply connected, so `E = ker b` for a `C^1` form `b` without zeros. The flow of `X` preserves `E`, so it multiplies `b` by functions. Since `b(X) = 0`, this gives

    i_X db  =  L_X b  =  f b      for a continuous function f.

Then `i_X(b ^ db) = b(X) db - b ^ i_X db = -f b ^ b = 0`. A 3-form on a three-manifold that is killed by a nonzero vector is 0 at that point. So `b ^ db = 0`, and by Frobenius' theorem, for which `C^1` is enough, `E` is tangent to a foliation by surfaces.

Every foliation of `S^3` by surfaces has a compact leaf (Novikov for smooth foliations, Solodov for topological ones; references on the claim page). `X` is tangent to this leaf, so the leaf is invariant under the flow. It is compact and not all of `S^3`, so the orbits in it are not dense. QED
