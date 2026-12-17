---
rg: 2
id: l1-newton-groups-are-hyperbolic-proof
kind: route
title: "The formula fills real cycles linearly, and it fills a quasi-isometric hyperbolic plane by a bounded chain, which a one-dimensional boundary forbids"
target: l1-newton-groups-are-hyperbolic
requires: []
---

Write chains with coefficients in a right `G`-module as rows. The boundary of a row `c` of 2-chains is `cJ`, and `BJ = 0`. For rows use the sum of the norms of the entries. Then `cQ` has at most half the norm of `c`.

**1. Hyperbolic.** Let `z` be a real 1-cycle in the Cayley graph and `c` a finite real 2-chain with `cJ = z`. From `JD + EB = 1 - Q` we get `c - cEB = cQ + zD`. Call this row `c'`. As `BJ = 0`, `c'J = z`. Its norm is at most `|c|/2 + K|z|`, with `K` depending only on `D`. Repeating the step gives fillings of `z` with norm at most `2K|z| + 1`. For `|z| ≥ 1` this is at most `(2K+1)|z|`, and scaling gives the same bound for all `z`. So every real 1-cycle `z` has a finite real filling of norm at most `(2K+1)|z|`. A finitely presented group with this property is hyperbolic: Mineyev, *Bounded cohomology characterizes hyperbolic groups* (Quart. J. Math. 53, 2002, 59-73), Theorem 7, (4') implies (0), for the universal cover of the presentation complex. Mineyev credits the equivalence to Gersten and proves this direction there.

**2. Bounded cycles are boundaries.** Let `f` be a row over `l^∞(G)` with `fJ = 0`. Then `f = fQ + fEB`, and `fQ = f - fEB` is again a row with `(fQ)J = 0`. Repeating this, `f = hB` with `h = f(1 + Q + Q^2 + ...)E` bounded. So `H_2(G; l^∞(G)) = 0`.

**3. Boundary of dimension at most 1.** Suppose that `G` isn't virtually free. By Dunwoody's accessibility theorem `G` is the fundamental group of a finite graph of groups with finite edge groups and vertex groups that are finite or one-ended. One vertex group is infinite and one-ended. It is quasiconvex in `G`, hyperbolic and not virtually cyclic. By Bonk and Kleiner, *Quasi-hyperbolic planes in hyperbolic groups* (Proc. Amer. Math. Soc. 133, 2005), there is a quasi-isometric embedding of the hyperbolic plane into it, and so into `G`. Its boundary is a circle `S` in `∂G`.

Let `X` be a contractible Rips complex of `G`. `G` acts on it properly and cocompactly, so with real coefficients its chains compute the homology of `G`. The image of the fundamental class of a triangulated plane is a real 2-cycle `c` in `X`, bounded and locally finite, because the embedding is quasi-isometric. By step 2 it is the boundary of a bounded 3-chain, which is locally finite. So `c` has the value 0 on every 2-cocycle with compact support.

On the other hand `H_c^2(X;R)` is the reduced Čech cohomology `H^1(∂G;R)` (Bestvina and Mess, *The boundary of negatively curved groups*, J. Amer. Math. Soc. 4, 1991), and pulling back to the plane is the restriction to `H^1(S;R) = R`. In the exact sequence `H^1(∂G;R) -> H^1(S;R) -> H^2(∂G,S;R)` the last group is 0, because `∂G` has dimension at most 1. So some cocycle with compact support has a nonzero value on `c`. This is a contradiction. QED
