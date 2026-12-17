---
rg: 2
id: squaring-map-forces-homological-dimension-one-proof
kind: route
title: "The endomorphism factors through F/[R,R], whose second homology dies in G, so the direct limit has no second homology"
target: squaring-map-forces-homological-dimension-one
requires: []
---

Let `E = F/[R,R]`, let `p : E -> G` be the projection and `sigma : G -> E` the homomorphism induced by `psi`. Then `phi = p sigma`.

**Step 0. The mark.** `phi(w)` is conjugate to `w` in `G`, so no `phi^k(w)` is 1, and `w` isn't 1 in `H`. As a quotient of `G`, `H` is finitely generated.

**Step 1. `p` is zero on second homology.** Let `N` be a `G`-module. An extension `1 -> K -> Q -> G -> 1` gives the exact sequence

    H_2(Q;N) -> H_2(G;N) -> H_0(G; K^ab (x) N),

and it is natural in the extension. Compare `Q = F`, `K = R` with `Q = E`, `K = R/[R,R]`. The map `F -> E` is the identity on `G`, and on `K^ab` it is the identity of `R/[R,R]`. So the second map is the same for both. For `Q = F` it is injective, because `H_2(F;N) = 0`. So it is injective for `Q = E`, and by exactness `H_2(E;N) -> H_2(G;N)` is zero.

**Step 2. The limit.** Let `G_oo` be the direct limit of `G -> G -> G -> ...`, all maps being `phi`. The kernel of the map from the first `G` to `G_oo` is the union of the kernels of `phi^k`, so `H` is the image of this `G`. Let `M` be a `G_oo`-module. Homology commutes with direct limits of groups, so `H_2(G_oo;M)` is the direct limit of the groups `H_2(G;M)`, where the `j`-th copy of `G` acts through its map to `G_oo`. Each map in this system is induced by `phi = p sigma`, so it factors through `H_2(E;M) -> H_2(G;M)`, which is zero by step 1. Hence `H_2(G_oo;M) = 0` for every `M`.

**Step 3. The subgroup.** For an `H`-module `M`, Shapiro's lemma gives `H_2(H;M) = H_2(G_oo; Z[G_oo] (x)_ZH M) = 0`. Now let `0 -> M' -> P -> M -> 0` be exact with `P` free. Then `H_(j+1)(H;M) = H_j(H;M')` for `j >= 1`, so by induction `H_j(H;M) = 0` for all `j >= 2` and all `M`. So `H` has homological dimension at most 1. This is part 1.

**Step 4. Not free.** Suppose `H` is free. Free groups are residually finite, so some finite quotient of `H` doesn't kill `w`. The regular representation of this quotient, pulled back to `G`, is a finite-dimensional unitary representation that doesn't send `w` to 1. This proves part 2. QED
