---
rg: 2
id: commensurated-hyperbolic-subgroups-break-howson-proof
kind: route
title: Every vertex of the Schreier graph lies on a cyclically reduced loop, so the core is everything; free pairs come from ping-pong on the boundary of H
target: commensurated-hyperbolic-subgroups-break-howson
requires: []
---

Actions are from the left.

## Theorem 1

Let `L` be the stabilizer of a point `o`. Replacing the set by the orbit of `o`, we may take it to be `K/L`. Fix a basis of `K`. The *Schreier graph* of `L` has the cosets `Lk` as vertices, and for every basis element `s` an edge from `Lk` to `Lks`. A word `w` read from `Lk` ends at `Lkw`; it is a closed path exactly if `kwk⁻¹ ∈ L`. The *core* is the union of the closed paths whose words are cyclically reduced and not empty. If `L` is finitely generated, the graph is a finite graph with trees attached to it (Stallings), and a cyclically reduced closed path cannot enter an attached tree. So then the core is finite.

Write `h = w h₀ w⁻¹` with `h₀ ≠ 1` cyclically reduced. Let `k ∈ K`. The orbit of the point `k⁻¹o` under `h` is finite, so `h^m k⁻¹ o = k⁻¹ o` for some `m ≥ 1`. This says `k h^m k⁻¹ ∈ L`, that is `(kw) h₀^m (kw)⁻¹ ∈ L`. So the cyclically reduced word `h₀^m` is a closed path at the vertex `Lkw`. When `k` runs through `K`, `Lkw` runs through all vertices. So every vertex lies in the core. If `L` is finitely generated, there are finitely many vertices, and `L` has finite index. ∎

## Corollary 2

`K = ⟨h, c⟩` acts on `G/H`, and the stabilizer of the point `H` is `K ∩ H`. The orbit of `gH` under `H` has `|H : H ∩ gHg⁻¹|` points, which is finite. So `h` has only finite orbits. The index of `K ∩ H` in `K` is infinite, since otherwise some `c^k`, `k ≥ 1`, would lie in `H`. Theorem 1 applies. ∎

## Theorem 3

Hyperbolic groups are finitely generated. By Corollary 2 it is enough to find `h ∈ H` and `f ∈ G` such that `⟨h, f⟩` is free of rank 2 and no positive power of `f` lies in `H`. Let `c ∈ G` have no positive power in `H`. We may replace `G` by `⟨H, c⟩`, so `G` is countable.

**Step 1: `G` acts on the boundary `∂H`.** Conjugation by `g ∈ G` is an isomorphism from `H ∩ g⁻¹Hg` onto `gHg⁻¹ ∩ H`. Both have finite index in `H`: the second by assumption, the first by the assumption for `g⁻¹`. So it induces a homeomorphism of `∂H`. It does not change if one restricts to a smaller subgroup of finite index, so we get an action of `G`. An element of `H` acts in the usual way. For `a ∈ H` of infinite order let `a⁺`, `a⁻` be its attracting and repelling point.

**Step 2: there is `a ∈ H` of infinite order with `c a⁺ ≠ a⁻`.** Suppose `c a⁺ = a⁻` for all of them. Take `a, b ∈ H` of infinite order without common fixed points. For large `n` the element `d_n = a^n b^n` has infinite order, and `d_n⁺ → a⁺`, `d_n⁻ → b⁻`. From `c d_n⁺ = d_n⁻` we get `c a⁺ = b⁻`. But `c a⁺ = a⁻ ≠ b⁻`.

**Step 3: ping-pong.** Put `f_n = a^n c`. Since `a⁺ ≠ c⁻¹a⁻`, these points have disjoint open neighbourhoods `A₊` and `A₋`. For all large `n`, `f_n` maps the complement of `A₋` into `A₊`: `c` maps it into the complement of a neighbourhood of `a⁻`. In the same way `f_n⁻¹ = c⁻¹a^{-n}` maps the complement of `A₊` into `A₋`. Choose `b ∈ H` of infinite order whose fixed points are different from `a⁺` and `c⁻¹a⁻`. After making `A₊`, `A₋` smaller there is a neighbourhood `B` of `{b⁺, b⁻}` that is disjoint from `A = A₊ ∪ A₋`. Fix `m` such that every power `b^{mk}`, `k ≠ 0`, maps the complement of `B` into `B`. By induction every power `f_n^k`, `k ≠ 0`, maps the complement of `A` into `A`. So `f_n^k` maps `B` into `A`, and `b^{mk}` maps `A` into `B`, for `k ≠ 0`. By the ping-pong lemma `⟨b^m, f_n⟩` is free of rank 2 for all large `n`.

**Step 4: a good `n`.** Let `Ĝ` be the closure of the image of `G` in the group of all permutations of the countable set `G/H`, with the topology of pointwise convergence, and `U` the stabilizer of the point `H` in `Ĝ`. The orbits of `H` are finite, so `U`, the closure of the image of `H`, is compact, and it is open. So `Ĝ` is a totally disconnected locally compact group. *An element `g ∈ G` has a positive power in `H` exactly if its image generates a relatively compact subgroup.* If the closure `C` of that subgroup is compact, then `C ∩ U` is open in `C` and has finite index, so some `g^k`, `k ≥ 1`, fixes the point `H`, and lies in `H`. The other direction is clear.

By a theorem of G. Willis (*Totally disconnected groups and proofs of conjectures of Hofmann and Mukherjea*, Bull. Austral. Math. Soc. 51 (1995), 489–494, Theorem 2) the elements that generate relatively compact subgroups form a closed set in such a group. The element `c` is not in it. The powers of `a` lie in the compact metrizable group `U`, so there are `n_j → ∞` with `a^{n_j} → 1`. Then `f_{n_j} → c`. So for large `j` the element `f_{n_j}` is not in the closed set, that is, it has no positive power in `H`.

Take `h = b^m` and `f = f_{n_j}` with `j` large. ∎

## The uses

**1.** `⟨x, y⟩` is free of rank 2 because `t ≥ 2` (Sanov's argument). `SL₂(Z)` is commensurated in `SL₂(Q)`. Let `K = ⟨x, y⟩`. The element `x^p = (1 2p+1; 0 1)` lies in `K ∩ SL₂(Z)`, and it has finite orbits on `SL₂(Q)/SL₂(Z)`. The trace of `xy` is `2 + t²`, of `p`-adic size `p²`. So `xy` has an eigenvalue of size `p²`, the trace of `(xy)^k` has size `p^{2k} > 1`, and no `(xy)^k`, `k ≥ 1`, is integral. So `K ∩ SL₂(Z)` has infinite index in `K`. By Theorem 1 it is not finitely generated.

**2.** Let `Γ` act on `T₁ × T₂` as stated. The property passes to subgroups, so we may assume that `Γ` does not exchange the two factors. Let `H` be the stabilizer of a vertex `v` of `T₂`. It is commensurated, since `T₂` is locally finite and connected. It acts properly and cocompactly on `T₁ × {v}`, so it is hyperbolic with the ends of `T₁` as boundary; these are infinitely many, so `H` is not virtually cyclic. `Γ` is finitely generated and acts on `T₂` with unbounded orbits. A finitely generated group that acts on a tree without a global fixed point contains an element that acts as a translation along a line, or inverts an edge (Serre); after subdividing the edges the second case is excluded. No positive power of a translation fixes `v`.

**3.** A normal subgroup is commensurated. An element of infinite order in `G/H` has no positive power in `H`.
