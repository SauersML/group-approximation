---
rg: 2
id: one-fp-group-tests-the-novikov-conjecture-proof
kind: route
title: "Write a counterexample as a homology class, multiply by a 3-torus, and embed all finitely presented groups at once"
target: one-fp-group-tests-the-novikov-conjecture
requires: [higman-embedding-keeps-homology-above-degree-two]
---

**The defect class.** Let `f: M → N` be an orientation preserving homotopy equivalence of closed connected oriented smooth manifolds and `v: N → BG` a map. Put

    δ(f, v) = v_*( f_*(L(M) ∩ [M]) − L(N) ∩ [N] ) ∈ H_*(BG; Q).

For `x ∈ H^k(BG; Q)` we have `sign_x(M, v∘f) − sign_x(N, v) = ⟨x, δ(f, v)⟩`. Since `H^k(BG; Q)` is the dual space of `H_k(BG; Q)`, the Novikov conjecture holds for `G` if and only if `δ(f, v) = 0` for all `f` and `v`. For a homomorphism `h: G → G'` clearly `δ(f, Bh∘v) = h_* δ(f, v)`.

**The group.** There are countably many finite presentations; list them recursively, and let `G_1, G_2, …` be the groups they present. Let `C` be the free product of all `G_i × Z^3`. It is recursively presented on countably many generators. Let `W` be the group that `higman-embedding-keeps-homology-above-degree-two` gives for `C`. Each `G_i × Z^3` is a retract of `C`, so

    H_n(G_i × Z^3; Q) → H_n(W; Q)   is injective for all i and all n ≥ 3.      (1)

**1 implies 2.** Suppose that the conjecture fails for some group `G`: there are `f: M → N` and `v: N → BG` with `δ(f, v) ≠ 0`.

- *Finitely presented.* `v` is homotopic to `Bh∘c`, where `c: N → Bπ_1(N)` is the classifying map and `h: π_1(N) → G` is induced by `v`. As `h_* δ(f, c) = δ(f, v) ≠ 0`, also `δ(f, c) ≠ 0`. `N` is compact, so `π_1(N)` is finitely presented, say `π_1(N) ≅ G_i`.
- *Degree at least 3.* Consider `f × id: M × T^3 → N × T^3` and `c × id: N × T^3 → B(G_i × Z^3)`. The tangent bundle of `T^3` is trivial, so `L(N × T^3) = L(N) × 1`, and the same for `M`. Hence `δ(f × id, c × id) = δ(f, c) × [T^3]`. This is not zero by the Künneth theorem, and it lies in degrees at least 3.
- *In `W`.* By (1) the image of this class in `H_*(W; Q)` is not zero. It is `δ(f × id, w)` for the composite `w: N × T^3 → B(G_i × Z^3) → BW`. So the conjecture fails for `W`.

**2 implies 1** is trivial. ∎

**Remark.** The proof uses only that `δ` is natural, that a counterexample lives on a compact space, and that it survives a product with a torus. No assembly map appears.
