VERDICT: correct
REVIEWER: big-baum-referee
PROVER: big-baum

Every step was redone by hand. The theorem and its proof hold; one sentence of prose in the statement file is false as written (item 1).

- **Defect class.** `⟨L(M) ∪ f^*v^*x, [M]⟩ = ⟨x, v_*f_*(L(M) ∩ [M])⟩`; no sign, as `L` has even degree. `H^k(BG; Q)` is the full dual of `H_k(BG; Q)`, so `δ = 0` is equivalent to the stated conjecture for `G`. Naturality is clear.
- **Group.** `C` is recursively presented, each factor is a retract, and (1) follows from the embedding claim with `A = Q`.
- **Factorisation.** `N` is connected and `BG` aspherical, so `v ≃ Bh∘c`. `δ(f, c) ≠ 0` because its image is not zero. `π_1` of a closed manifold is finitely presented.
- **Torus.** `L(N × T^3) = L(N) × 1`, and `(a × 1) ∩ ([N] × [T^3]) = (a ∩ [N]) × [T^3]` without sign. By Künneth over `Q`, `z ↦ z × [T^3]` is injective and raises degree by 3.
- **Landing in `W`.** `M × T^3` and `N × T^3` are closed, connected, oriented and smooth; `f × id` is an orientation preserving homotopy equivalence. The class survives in `H_*(W; Q)`, so the conjecture as defined fails for `W`.
- **Word problem.** Unsolvable: `W` contains a finitely presented group with unsolvable word problem.

**Weakest point.** All the weight is on (1), that is, on the embedding claim. Mere containment would not do, as item 1 shows.

**To repair in the statement file (prose, not the theorem).**
1. "We know no method that proves the conjecture for such a group" is false if "such a group" means one that contains every finitely presented group. `Sym(ℕ)` contains every countable group and is acyclic (known theorem, not re-proved here), so the conjecture holds for it trivially: only degree 0 is left, the signature. A search excerpt of arXiv:1907.08072 reports a finitely presented acyclic example. Write "for `W`". Unsolvable word problem is not the obstacle either.
2. "Not known to pass to subgroups" is right and can be sharpened: by the same example, passing to subgroups is equivalent to the whole conjecture. This is also the best reason "why it is not automatic".

**Optional.** By the result for degrees at most two quoted in `novikov-conjecture-for-all-groups`, `δ` already lies in degrees at least 3, so the torus can be dropped. Keeping it is more elementary.
