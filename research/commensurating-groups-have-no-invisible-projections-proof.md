---
rg: 2
id: commensurating-groups-have-no-invisible-projections-proof
kind: route
title: "One rotation for each point of the set; they commute, so the path of unitary representations from the regular one to the trivial one can be written down at once"
target: commensurating-groups-have-no-invisible-projections
requires:
  - tree-groups-have-no-regular-invisible-projections
---

Of the page in `requires` only steps 4 to 6 of its proof are used, in step 5 here. They derive parts 2 and 3 from part 1, for any countable group.

**1. The space.** Let `Y` be the set of all `B ⊆ X` with `B Δ A` finite. By (a), `gB Δ A ⊆ g(B Δ A) ∪ (gA Δ A)` is finite for `B` in `Y`, so `G` acts on `Y`. Let `L` be the representation of `G` on `ℓ²(Y)`, `L(g) δ_B = δ_(gB)`.

**2. The rotations.** Let `t` be in `[0,1]` and `a = tπ/2`. For `x` in `X` let `ρ_x` be the unitary operator on `ℓ²(Y)` with

    ρ_x δ_D = cos(a) δ_D + sin(a) δ_(D ∪ x),      ρ_x δ_(D ∪ x) = cos(a) δ_(D ∪ x) - sin(a) δ_D

for all `D` in `Y` that do not contain `x`. It turns each of the planes of `δ_D, δ_(D ∪ x)` by the angle `a`. For `x ≠ y` the operators `ρ_x` and `ρ_y` commute, because they act on two different coordinates of `D`. And `L(g) ρ_x L(g)^-1 = ρ_(gx)`.

For `B, C` in `Y` let

    c_t(B,C) = ∏ ρ_x^(1_B(x) - 1_C(x)),

a product over the finite set `B Δ C`, with `1_B` the indicator function of `B`. The exponents add up, so `c_t(B,C) c_t(C,D) = c_t(B,D)`. Also `L(g) c_t(B,C) L(g)^-1 = c_t(gB,gC)`.

**3. The path.** Put `R_t(g) = c_t(A,gA) L(g)`. Then

    R_t(g) R_t(h) = c_t(A,gA) c_t(gA,ghA) L(gh) = R_t(gh),

so `R_t` is a unitary representation of `G` on `ℓ²(Y)`.
- For fixed `g` it is norm continuous in `t`: it is a finite product, and each `ρ_x` depends on `t` continuously in the operator norm.
- `R_0 = L`.
- `R_1` contains the trivial representation. For `t = 1` the operator `ρ_x` carries `δ_D` to `δ_(D ∪ x)` if `x` is not in `D`, and `ρ_x^-1` carries it back. So `c_1(B,C) δ_C = δ_B`: the points of `B` outside `C` are added, and those of `C` outside `B` are removed. Hence `R_1(g) δ_A = c_1(A,gA) δ_(gA) = δ_A`.

**4. Part 1.** `L` is the direct sum of the representations on `ℓ²(G/S)` for stabilizers `S` of points of `Y`, and these are amenable by (b). For a finite nonempty `F ⊆ S` let `ξ_F` in `ℓ²(G)` be `|F|^(-1/2)` times its indicator function. Then `<λ(g) ξ_F, ξ_F> = |gF ∩ F| / |F|` is 0 for `g` outside `S`, and along a Følner sequence of `S` it tends to 1 for `g` in `S`. So `ℓ²(G/S)` is weakly contained in `λ`, and so is `L`.

Now let `λ(r) = 0`, and let `σ` be any unitary representation of `G`. As `σ ⊗ R_t` is unitary, it extends to `C*(G)` with norm at most 1, and `t ↦ (σ ⊗ R_t)(r)` is a norm continuous path of projections: this is clear for elements of the group ring, and it passes to norm limits. At `t = 0` the representation `σ ⊗ L` is weakly contained in `σ ⊗ λ`, a multiple of `λ` (Fell), so the path begins at 0. Projections at distance below 1 are both 0 or both not 0, so the whole path is 0. As `σ` is contained in `σ ⊗ R_1`, also `σ(r) = 0`. This holds for all `σ`, so `r = 0`.

**5. Parts 2 and 3** follow from part 1 as in steps 4, 5 and 6 of `tree-groups-have-no-regular-invisible-projections-proof`. These steps use nothing about the group except part 1.

**6. Part 4.** Let `r` be a projection in `M`, `v` in `M` with `v*v = r` and `vv* = r' ≤ r`, and `q = r - r'`. Let `τ` be the canonical trace on the reduced C*-algebra and its matrix algebras. Then `τ(λ(q)) = τ(λ(v*v)) - τ(λ(vv*)) = 0`. As `τ` is faithful there, `λ(q) = 0`, so `q = 0` by part 1.

**7. The condition for (b).** If `gB = B`, then `gA Δ A ⊆ g(A Δ B) ∪ (B Δ A)`, so `|gA Δ A| ≤ 2 |A Δ B|`. So if only finitely many `g` satisfy such a bound, the stabilizer of `B` is finite.

**8. Thompson's `V`.** Let `C` be the space of infinite words in 0 and 1, and for a finite word `w` let `s_w : C → C`, `s_w(x) = wx`. An element `g` of `V` is a homeomorphism of `C` for which there is a finite complete prefix code `D` such that `g(dx) = d'x` for `d` in `D` and all `x`. Let

    X = { v ∘ s_w : v in V, w a finite word },      A = { s_w : w a finite word },

with `V` acting by composition from the left. Call `w` *bad* for `g` if `g ∘ s_w` is not in `A`. Every word that begins with an element of `D` is good, so only finitely many words are bad, say `N(g)`. The set `gA \ A` has `N(g)` elements, and `A \ gA = g(g^-1 A \ A)` has `N(g^-1)`. This gives (a).

*Only finitely many `g` have `N(g) ≤ N`.* If `w` is good, so is every longer word that begins with `w`. So the bad words form a finite tree that contains the beginnings of all its words, and the shortest good words form a complete prefix code with `N(g) + 1` elements. `g` is determined by this code, by the code of their images, which has equally many elements, and by a bijection between them. For given `N(g)` there are only finitely many such codes and bijections.

So (a) and (b) hold for `V`, and with the same `X` and `A` for every subgroup.

**9. Cube complexes and trees.** Let `G` act properly on a CAT(0) cube complex, `o` a vertex, `X` the set of half-spaces, `A` those that contain `o`. Then `gA Δ A` consists of the half-spaces that contain exactly one of `o` and `go`, twice as many as the distance of `o` and `go` along edges. This is finite, and it is bounded for finitely many `g` only.

For finitely many trees let `X` be the disjoint union of their sets of half-trees, and `A` those that contain a base vertex in their tree. This gives (a) again. If `S` is the stabilizer of some `B` in `Y`, then by step 7 `S` has bounded orbits in every tree. So in each tree it fixes a vertex or the middle of an edge, and a subgroup of finite index in `S` fixes a vertex in each tree. If common stabilizers of vertices are amenable, so is `S`.

**10. The corollary.** Let `p` be a projection in `C*(G)`. Then `λ(p)` is 0 or 1, so `λ` sends `p` or `1 - p` to 0, and that one is 0 by part 1. Thompson's group `F` is torsion-free, and by step 8 and Hughes's Theorem 5.3 (see Sources) it is a-T-menable. So the Baum-Connes conjecture holds for it (Higson and Kasparov), and for a torsion-free group this implies that the reduced C*-algebra has no projections except 0 and 1.

QED

**Sources.** The sets `X` and `A` in step 8 are those of B. Hughes, *Local similarities and the Haagerup property*, with an appendix by D. S. Farley, Groups Geom. Dyn. 3 (2009), 299-315, arXiv:0804.0610, in other notation. Hughes takes classes `[f,B]` of embeddings `f` of balls `B`, and among them the classes of the inclusions; for `V` and the ball `B` of all words that begin with `w`, the class `[f,B]` corresponds to `f ∘ s_w`. An action with (a) for which only finitely many `g` have `|gA Δ A| ≤ N`, for every `N`, is called a *zipper action* there (Definition 5.1), and Example 6.6 names the one of `V`. Hughes calls the condition implicit in D. S. Farley, *Proper isometric actions of Thompson's groups on Hilbert space*, Int. Math. Res. Not. 2003, no. 45, 2409-2414. Step 8 is complete here. The path of steps 2 and 3 is that of E. Guentner and N. Higson, *Weak amenability of CAT(0)-cubical groups*, arXiv:math/0702568, Section 3, for the infinite cube with vertex set `Y`; they take `|z| < 1`, where `z = sin(tπ/2)`, and we add the end point `z = 1`. For trees it is due to M. Pimsner, *Cocycles on trees*, J. Operator Theory 17 (1987), 121-128, after P. Julg and A. Valette (J. Funct. Anal. 58 (1984), 194-215). The step from a path to projections in step 4 follows J. Cohen (J. Funct. Anal. 33 (1979), 211-216), M.-D. Choi (Pacific J. Math. 87 (1980), 41-48) and R. Ji and S. Pedersen (*Certain full group C\*-algebras without proper projections*, J. Operator Theory 24 (1990), 239-252). The papers of Julg and Valette, of Cohen and of Farley (2003) are cited through the others; we have not opened them. The facts on half-spaces in step 9 are standard (Sageev).
