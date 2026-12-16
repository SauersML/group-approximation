---
rg: 2
id: growth-rates-jump-also-with-torsion-proof
kind: route
title: "Remove generators that are not needed for the first L2-Betti number until their number is bounded, then use the bound for two steps; for the lemma, all Fox derivatives of the relations vanish, so the kernel is a perfect free group"
target: growth-rates-jump-also-with-torsion
requires: [enrichment-rate-betti-number-and-trees]
---

Notation as in the claim. All generating sets are finite, symmetric and do not contain 1. For a finite symmetric set `T ⊂ G` let `G_T` be the subgroup that it generates.

## 0. What we use

Let `U` be the ring of operators affiliated with the von Neumann algebra of `G`, and `dim` the dimension for `U`-modules. For a subgroup `H` let `Z(H)` be the module of the maps `c : H → U` with `c(gh) = c(g) + g·c(h)`. Then

> **(0)** `dim Z(H) = b(H) + 1 - 1/|H|`, with `1/|H| = 0` for infinite `H`

(Peterson and Thom, arXiv:0708.4327, Theorem 2.2 and the remark after it; the maps `g ↦ (g-1)ξ` form a module of dimension `1 - 1/|H|`). A cocycle is determined by its values on generators, `c(x⁻¹) = -x⁻¹c(x)`, and `U` has dimension 1.

From `enrichment-rate-betti-number-and-trees`, for an infinite group `H` with a generating set `T` of `t` elements:

> **(1)** `t ≥ 2 + 2b(H)`, *with equality if and only if the Cayley graph is a tree.*

> **(2)** `γ(H,T) ≥ 1 + 2b(H)` and `γ(H,T)² ≥ (1 + 2b(H))² + b(H)(t - 2 - 2b(H))/t³`.

If `T ⊂ S`, then `v(G,S) ≥ γ(G,S) ≥ γ(G_T,T)`: a finite set `K ⊂ G` is the disjoint union of its intersections with the cosets `gG_T`, and `K·B_S(r)` contains the disjoint union of the sets `(K ∩ gG_T)·B_T(r)`.

## 1. The theorem

Let `Y` be not a tree. Consider all symmetric subsets `T ⊂ S` such that `b(G_T) ≥ b` and the Cayley graph of `G_T` for `T` is not a tree. `S` is one of them. Let `T` be one that contains no smaller one, `t = |T|` and `b' = b(G_T)`. All these groups are infinite, because `b > 0`.

For `y ∈ T` let `T_y = T \ {y, y⁻¹}`. By the choice of `T` there are two possibilities for each `y`: (R) `b(G_{T_y}) < b`, or (R') `b(G_{T_y}) ≥ b` and the Cayley graph of `G_{T_y}` for `T_y` is a tree.

*If `b' > b`*, then `b' ≥ b + 1/M` and `γ(G,S) ≥ 1 + 2b' ≥ 1 + 2b + 2/M`. This is more than the theorem claims. So let `b' = b`.

*Case 1: some `y` satisfies (R').* Let `b'' = b(G_{T_y})`. If `b'' > b`, then in the same way `γ(G,S) ≥ 1 + 2b + 2/M`. If `b'' = b`, then by (1) `|T_y| = 2 + 2b`, so `t ≤ 4 + 2b`.

*Case 2: all `y` satisfy (R).* For each pair `{y, y⁻¹} ⊂ T` let `Z_y` be the module of all `c ∈ Z(G_T)` that vanish on `T_y`. It is the kernel of the restriction from `Z(G_T)` to `Z(G_{T_y})`. So by (0)

`dim Z_y ≥ b' - b(G_{T_y}) + 1/|G_{T_y}| - 1/|G_T| ≥ 1/M`.

The sum of the modules `Z_y` over all pairs is direct: if `Σ c_y = 0` with `c_y ∈ Z_y`, then evaluation at `y` gives `c_y(y) = 0`, so `c_y = 0`. So by (0) the number of pairs is at most `M(b+1)`, and `t ≤ 2M(b+1)`.

*The end.* In the cases that are left `b' = b` and `t ≤ N = 2M(b+1) + 2`. The number `t - 2 - 2b` is positive by (1), because the graph is not a tree, and it is a multiple of `1/M`. So by (2)

`γ(G,S)² ≥ (1+2b)² + b/(MN³) = (1+2b)² + b/(8M(M(b+1)+1)³)`. ∎

## 2. The lemma

Let `Γ = A * F`, where `F` is the free group with the basis `x_1, ..., x_m`, let `π : Γ → G` be the natural map and `N` its kernel. Let `Z(Γ)` be the module of the cocycles `Γ → U`, where `Γ` acts on `U` through `π`. Such a cocycle is given by its restriction to `A` and by arbitrary values at the `x_i`. So `Z(Γ) = Z(A) ⊕ U^m`, and `dim Z(Γ) = b(A) + 1 - 1/|A| + m`. Composition with `π` embeds `Z(G)` into `Z(Γ)`; the image consists of the cocycles that vanish on `N`. Since `G` is infinite, (0) gives `b(G) ≤ b(A) + m - 1/|A|`. If `N` is trivial, this is an equality.

Now let it be an equality. Then `dim Z(Γ)/Z(G) = 0`. Let `V ≅ U^m` be the module of the cocycles on `Γ` that vanish on `A`. For `w ∈ N` the evaluation `c ↦ c(w)` is a homomorphism of modules from `V` to `U` that vanishes on `V ∩ Z(G)`. (`U` acts on cocycles by multiplication from the right.) So its image is a finitely generated submodule of `U` of dimension 0, and this is 0. Now `c(w) = Σ_i (∂_iw)·c(x_i)`, where `∂_iw ∈ ZG` is the image of the Fox derivative of `w` with respect to `x_i` (with derivative 0 on `A`). Since the `c(x_i)` are arbitrary, `∂_iw = 0` for all `i` and all `w ∈ N`.

`Γ` acts on a tree `𝒯`, the Bass-Serre tree of `Γ` as a multiple HNN extension of `A` with trivial edge groups: the vertices are the cosets `gA`, and for each `g ∈ Γ` and each `i` there is an edge from `gA` to `gx_iA`. The stabilisers of the vertices are the conjugates of `A`. Since `π` is injective on `A`, `N` meets them trivially. So `N` acts freely on `𝒯`, it is a free group, and it is the fundamental group of the graph `𝒯/N`. The edges of `𝒯/N` are the pairs `(π(g), i)`, so the group of 1-chains of `𝒯/N` is `(ZG)^m`. The class of `w ∈ N` in `N/[N,N] = H_1(𝒯/N)` is a 1-cycle in this group, and its coordinates are `∂_iw`. There are no 2-cells, so the map from `H_1(𝒯/N)` to the 1-chains is injective. So `N = [N,N]`. A free group with this property is trivial. So `Γ = G`. ∎

## 3. The assumption

*Why the strong Atiyah conjecture gives the denominator.* Let `H` be a subgroup of `G` with generators `h_1, ..., h_d`. By (0) `b(H) + 1 - 1/|H|` is the dimension of the module of all `(c(h_1), ..., c(h_d)) ∈ U^d` that satisfy one linear equation with coefficients in `ZH` for each relation of `H`. Take the relations one after another. The dimensions of the modules for finitely many relations are multiples of `1/M` by the conjecture, and they do not increase, so from some point on they are constant. Each of these modules is the kernel of a matrix, so it is a direct summand of `U^d`. If one lies in another and has the same dimension, the complement is finitely generated, projective and of dimension 0, so it is 0. So from some point on the modules are equal, and they are the module for all relations. So `b(H) + 1 - 1/|H|` is a multiple of `1/M`, and so is `1/|H|` for finite `H`.
