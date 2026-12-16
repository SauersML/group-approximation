---
rg: 2
id: free-completion-smooth-representation-schemes-proof
kind: route
title: Finite rings see only the completion, so lifting and counting hold at all closed points; semicontinuity and flatness carry them to all fields
target: free-completion-smooth-representation-schemes
requires: []
---

**Conventions.** `P` is the profinite completion of `G`, and we fix an isomorphism of `P` with the free profinite group on `n` generators. Homomorphisms from `G` to a finite group are the same as continuous homomorphisms from `P` to it. So for a finite group `M` there are exactly `|M|^n` of them, and for a surjection `M' -> M` of finite groups every homomorphism `G -> M` lifts to `M'`. For a `G`-module `V`, `Z^1(G,V)` is the group of maps `d : G -> V` with `d(gh) = d(g) + g d(h)`. If `I` is the augmentation ideal of `Z[G]`, a left ideal, then `Z^1(G,V) = Hom_{Z[G]}(I,V)`. As `G` is finitely generated, so is `I`.

**(0) Finite modules.** Let `V` be a finite-dimensional representation of `G` over a finite field `k`. A map `d` lies in `Z^1(G,V)` if and only if `g -> (d(g),g)` is a homomorphism to `V x| Q` over `Q`, where `Q` is the image of `G` in `GL(V)`. Homomorphisms `P -> V x| Q` over the given map `P -> Q` correspond to arbitrary choices of lifts of the `n` free generators. So `|Z^1(G,V)| = |V|^n` and `dim_k Z^1(G,V) = n dim V`.

## 1. Item 1

Let `B` be the coordinate ring of `X_k` and `W = B^k` with the universal action of `G`. Let `W* = Hom_B(W,B)`, a right `G`-module by `(fg)(w) = f(gw)`, and let `N = W* ⊗_{Z[G]} I`, a finitely generated `B`-module. For a point `x` of `X_k` with residue field `κ` let `W_x = W ⊗_B κ`. Then

`Hom_B(N,κ) = Hom_{Z[G]}(I, Hom_B(W*,κ)) = Hom_{Z[G]}(I,W_x) = Z^1(G,W_x)`.

So `dim_κ Z^1(G,W_x) = dim_κ N ⊗_B κ`. This function of `x` is upper semicontinuous on `Spec B`, because `N` is finitely generated. `B` is finitely generated over `Z`, so the residue fields at its maximal ideals are finite, and every nonempty closed subset of `Spec B`, and every nonempty locally closed subset, contains a maximal ideal of `B` (`B` is a Jacobson ring). By (0) the function has the value `nk` at all maximal ideals. The set where it is at least `nk+1` is closed and contains no maximal ideal, so it is empty. The set where it is at most `nk-1` is open and contains no maximal ideal, so it is empty. So it is `nk` everywhere.

Let `V` be a representation of dimension `k` over a field `K`. It is given by a homomorphism `B -> K`, whose kernel is a point `x` with residue field `κ` contained in `K`, and `V = W_x ⊗_κ K`. As `W*` is free of finite rank over `B`, the identity above holds with `K` in place of `κ`, and `Z^1(G,V) = Hom_B(N,K) = Hom_κ(N ⊗_B κ, K)` has dimension `nk` over `K`. The formula for `H^1` follows, because the space of inner derivations has dimension `dim V - dim V^G`.

## 2. Item 2

**Counting.** `|X_k(A)| = |Hom(G,GL_k(A))| = |GL_k(A)|^n` for a finite ring `A`, since `GL_k(A)` is finite.

**Smoothness.** By the infinitesimal criterion (Stacks Project, Tag 02HY), `X_k -> Spec Z` is smooth if for every surjection `A' -> A` of Artinian local rings with kernel of square zero, of finite type over `Z`, every point of `X_k(A)` lifts to `X_k(A')`. The residue field of `A'` is then finitely generated as a ring, so it is finite, and `A` and `A'` are finite rings. `GL_k(A') -> GL_k(A)` is a surjection of finite groups, so homomorphisms from `G` lift.

**Relative dimension.** At a closed point `ρ` with residue field `κ`, the tangent space of the fibre is `Z^1(G,Ad ρ)`, where `Ad ρ` is the space of `k x k` matrices with the action by conjugation. By (0) its dimension is `n k^2`. As `X_k` is smooth, this is the relative dimension at `ρ`. The relative dimension is locally constant, and closed points are dense in every open set, so it is `n k^2` everywhere.

**Fibres in characteristic p.** Let `Y` be the fibre over the algebraic closure of `F_p`. It is nonempty (trivial representation), smooth, and all its components have dimension `n k^2`. Let `c` be their number and `q` a power of `p` such that all of them are defined over `F_q`. By the estimate of Lang and Weil, the number of points of `Y` over `F_{q^m}` is `c q^{m n k^2} (1 + o(1))` as `m` grows. By the count it is `|GL_k(F_{q^m})|^n = q^{m n k^2} (1 + o(1))`. So `c = 1`.

**Fibre in characteristic 0.** The number of geometric components of the fibre over `Q` equals that of the fibre over `F_p` for almost all `p` (EGA IV, 9.7.8). So it is `1`: the fibre over `Q` is nonempty, smooth and geometrically irreducible.

## 3. Item 3

`X_k` is flat over `Z`, so `B` is a subring of `B ⊗ Q`, which is a domain by 2. Let `g` in `G` be outside `N_k`. The closed subscheme `X_{k,g} = {ρ : ρ(g) = 1}` is defined by an ideal `J_g` of `B`, and `J_g != 0`, because some homomorphism `B -> K` gives a representation with `ρ(g) != 1`. So the image of `J_g` in `B ⊗ C` is not `0`, and `X_{k,g}(C)` is a proper Zariski closed subset of `X_k(C)`, which is irreducible by 2. `G` is countable, and an irreducible complex variety is not a union of countably many proper closed subsets. So there is `ρ` in `X_k(C)` with `ρ(g) != 1` for all `g` outside `N_k`. Its kernel is contained in `N_k`, and it contains `N_k` by definition. So `G/N_k` embeds in `GL_k(C)`.

## 4. Item 4

Let `n >= 2`. A subgroup `G_m` of index `m` in `G` has the open subgroup of index `m` of `P` as its completion, which is free profinite of rank `1 + m(n-1)`. So `b_1(G_m) = 1 + m(n-1)`.

Suppose that `χ : G -> Z` is onto and that `G` is an ascending HNN extension of a finitely generated group `B_0` with stable letter `t`, `χ(t) = 1`, `χ(B_0) = 0`; after replacing `χ` by `-χ` and `t` by `t^{-1}` if necessary, `ker χ` is the increasing union of the groups `t^i B_0 t^{-i}`, `i >= 0`. (If `ker χ` is finitely generated, take `B_0 = ker χ`.) Let `G_m = χ^{-1}(mZ)`. It is generated by `ker χ` and `t^m`, and `ker χ` is the union of the subgroups `t^{im} B_0 t^{-im}`. So `G_m` is generated by `B_0` and `t^m`, and `b_1(G_m)` is at most one more than the number of generators of `B_0`. This contradicts `b_1(G_m) = 1 + m(n-1)` for large `m`.

For the last sentence: `Sigma^1(G)` is an open subset of the character sphere, so if it is not empty, then it contains the class of a homomorphism `χ` from `G` onto `Z`. By Bieri, Neumann and Strebel (*A geometric invariant of discrete groups*, Invent. Math. 90 (1987), 451--477, Proposition 4.3), `G` is then an ascending HNN extension of a finitely generated subgroup of `ker χ`, with stable letter of value `1` or `-1` under `χ`. This was excluded.
