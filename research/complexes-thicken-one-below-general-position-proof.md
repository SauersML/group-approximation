---
rg: 2
id: complexes-thicken-one-below-general-position-proof
kind: route
title: "Thicken the skeleton below the top; record the double points of the top attaching spheres in Wall's quadratic group; there the obstruction has order two and dies modulo 2; in dimension five clean the Whitney discs with copies of S^2 x S^2 whose second factors bound"
target: complexes-thicken-one-below-general-position
requires: []
---

Parts 1 and 2 follow X. Peng (hexagonmath.org 2612.02336, section "Saving one dimension in a thickening"). Part 3 is Peng's division by two, carried out for the self-intersection form.

**Notation.** `d = k - 1 ≥ 2`, `ε = (-1)^d`, `G = π_1(K)`, `Λ = Z[G]` with `g* = g^{-1}`; for matrices `*` includes the transpose. `K_0` is the `d`-skeleton, with `l` cells of dimension `d`. `K` has `m` cells of dimension `d+1`, with attaching maps `φ_1, ..., φ_m: S^d → K_0`. `P` is the boundary map from `(d+1)`-chains to `d`-chains of `K~`, a matrix with `l` rows and `m` columns over `Λ`. For square matrices write `A ~ B` if `A - B = X - εX*` for some `X`. So `X ~ εX*`.

## 1. The handlebody

Build a `(2d+1)`-manifold `W_0` with one `j`-handle for each `j`-cell of `K_0`, together with a homotopy equivalence `h: K_0 → W_0` and a framing of the stable tangent bundle. When `j`-handles are attached, `j ≤ d`, the manifold built so far has, relative to its boundary, only handles of index at least `2d + 1 - (j-1)`. So the attaching maps can be moved into the boundary, of dimension `2d`, and made embedded and disjoint there, since `2(j-1) < 2d`. Their normal bundles are stably trivial of rank `2d + 1 - j > j - 1`, so they are trivial. As `π_{j-1} SO(2d+1-j) → π_{j-1} SO` is onto (for `j = 1` read `O` instead of `SO`), the normal framing can be chosen so that the stable framing extends over the handle.

Let `Z` be the boundary of `W_0`. Relative to `Z`, `W_0` has only handles of index at least `d+1`. So `π_1(Z) = G`, and there is a map `s: K_0 → Z` that becomes homotopic to `h` in `W_0`.

*Framed immersions.* Let `a` be a class in `π_d(Z)`. By the theorem of Hirsch and Smale there is, up to regular homotopy, exactly one immersion `S^d × D^d → Z` in this class (and up to a reflection of `D^d`, which does not matter below) such that the stable framing of `W_0` extends over a `(d+1)`-handle attached with this framing (if the immersion is an embedding). We always use this one. It defines Wall's self-intersection number `μ(a)` in `Λ/{x - εx*}`, and with the intersection numbers `λ` with values in `Λ` it satisfies

**(1)** `λ(a, a) = μ(a) + εμ(a)*`,  `μ(a + b) = μ(a) + μ(b) + [λ(a, b)]`,  `μ(ag) = g* μ(a) g`.

(C. T. C. Wall, *Surgery on compact manifolds*, Chapter 5. In the first formula there is no Euler number, because the normal bundle is trivial.)

## 2. The spheres

Put `α_j = s φ_j` in `π_d(Z)`; in `W_0` it becomes `h φ_j`. Let `η_1, ..., η_l` be the belt spheres of the `d`-handles. They are disjoint, framed as products, and bound discs in `W_0`. With `λ(va, wb) = a* λ(v, w) b` and suitable orientations

**(2)** `λ(η, η) = 0`, `μ(η_i) = 0`, `λ(η, α) = P`, `Q := λ(α, α) = P* S` for some matrix `S`.

The product framing of a belt is the one of part 1, because it extends over the disc that the belt bounds. The third formula holds because the intersection number with a belt is the coefficient of the core of that handle. For the last one take dual cell decompositions of `Z`, make `s` cellular in one of them and represent the second copy of each `α_j` by a cycle `z_j` in the other. The intersection pairing is then defined on chains, and `α_i` is the image under `s` of the chain `Σ_r e_r P_{ri}`. So `Q_{ij} = Σ_r (P_{ri})* S_{rj}`, where `S_{rj}` is the pairing of `s(e_r)` with `z_j`.

Let `q` be the matrix over `Λ` with `q_jj` a representative of `μ(α_j)`, with `q_ij = λ(α_i, α_j)` for `i < j`, and with 0 for `i > j`. By (1), `Q = q + εq*`.

For a matrix `T` with `l` rows and `m` columns put `γ = α + ηT`. In `W_0` the class `γ_j` is still `h φ_j`, because the belts vanish there. By (1) and (2), the matrix `q + T*P` belongs to `γ` as `q` belongs to `α`: up to `~` it has the numbers `μ(γ_j)` on the diagonal, and `(q + T*P) + ε(q + T*P)* = λ(γ, γ)`. So:

**(3)** If `q + T*P ~ 0`, then `λ(γ, γ) = 0` and all `μ(γ_j) = 0`.

The class `o` of `q` in `M_m(Λ)/({X - εX*} + {T*P})` is the obstruction. It has order at most two: `2q = (q - εq*) + Q`, and `Q = εQ* = εS*P`.

## 3. The obstruction vanishes if the top cohomology vanishes modulo 2

`H_c^{d+1}(K~; Z/2)` is the cokernel of `P*` modulo 2. If it is zero, then `P*` is onto modulo 2, and since the target is free, `P` has a left inverse modulo 2. Let `L` be an integral lift of it. Put `C = LP` and `U = (I - C)/2`, an integral matrix. Then

`q - C*qC = 2qU + 2U*q - 4U*qU ~ 2(q + εq*)U - 2U*(q + εq*)U = 2(I - U)*QU = (I + C)*QU`.

Here `U*q ~ εq*U` and `2U*qU ~ U*qU + εU*q*U` were used. Two terms remain.

- `C*qC = (C*qL)P` has the form `T*P`.
- `(I + C)*QU = (P*S + P*L*Q)U = P*(S + L*Q)U ~ ε((S + L*Q)U)*P` has the form `T*P` as well.

So `o = 0`. Explicitly, `q + T*P ~ 0` for `T = -(L*q*C + ε(S + L*Q)U)`. ∎

## 4. The end for `d ≥ 3`

By (3), `γ_1, ..., γ_m` are framed immersed spheres in the `2d`-manifold `Z` with all `λ` and `μ` zero. By the Whitney trick (Wall, Chapter 5) they are regularly homotopic to disjoint framed embeddings. Attach `(d+1)`-handles along them. The attaching maps are homotopic in `W_0` to `h φ_j`, so the result `N` is homotopy equivalent to `K`. The stable framing extends. The boundary is not empty, because a closed orientable manifold of dimension `2d+1` has nonzero homology in this degree, and `K` has dimension `d + 1 < 2d + 1`. ∎

## 5. The end for `d = 2`

Now `Z` is a 4-manifold, and the Whitney trick is not available. The numbers `λ` and `μ` of the framed immersed 2-spheres `γ_j` are zero. So the double points can be put into pairs with equal labels in `G` and opposite signs. For each pair choose a Whitney circle, made of one arc in each of the two sheets. A finite set of disjoint arcs does not separate a sphere, so all these arcs can be chosen disjoint and away from the other double points. Because the labels agree, each circle is null-homotopic in `Z`. Let `r` be the number of pairs, and let `D_1, ..., D_r` be immersed discs with these boundaries, in general position to each other and to the `γ_j`.

*Framings.* The sheets give a framing of the normal bundle of `D_k` along its boundary. It extends over `D_k` if a certain integer is zero. Twisting `D_k` along its boundary changes this integer by `±1` and creates one intersection of the interior of `D_k` with one of the two sheets. So we can assume that all these framings extend. The interiors of the discs may still meet each other, themselves and the `γ_j`, in finitely many transverse points.

*Stabilizing.* Let `W_1` be `W_0` joined, along discs in the boundary, with `r` copies of `S² × D³`. Its boundary is `Z_1 = Z # r(S² × S²)`. The gluing takes place away from all spheres and discs. In the `k`-th copy let `A_k = S² × pt` and `B_k = pt × S²`. **The sphere `B_k` bounds `pt × D³` in `W_1`.** Replace `D_k` by its connected sum with `A_k`, along a tube. The normal bundle of `A_k` is trivial, so the framing condition remains true. Now `B_k` meets `D_k` in one point, transversally, and meets nothing else. There is a small disc `E_k` in `A_k` such that

**(4)** in the product neighbourhood `B_k × E_k`, the union of all the spheres and discs is just `pt × E_k`, and this is a part of `D_k`.

*Removing one intersection.* Let `x` be a point where the interior of some `D_k` meets another sheet `Σ`. Here `Σ` belongs to some `γ_j`, or to some `D_i` with `i ≠ k`, or to `D_k` itself. Choose an arc `u` in the interior of `D_k` from `x` to a point `(pt, p)` with `p` in `E_k`. It should avoid all other double points and the arcs of earlier steps; if `Σ` belongs to `D_k`, it should also avoid the second preimage of `x`. This is possible, since finitely many points and disjoint arcs in the interior do not separate a disc. Change `Σ` as follows: remove a small disc around `x`, add the boundary of a thin normal tube of `D_k` along `u`, and add the sphere `B_k × p` minus a small disc around `(pt, p)`. Then:

- The point `x` is gone and no new intersection appears: near `u` there is nothing except `D_k`, and by (4) the sphere `B_k × p` meets the old spheres and discs only in `(pt, p)`, which has been cut out.
- `Σ` belongs to a sphere or a disc, and this is again an immersed sphere or disc, with the same boundary.
- (4) holds again if `E_k` is replaced by a smaller disc that does not meet the arc `u`. (To avoid only the point `p` would not be enough, because the tube around `u` now runs through `B_k × E_k`.) Such a disc exists, because `u` is an arc.
- The normal Euler number of a `γ_j`, or the integer that measures the framing of a `D_i`, does not change, because the normal bundle of `B_k × p` is trivial.
- If `Σ` belongs to `γ_j`, then the class of `γ_j` changes by a translate of `±B_k`. This becomes zero in `W_1`. **So in `W_1` the class of `γ_j` is still `h φ_j`.**
- The double points of the `γ_j` with each other and with themselves, and the Whitney circles, are unchanged.

After finitely many steps the discs are embedded and disjoint, their interiors do not meet the `γ_j`, and their framings extend. So the Whitney move along each of them can be carried out. It removes the two double points and creates none. In the end `γ_1, ..., γ_m` are disjoint embedded 2-spheres in `Z_1`. A Whitney move is a regular homotopy, so their normal bundles are still trivial, and the framing is unique, because `π_2 SO(2) = 0`.

*The manifold.* Attach 3-handles to `W_1` along `γ_1, ..., γ_m`. `W_1` is homotopy equivalent to `K_0` with `r` spheres `S²` attached at a point, and the attaching maps are homotopic there to the `φ_j`. So the result is homotopy equivalent to `K` with `r` spheres `S²` attached. The stable framing extends because `π_2 SO = 0`. The boundary is not empty, as in part 4. ∎
