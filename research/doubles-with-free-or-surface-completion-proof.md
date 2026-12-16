---
rg: 2
id: doubles-with-free-or-surface-completion-proof
kind: route
title: The retraction onto F turns projectivity into surjectivity of restriction for all finite F-modules, and finitely presented modules over the group ring of a free group have finite quotients
target: doubles-with-free-or-surface-completion
requires: []
---

**Conventions.** For a group `D` and a `D`-module `V`, `Der(D,V)` is the group of maps `d : D -> V` with `d(gh) = d(g) + g d(h)`. Let `r : Γ_T -> F` be the homomorphism that is the identity on every copy of `F`. Every `F`-module is a `Γ_T`-module through `r`. `F` is free on `x_1,...,x_d`.

## Step 1. Restriction is onto

**Claim.** Suppose that the completion of `Γ_T` is projective. Let `e` be an edge of `T`, `H = H_e`, and `V` a finite `F`-module. Then the restriction `Der(F,V) -> Der(H,V)` is onto.

Let `δ` be in `Der(H,V)`. Let `F_0` be a normal subgroup of finite index in `F` that acts trivially on `V`. On `H ∩ F_0` the map `δ` is a homomorphism to the finite group `V`; let `H_2` be its kernel, of finite index in `H`. By the theorem of M. Hall, `H` is a free factor of a subgroup of finite index in `F`, so there is a subgroup of finite index in `F` whose intersection with `H` is `H_2`. So there is a normal subgroup `F_1` of finite index in `F`, contained in `F_0`, with `F_1 ∩ H` contained in `H_2`. Let `Q = F/F_1`, `φ : F -> Q` the projection, and `\bar H = φ(H)`. For `h` in `H` and `u` in `H ∩ F_1`, `δ(hu) = δ(h) + h δ(u) = δ(h)`. So `δ` comes from a derivation `\bar H -> V`, also called `δ`.

Let `E = V x| Q`, with elements `(v,q)`. The map `α : (v,h) -> (v + δ(h), h)` is an automorphism of its subgroup `E_H = V x| \bar H`. Let `Θ' = E *_{E_H} E`, where `z` in `E_H` in the first copy is identified with `α(z)` in the second copy. `α` is the identity on `V` and on the quotient `\bar H`. So `V` is a normal subgroup of `Θ'`, and `Θ'/V = Q *_{\bar H} Q =: Θ`, the double along the identity. An amalgam of two finite groups is residually finite, so `Θ'` has a normal subgroup `N` of finite index that meets the finite subset (first copy of `E`) ∪ (second copy of `E`) only in `1`. Let `M' = Θ'/N` and let `M = M'/V`, where `V` is identified with its image. `M` is a quotient of `Θ`, and `M' -> M` is a surjection of finite groups with kernel `V`. The two copies of `E` embed in `M'`, and the two copies of `Q` map to `M`; the preimage of the image of the `i`-th copy of `Q` in `M` is the `i`-th copy of `E`. The map from the `i`-th copy of `Q` to `M` is injective, because the kernel of `E -> M' -> M` is `V`.

Removing the edge `e` divides `T` into two trees `T_1`, `T_2`. Map `Γ_T` to `Θ` by sending `F_v` to the `i`-th copy of `Q` by `φ`, for `v` in `T_i`. This is compatible with all identifications. So we have a homomorphism `Γ_T -> Θ -> M`. By hypothesis it lifts to a homomorphism `λ : Γ_T -> M'`. Let `v_i` be the end of `e` in `T_i`. On `F_{v_i} = F` the map `λ` takes values in the `i`-th copy of `E` and lifts `φ`. So `λ(x) = (a_i(x), φ(x))` in the `i`-th copy, for `x` in `F`, with `a_i` in `Der(F,V)`. For `h` in `H` the two values agree in `M'`. The element `(a_1(h),φ(h))` of the first copy is identified with `(a_1(h) + δ(h), φ(h))` in the second copy, and the second copy embeds in `M'`. So `a_2(h) = a_1(h) + δ(h)`, and `δ` is the restriction of `a_2 - a_1`. This proves the claim.

**Without the hypothesis** the same construction, for the double `Γ = F *_H F`, proves the following. Let `V` be a finite `F`-module, and let `c(V)` be the cokernel of `Der(F,V) -> Der(H,V)`. Then there is an injective homomorphism from `c(V)` to `H^2(\hat Γ,V)`, the continuous cohomology of the completion.

Indeed, the Mayer--Vietoris sequence `H^1(F,V)^2 -> H^1(H,V) -> H^2(Γ,V)` of the amalgam gives an injective homomorphism `∂ : c(V) -> H^2(Γ,V)`, because both restriction maps have the same image, and inner derivations of `H` extend to `F`. For `δ` in `Der(H,V)`, `∂(δ)` is up to sign the class of the extension `V -> Γ_δ -> Γ` in which `Γ_δ` is the amalgam of two copies of `V x| F` along the automorphism `(v,h) -> (v+δ(h),h)` of `V x| H`. This extension is the pull-back of `V -> M' -> M` along `Γ -> M`. So `∂(δ)` lies in the image of `H^2(\hat Γ,V) -> H^2(Γ,V)`. This map is injective (Serre, *Galois cohomology*, I.2.6, Exercise 1). So `∂` gives the injective homomorphism.

## Step 2. A lemma on modules

Let `k` be a finite field and `Λ = k[F]`.

**Lemma.** Let `E` be a finitely presented right `Λ`-module and `U_0` a finite subset of `E`. There is a homomorphism from `E` to a finite `Λ`-module that is injective on `U_0`. In particular (take `U_0 = {0,u}` with `u != 0`), if `E != 0`, then `E` has a finite quotient that is not `0`.

*Proof.* This is M. Hall's argument for modules. Write `E = Λ^c / (R_1 Λ + ... + R_l Λ)`, with basis `e_1,...,e_c` of `Λ^c`. Choose a finite subset `S` of `F` that contains `1` and is closed under taking initial segments of reduced words, such that all `R_i`, and representatives of the elements of `U_0`, lie in the span of the `e_j s`, `s` in `S`. Let `U` be the image of this span in `E`, a finite set that contains `U_0`. For each generator `x = x_i` let `U_x = {u in U : ux in U}`. The map `u -> ux` is an injective linear map from the subspace `U_x` of `U` to `U`. Extend it to a linear automorphism `θ_x` of `U`; this is possible because `U` has finite dimension. Let `\tilde U` be the vector space `U` with the right action of `F` in which `x` acts as `θ_x`. Let `ψ : Λ^c -> \tilde U` be the homomorphism that sends `e_j` to its image `[e_j]` in `U`. For `s` in `S`, `ψ(e_j s) = [e_j s]`, by induction on the length of `s`: let `s = s' y` be reduced with `y = x` or `y = x^{-1}` for a generator `x`, and `s'` in `S`. Then `[e_j s']` and `[e_j s'] y = [e_j s]` are in `U`. If `y = x`, then `[e_j s']` is in `U_x`. If `y = x^{-1}`, then `[e_j s]` is in `U_x`, and `θ_x` sends it to `[e_j s']`. In both cases the claim for `s'` gives the claim for `s`. So `ψ(R_i)` is the image of `R_i` in `E`, which is `0`, and `ψ` defines a homomorphism `E -> \tilde U` that is the identity on `U`. QED

## Step 3. Item 1

Let the completion of `Γ_T` be projective and `H = H_e`. Take `k = F_p` for some prime `p`. Let `I_F` be the augmentation ideal of `Λ`, a free left module on `x_i - 1`. Let `h_1,...,h_c` be a basis of `H`, and `I_H` the augmentation ideal of `k[H]`. The left ideal `ΛI_H` is `Λ ⊗_{k[H]} I_H`, because `Λ` is a free right `k[H]`-module; so it is free on `h_j - 1`. For a left `Λ`-module `V`, `Der(F,V) = Hom_Λ(I_F,V)` and `Der(H,V) = Hom_Λ(ΛI_H,V)`, and restriction is induced by the inclusion of `ΛI_H` in `I_F`. Write `h_j - 1 = Σ_i A_{ji} (x_i - 1)` with `A_{ji}` in `Λ`. Then the restriction is the map `A : V^d -> V^c`.

Let `E = Λ^c / AΛ^d`, a finitely presented right `Λ`-module. Then `E ⊗_Λ V = V^c / A V^d = c(V)`. (1)

By Step 1 this is `0` for all finite left `Λ`-modules `V`. For a finite right `Λ`-module `W` with dual `W^* = Hom(W,k)`, `Hom_Λ(E,W)` is the dual of `E ⊗_Λ W^*`. (2)

So `E` has no finite quotient except `0`, and `E = 0` by the lemma. So there is a matrix `B` over `Λ` with `AB = 1`. The inclusion of `ΛI_H = Λ^c` in `I_F = Λ^d` is `u -> uA`, and `u -> uB` is a left inverse. So `ΛI_H` is a direct summand of `I_F`. Then `H` is a free factor of `F` (D. E. Cohen, *Groups of cohomological dimension one*, Lecture Notes in Math. 245, Theorem D, used for the same purpose by Jaikin-Zapirain in Proposition 5.2 of the paper cited in the claim). It also follows from a theorem of Dicks (quoted as Theorem 6.6 in https://arxiv.org/abs/2207.00912), applied to the derivation `g -> g - 1` from `F` to the projective module `I_F/ΛI_H`, whose kernel is `H`.

So all `H_e` are free factors of `F`. If `T` has one vertex, then `Γ_T = F`. Otherwise let `v` be a leaf, `e` its edge, `F = H_e * K_e`, and `T'` the tree without `v` and `e`. Then `Γ_T = Γ_{T'} *_{H_e} F_v = Γ_{T'} * K_e`. By induction `Γ_T` is free.

**Remark (a second proof if the completion of `F *_H F` is free).** Let it be free of rank `n`, and let `c` be the rank of `H`. By Step 1 with `V = F_p`, the restriction from `Hom(F,F_p)` to `Hom(H,F_p)` is onto, so `n = dim Hom(Γ,F_p) = 2d - c`. Let `M` be a finite group, and for `γ` in `Hom(H,M)` let `e(γ)` be the number of its extensions to `F`. Then `Σ_γ e(γ) = |M|^d` and `Σ_γ e(γ)^2 = |Hom(Γ,M)| = |M|^{2d-c}`. As there are `|M|^c` homomorphisms `γ`, this is equality in the inequality of Cauchy and Schwarz, so `e` is constant. So `H` is measure preserving in `F`, and it is a free factor by Theorem 1.4 of Puder and Parzanchevski (https://arxiv.org/abs/1202.3269).

## Step 4. Item 2

Let `Γ = F *_H F`, and let its completion be isomorphic to the completion `\hat S` of the group `S` of a closed surface of negative Euler characteristic. Take `k = F_2`, and let `E` be as in Step 3. By (1), by the second part of Step 1, and by duality, for every finite left `Λ`-module `V`

`dim E ⊗_Λ V = dim c(V) <= dim H^2(\hat Γ,V) = dim V_F`,

where `V_F` is the largest quotient of `V` with trivial action. The last equality holds because `S` is good (Serre, *Galois cohomology*, I.2.6, Exercise 2; Grunewald, Jaikin-Zapirain and Zalesskii, Duke Math. J. 144 (2008)), so that `H^2(\hat S,V) = H^2(S,V) = H_0(S,V)` for a finite `F_2[\hat S]`-module `V`, by Poincaré duality, which needs no orientation with coefficients of characteristic two; and the action of `\hat Γ` on `V` factors through the completion of `F`, onto which it maps. By (2), for every finite right `Λ`-module `W`

`dim Hom_Λ(E,W) <= dim W^F`, (3)

since the dual of `(W^*)_F` is `W^F`.

**`E` has dimension one.** If `E = 0`, then `Γ` is free, by the end of Step 3. Then `H^2(\hat Γ,F_2) = 0`, but `H^2(\hat S,F_2) = F_2`. So `E != 0`. Let `W != 0` be a finite quotient of `E`, with projection `π`. A simple quotient `W_1` of `W` has `W_1^F != 0` by (3), so it is the trivial module `F_2`. So there is a surjection `ε : E -> F_2`. For `w` in `W^F` let `ε_w : E -> W` be `x -> ε(x) w`. The map `w -> ε_w` from `W^F` to `Hom_Λ(E,W)` is injective, so by (3) it is an isomorphism, and `π = ε_w` for some `w`. As `π` is onto, `W` has dimension one. So every finite quotient of `E` has dimension at most one. By the lemma `E` embeds in the product of its finite quotients in such a way that every finite subset is mapped injectively to one of them. So `E` has two elements, and `E = F_2` with trivial action.

**`H` is cyclic.** So there is an exact sequence `Λ^d -> Λ^c -> F_2 -> 0` of right modules. The second map sends the basis to elements of `F_2` that are not all `0`. After a change of basis with coefficients in `F_2` it is the augmentation on the first coordinate and `0` on the others. So its kernel is the sum of the augmentation ideal, which is free of rank `d`, and `Λ^{c-1}`. A free module of rank `d + c - 1` is a quotient of `Λ^d`. Tensoring with the trivial module `F_2` gives `d + c - 1 <= d`, so `c <= 1`. If `c = 0`, then `Γ = F * F` is free, which was excluded. So `c = 1`.

**End.** (For cyclic `H` the group `Γ` has one defining relator, so the following also is a case of Theorem B of Jaikin-Zapirain and Morales, https://arxiv.org/abs/2312.12293.) `Γ` is the amalgam of two free groups along a cyclic subgroup. It is residually finite (G. Baumslag, *On the residual finiteness of generalised free products of nilpotent groups*, Trans. Amer. Math. Soc. 106 (1963), 193--209; here it also follows from M. Hall's theorem, since `H` is closed in the profinite topology of `F`, by mapping `Γ` to the doubles of finite quotients of `F`). It belongs to the class of groups with a finite abelian hierarchy in Definition 1.3 of Morales. If the surface is orientable, then `Γ` is isomorphic to `S` by his Theorem 11.2 (https://arxiv.org/abs/2211.12390).

If the surface is not orientable, let `S_0` be the subgroup of index two in `S` of its orientable double covering, and let `Γ_0` be the subgroup of index two in `Γ` whose completion corresponds to that of `S_0`. `Γ_0` acts on the Bass--Serre tree of `Γ` with free vertex groups and cyclic edge groups and with finite quotient, so it is in the class of Definition 1.3 too, and `Γ_0` is isomorphic to `S_0` by Theorem 11.2. `Γ` is torsion-free, because every finite subgroup of an amalgam is conjugate into a factor. A torsion-free group with a subgroup of finite index that is the group of a closed surface is the group of a closed surface (Zieschang; Eckmann and Müller). The groups of closed surfaces are determined by their abelianizations, and `Γ` and `S` have isomorphic abelianizations, because these are finitely generated with isomorphic completions. So `Γ` is isomorphic to `S`. QED
