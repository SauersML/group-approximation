---
rg: 2
id: one-spiral-loop-settles-congruence-in-genus-0-and-1-proof
kind: route
title: Forget one puncture; what is left of a centralizer lies in the group of a hyperbolic 3-manifold, where centralizers are known
target: one-spiral-loop-settles-congruence-in-genus-0-and-1
requires: []
---

Notation as in the claim. `C(H)` is the kernel of `H^ -> Out(pi^)` for `H <= Out(pi)`. The preparations (1.1) to (1.4) of `csp-for-mcgs-is-conjugacy-in-finite-quotients-proof` hold for punctured surfaces with the same proof: `pi` is finitely generated, `pi^` has trivial centre, and `Out(pi)` is separated by the finite quotients of `pi` (Grossman). In particular:

- (P1) if `1 -> N -> G -> R -> 1` is exact with `N` finitely generated and `N^` centre-free, then `1 -> N^ -> G^ -> R^ -> 1` is exact;
- (P2) `H` has the congruence subgroup property if and only if `C(H) = 1`; if `H_1` is a congruence subgroup of finite index in `H`, then `C(H) = C(H_1)`, because `C(H)` lies in the closure of every congruence subgroup;
- (P3) `C(H)` is isomorphic to the centralizer of `pi^` in `Gamma_H^`, by projection.

## 0. If one loop is alone

Let `a` be alone for `S`. The centralizer of `pi^` in `Q(S,x)^` lies in the centralizer of `a`, so in `<a>^`, so in `pi^`, whose centre is trivial. By (P3) `C(Q(S)) = 1`.

Let `Gamma` have finite index in `Q(S,x)`, `pi <= Gamma`, and let `a` and `f(a) = f a f^-1` be conjugate in all finite quotients of `Gamma`. Then `f a f^-1 = d a d^-1` with `d` in `Gamma^`, which is the closure of `Gamma`. So `f^-1 d` lies in `<a>^`, so in `Gamma^`, and `f` lies in `Gamma^` and in `Q(S,x)`, so in `Gamma`.

## 1. Forgetting a point

Let `G = Q(S,x)` and `R = Q(S',x)`. Forgetting `y` is a map `G -> R` with kernel `N = pi_1(S' - x, y)`, a free group of rank at least 2. It sends `a` to `a'`. Let `M` be the preimage of `<a'>` in `G`. As `a'` has infinite order, `M = N x| <a>`.

**(1a) `M` is the group of a hyperbolic 3-manifold of finite volume.** By Kra's theorem the push along a loop is pseudo-Anosov if and only if the loop fills. As `a'` fills `S'`, the push along `a'` is a pseudo-Anosov class of `S' - x`. The group `M` is the extension of `Z` by `N = pi_1(S' - x)` that belongs to this outer automorphism, so it is the group of its mapping torus, which is hyperbolic by Thurston. The torus is orientable, since the classes preserve the orientation.

**(1b) The centralizer of `a` in `M` is `<a>`.** `M` is torsion-free and discrete in `PSL_2(C)`. If `a` were parabolic, it would lie in the group `Z^2` of a cusp. Each cusp of the mapping torus comes from punctures of the fibre, so this group contains a nontrivial element `n` of `N` that is a power of a loop around a puncture `p` of `S' - x` (possibly `p = x`). As a mapping class of `S - x`, `n` is a nontrivial power of the Dehn twist about a curve `d` that encloses `y` and `p` only, and `d` is essential in `S - x`. As `a` commutes with `n`, the push along `a` preserves `d`. But `a` fills `S`, so its push is pseudo-Anosov by Kra, a contradiction. So `a` is loxodromic and its centralizer is infinite cyclic. It is mapped to `M/N = Z`, and `a` is mapped to a generator. So `a` generates it.

**(1c) The same in the profinite completion.** Compact orientable 3-manifolds have conjugacy separable groups (Hamilton, Wilton and Zalesskii). This holds for `M` and all its subgroups of finite index. By Lemma 2.2 of Boggi and Zalesskii the centralizer of `a` in `M^` is the closure of its centralizer in `M`, so it is `<a>^`.

**(1d) `M^` embeds in `G^`.** By (P1) `N^` embeds in `G^` with quotient `R^`. The closure of `<a'>` in `R^` lies in `pi_1(S',x)^`, which embeds in `R^`, and it is isomorphic to `Z^`, because cyclic subgroups of free and surface groups carry the full profinite topology. So the preimage in `G^` of `<a'>^` is an extension of `Z^` by `N^`, and it is `M^`.

**(1e) End.** Let `c` in `G^` commute with `a`. Its image in `R^` commutes with `a'`, so it lies in `<a'>^`, because `a'` is alone. So `c` lies in `M^`, and by (1c) in `<a>^`.

## 2. Genus 0

**(2a) Different winding numbers make a loop fill.** Let `a` be a loop on the sphere without `P`, `|P| = n >= 3`, with pairwise different winding numbers. Let `d` be a simple closed curve with at least two points of `P` on each side, and suppose that `a` is freely homotopic to a loop off `d`. One side of `d` does not meet this loop. The winding number is constant on it, but it contains two points of `P`, a contradiction. A loop near a puncture has equal winding numbers around all other punctures, and there are at least two of them.

**(2b) `n = 3`.** `Q(S)` is trivial, so `Q(S,x) = pi` is free of rank 2. If `x_1`, `x_2` are loops around the points with winding numbers 1 and 2, and the third point is taken as infinity, then `a` has the class `x_1 + 2 x_2` in the abelianization. It is not divisible, so `a` is not a proper power. The centralizer of `a` in the free profinite group `pi^` is the closure of its centralizer in `pi`, so it is `<a>^`.

**(2c) `n >= 4`.** Let `y` be the point with winding number `n-1`. The image `a'` of `a` has the winding numbers `0, ..., n-2` around the other points. By (2a) both loops fill, by induction `a'` is alone, and 1 applies.

## 3. Genus 1

`T = R^2/Z^2`, `T[2]` is the set of the four points with `2z = 0`, `T -> T/±1` is branched exactly there. Let `u` be a point outside `T[2]` with image `q`.

**(3a) A subgroup of finite index.** Let `P = Q(S_{0,5})`, where the five points are the four branch points and `q`. Each `f` in `P` lifts to `T`, because the covering belongs to the map that sends every loop around one branch point to 1 in `Z/2`. There is one lift that fixes `u`; it commutes with `-1`, so it fixes `-u`. Isotopies lift as well. So we get a homomorphism from `P` to the group `G` of mapping classes of `T` that fix `-u` and `u`. It is injective by Birman and Hilden. Its image has finite index, because every mapping class of the torus with two marked points commutes with the half turn that exchanges them. Now `G = Q(S,x)` for `S = T - {-u}` and `x = u`, and `Q(S) = SL_2(Z)`.

**(3b) Pushing `q` upstairs.** Let `w` be a loop at `q` in the sphere without the branch points with winding numbers 0, 1, 2, 3. Their sum is even, so `w` lifts to a closed loop `w~` at `u` in `T - T[2]`. The image in `G` of the push of `q` along `w` is the end of an isotopy `phi_t` of `T` with `phi_t(u) = w~(t)` and `phi_t(-u) = -w~(t)`. Let `psi_t(z) = phi_t(z) + w~(t) - u`. This is an isotopy with the same end, since `w~(1) = u`. It fixes `-u` and moves `u` along `2 w~(t) - u`. So the image is the push of `x = u` along the loop `a: t -> 2 w~(t) - u` in `T - {-u}`. After translation by `u` this is the loop of the claim. It avoids 0, because `w~` avoids `T[2]`.

The computation uses only that `w` lifts to a closed loop. So `P` contains the push along every loop of `T - {-u}` that lifts to a closed loop under `z -> 2z`, that is, every loop whose class in `H_1(T;Z/2)` is 0. In particular `r^2` lies in `P` for every `r` in `pi`.

**(3c) `a` commutes only with elements of `pi^`.** Let `c` in `G^` commute with `a`. By item 2 with `n = 4` the centralizer of `a` in the closure `P^` of `P` is `<a>^`, and `P^` has finite index in `G^`. So a power `c^m`, `m > 0`, lies in `<a>^`, and the image `c'` of `c` in `SL_2(Z)^` has finite order. It acts on the profinite completion of `H_1(T;Z)` and fixes the class of `a`. This class is `2[w~]`, and it is not 0: in the group `Z^2 x| {1,-1}` of the quotient `T/±1` a loop around the branch point `e` is the half turn `z -> 2e - z`; modulo `2Z^2` this group is abelian; so the class of `w~` modulo 2 is the sum of the vectors `2e` over the branch points `e` with odd winding number. These are two different points, so the sum is not 0. An element of finite order in `SL_2(Z_p)` that fixes a nonzero vector is unipotent, so it is 1. So `c'` acts trivially on `H_1`, and it lies in the closure of the subgroup of matrices that are 1 modulo 3. This subgroup is free, and its closure is its profinite completion, which has no torsion. So `c' = 1`, and `c` lies in `pi^`.

**(3d) `a` is alone.** Let `a = r^k`, `k >= 1`, where `r` in `pi` is not a proper power. The centralizer of `a` in the free profinite group `pi^` is `<r>^`. By (3b) `r^2` lies in `P`, and it commutes with `a`, so it lies in `<a>^` and in `pi`, so in `<a>`. So `k` is 1 or 2. Suppose `k = 2`. Then `r` does not lie in `P`, because otherwise it would lie in `<a>`. By (3a) `r` commutes with the half turn that exchanges `u` and `-u`, so it gives a mapping class of the sphere that fixes `q` and permutes the four branch points in a nontrivial way. It commutes with the push of `q` along `w`, so it fixes `w` as an element of the fundamental group. So the permutation preserves the winding numbers of `w`, up to a number added to all of them, which is 0 because the set of the four numbers stays the same. As they are different, the permutation is trivial, a contradiction. So `k = 1`, and by (3c) the centralizer of `a` in `G^` is `<a>^`. Also `a` fills: `w` fills by (2a), so its push is pseudo-Anosov by Kra, so its lift to `T` with the points `u` and `-u` is pseudo-Anosov, and this is the push along `a`. The congruence subgroup property follows from Section 0.

## 4. Symmetric mapping classes

Let `S` be closed of genus `g >= 2`, `i` a hyperelliptic involution, `w_1, ..., w_m` its fixed points, `m = 2g+2`, and `S_k = S - {w_1, ..., w_k}`. Let `E` be the group of classes of homeomorphisms of `S` that commute with `i` and fix each `w_j`, up to isotopies of this kind.

**(4a)** By Birman and Hilden `E` embeds in `Mod(S)` and in `Q(S_k)` for each `k`, and `E/<i> = Q(S_{0,m})`. The centralizer `H` of `i` in `Mod(S)` contains `E` as the subgroup that fixes each `w_j`. It is a congruence subgroup of `H`, since a class that acts trivially on `H_1(S;Z/2)` fixes each `w_j`. So by (P2) it is enough to prove `C(E) = 1`.

**(4b)** For each `k` let `L_k` be the closure of the image of `Q(S_k)` in `Out(pi_1(S_k)^)`. By Boggi, Corollary 4.7, the kernel of `L_{k+1} -> L_k` is `pi_1(S_k, w_{k+1})^`. Let `c` be in `C(E)`, and `c_k` its image in `L_k`, for `E^ -> L_k`. Then `c_0 = 1`, and all `c_k` commute with the image of `i`, because `i` is central in `E`. Suppose `c_k = 1`, `k < m`. Then `c_{k+1}` lies in `pi_1(S_k, w_{k+1})^` and is fixed by `i`, which acts on this group as the homeomorphism `i` with fixed point `w_{k+1}`. The group `W = pi_1(S_k, w_{k+1}) x| <i>` is the group of the quotient `S_k/i`, a sphere with cone points of order 2 and punctures. It is a Fuchsian group, and `i` is an elliptic element in it. The centralizer of `i` in `W` is the stabilizer of its fixed point in the hyperbolic plane, so it is `<i>`. `W` contains a finitely generated free group or a surface group with index 2. Such groups are good and of finite cohomological type, and both properties pass to `W` (Serre, *Galois Cohomology*, I.2.6). So by Theorem A of Boggi and Zalesskii, with `p = 2`, the centralizer of `i` in `W^` is the closure of its centralizer in `W`, so it is `<i>`. It meets `pi_1(S_k, w_{k+1})^` trivially, so `c_{k+1} = 1`. By induction `c_m = 1`.

**(4c)** So `c` acts trivially, up to inner automorphisms, on `U^`, `U = pi_1(S_m)`. Let `F` be the free group of the sphere without the `m` branch points. `U` has index 2 in `F`. `U` is the kernel of the map `F -> Z/2` that sends every loop around one branch point to 1, so every element of `Q(S_{0,m})` maps `U` to itself. For `e` in `E`, an automorphism of `F` that represents the image of `e` in `Q(S_{0,m})` restricts to `U` as an automorphism that represents `e` or `ei` in `Out(U)`, since the lifts of a homeomorphism of the sphere differ by `i`. By continuity the same holds for `E^`, `F^` and `U^`. Let `b` be an automorphism of `F^` that represents the image of `c`. As `c` acts trivially in `Out(U^)`, `b` restricts to `U^` as an inner automorphism or as one in the class of `i`, in both cases as conjugation by an element of `F^`. Change `b` by an inner automorphism of `F^`, so that it is trivial on `U^`. For `h` in `F^` and `v` in `U^` we have `h v h^-1 = b(h v h^-1) = b(h) v b(h)^-1`, so `h^-1 b(h)` commutes with `U^` and is trivial. So `b = 1`, and the image of `c` lies in `C(Q(S_{0,m}))`, which is trivial by item 2 and Section 0. So `c` lies in the kernel `<i>` of `E^ -> Q(S_{0,m})^`. As `i` acts as -1 on `H_1(S)`, `c = 1`.

**(4d)** For `g = 2` every mapping class commutes with `i` (Birman and Hilden), so `H = Mod(S)`.

## 5. Genus at least 3, and genus 2 with a marked point

Let `S` be closed of genus at least 3, and let `h` in `Mod(S)` commute with a subgroup of finite index. For every simple closed curve `b` this subgroup contains a power `t^m`, `m > 0`, of the Dehn twist `t` about `b`. So `t^m = h t^m h^-1` is the `m`-th power of the twist about `h(b)`, and `h(b) = b`. A mapping class of `S` that fixes every simple closed curve is trivial (Farb and Margalit, *A Primer on Mapping Class Groups*, Section 3.4; this is their proof that the centre of `Mod(S)` is trivial).

Let `h` in `Mod(S_{2,1}) = Mod(S_2, x)` commute with a subgroup of finite index. This group is contained in `Aut(pi)`, `pi = pi_1(S_2,x)`, and contains `pi` as the inner automorphisms. So `h` fixes every element of a subgroup of finite index in `pi`. For `v` in `pi` some power `v^m`, `m > 0`, lies there, so `h(v)^m = v^m`, and `h(v) = v`, because roots are unique in surface groups. So `h = 1`. QED
