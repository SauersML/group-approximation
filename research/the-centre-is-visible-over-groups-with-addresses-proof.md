---
rg: 2
id: the-centre-is-visible-over-groups-with-addresses-proof
kind: route
title: "Move the whole group along the centre in small steps and watch a loop around a hole of the base: its counter keeps running, so the base has not moved"
target: the-centre-is-visible-over-groups-with-addresses
requires:
  - holes-with-addresses-make-a-group-prime
  - wreath-products-over-infinite-groups-are-prime
artifacts: []
---
Notation, (Cone), (Prism) and (Push) are those of `holes-with-addresses-make-a-group-prime-proof`; "crossing addresses" is defined in `wreath-products-over-infinite-groups-are-prime`. Metrics are word metrics, invariant from the left. "Bounded" means: by a constant that does not depend on the points in question.

*Conventions for an extension.* Let `1 -> N -> E' -> K' -> 1` be exact, `p': E' -> K'` the projection. As generators of `K'` take the images of the generators of `E'`. Then `p'` does not increase distances. And for `u, v in E'` there is an `n in N` with `d(u, vn) = d(p'(u),p'(v))`: write `p'(v^(-1)u)` as a shortest word, let `y` be the same word in `E'`; then `u` lies in `v y N = v N y`, so `u = v n y` for some `n`, and `d(u,vn) = |y|`.

*Central steps.* If `c` is central in `E`, then `d(cx, x) = |x^(-1) c x| = |c|` for all `x in E`. This is all that is used of the centre in steps 1 and 2.

## Step 1. Loops can be lifted at one scale

*Let `N` be of type `FP_k` over `R`; for `k = 1` it is enough that `N` is finitely generated. Let `s_0` be given. There is an `s_1` such that for every `k`-cycle `z` of `T_(s_0)(K')` there is a `k`-cycle `z~` of `T_(s_1)(E')` with `p'_* z~ ~ z` at scale `s_1`.* The point is that `s_1` does not depend on `z`.

*Proof for `k = 1`.* Let `z = sum r_j (x_j, y_j)`. Choose `X_j in E'` over `x_j` and `u_j in E'` over `x_j^(-1) y_j` with `|u_j| <= s_0`. The boundary of the chain `sum r_j (X_j, X_j u_j)` is mapped to `∂z = 0`. So it is a combination of points whose coefficients add up to 0 on each coset of `N`. Two points of a coset `aN` are joined by a path with steps `(an, anb)`, where `b` is in a finite generating set of `N`. So we can subtract a combination of such steps and get a cycle `z~`. The steps are mapped to edges `(x,x) = ∂(x,x,x)`. So `p'_* z~ ~ z`.

*Proof for `k > 1`.* Let `P` be a resolution of `R` by free `R[K']`-modules, and `Q` one by free `R[N]`-modules with `Q_q` finitely generated for `q <= k`. By C. T. C. Wall (*Resolutions for extensions of groups*, 1961) there is a free `R[E']`-resolution `D` of `R` with `D_n = sum_(a+b=n) D_(a,b)`, where `D_(a,b)` has a basis that is the product of the bases of `P_a` and `Q_b`, with a differential that does not increase `a`, and a chain map `D -> P` that is 0 on `D_(a,b)` for `b > 0`, such that for fixed `a` the complex `D_(a,*)` is a resolution of `P_a`. (`K'` is of type `FP_k` by definition, so we can take `P_a` finitely generated for `a <= k`.) The part `D'` of `D` with `a <= k` is a subcomplex, and `D' -> P_(<=k)` is an isomorphism in homology. The `k`-th homology of `P_(<=k)` is the module of all `k`-cycles of `P`, as there are no chains of degree `k + 1`. So every `k`-cycle of `P` is the image of a `k`-cycle of `D'`, and `D'_k` is finitely generated. Now compare `P` and `D` with the chains of all tuples of `K'` and `E'` by equivariant chain maps and homotopies. In degrees up to `k` there are finitely many orbits of basis elements, so all scales are bounded. ∎

## Step 2. The main lemma

**Lemma.** *Let `N`, `E'`, `K'`, `p'` be as in part 1 of the theorem, `C` a finitely generated central subgroup of a finitely generated group `E`, and let `f: E -> E'` and `e: E' -> E` be coarsely Lipschitz with `f(e(x))` close to `x`. Then there is a `D` such that for all `c in C` and `x in E'`*

    d( p'(f(c e(x))), p'(x) ) <= D.

*Proof.* For `c in C` let `w_c: E' -> K'`, `w_c(x) = p'(f(c e(x)))`. As the multiplication by `c` from the left is an isometry, all `w_c` are coarsely Lipschitz with one constant `L`. If `b` is in a fixed finite generating set of `C`, then `c e(x)` and `cb e(x) = b (c e(x))` have distance `|b|`; so `w_c` and `w_(cb)` have bounded distance. And `w_1` has bounded distance from `p'`.

Let `s_0` belong to `K'` as in the definition of crossing addresses, and `s_1` as in step 1. By (Prism) there is a scale `s >= s_1`, which depends only on `L`, `s_1` and the bounds above, such that for every `k`-cycle `y` of `T_(s_1)(E')` and every `c in C`

    (w_c)_* y  ~  (w_1)_* y  ~  p'_* y      at scale s in K',

because `C` is connected by the steps `c -> cb`. *Now* take for this `s` and `n = 2` the sets `S_1, S_2`, the addresses `λ_1, λ_2` in them and the cycles `z_1, z_2`, and lift the cycles by step 1. We took `s >= s_1`, so `p'_* z_i~ ~ z_i` at scale `s`. Let `V_i` be the finite set of the vertices of `z_i~`.

Let `h in E'` and `g = p'(h)`. For `y = h z_i~` we get `(w_c)_*(h z_i~) ~ g p'_* z_i~ ~ g z_i`. So

    λ_i( g^(-1) (w_c)_*(h z_i~) ) = λ_i(z_i) != 0.

The vertices of the cycle `g^(-1) (w_c)_*(h z_i~)` lie in `g^(-1) w_c(h V_i)`. The diameter of this set is bounded, by a number that does not depend on `h` and `c`. As `λ_i` is an address in `S_i`, one of the vertices has bounded distance from `S_i`. The points `h` and `hv`, `v in V_i`, have distance `|v|`. So `g^(-1) w_c(h)` has bounded distance from `S_1` and from `S_2`. Such points form a bounded set. So `d(w_c(h), g)` is bounded. ∎

**Part 1 of the theorem.** Let `e` be a quasi-inverse of `f`, `a in E`, `x = f(a)`. Then `c a` and `c e(x)` have the distance `d(a, e(f(a)))`, which is bounded. So `p'(f(ca))` is close to `p'(f(c e(x)))`, and by the lemma to `p'(x) = p'(f(a))`. By the convention on extensions `f(ca)` is at bounded distance from `f(a)N`. And `Ca = aC`. ∎

## Step 3. Central extensions

**Part 2.** Let `p: E -> K` be the other projection, and `e` a quasi-inverse of `f`. By part 1 for `f` and for `e`, `f(aC)` lies in a bounded neighbourhood of `f(a)C'`, and `e(f(a)C')` in one of `e(f(a))C`, so in one of `aC`. Apply `f` to the last statement: `f(a)C'` lies in a bounded neighbourhood of `f(aC)`. So the two sets have bounded Hausdorff distance.

For `x in K` choose `x^ in E` over `x`, and let `g(x) = p'(f(x^))`. For every `a in E` over `x` the point `p'(f(a))` is close to `g(x)`. Neighbours in `K` have neighbours over them in `E`, so `g` is coarsely Lipschitz. Let `g'` be defined in the same way from `e`. Then `g'(g(x))` is close to `p(e(f(x^)))`, so to `x`, and the same for `g g'`. So `g` is a quasi-isometry.

Finally, for `c in C` choose `c' in C'` with `f(c)` close to `f(1)c'`. This gives a coarse equivalence of `C` and `C'` with the metrics of `E` and `E'`. On a finitely generated abelian group any two proper left-invariant metrics are coarsely equivalent. So `C` and `C'` have the same asymptotic dimension, which is the rank. ∎

**The distortion in part 3.** For `a in E` let `φ_a: Z -> Z` be a function with `f(a t^n)` close to `f(a) t'^(φ_a(n))`, uniformly in `a` and `n`. Then `|t'^(φ_a(n+1) - φ_a(n))|` is bounded, so `φ_a(n+1) - φ_a(n)` is bounded, as balls in `E'` are finite. In the same way let `e(f(a) t'^m)` be close to `a t^(ψ(m))`; `ψ` has bounded steps, too. Then `a t^(ψ(φ_a(n)))` is close to `e(f(a t^n))`, so to `a t^n`, and `ψ(φ_a(n)) - n` is bounded. So with a constant `B`

    (1)   |n - m| / B - B  <=  |φ_a(n) - φ_a(m)|  <=  B |n - m|,

with the same `B` for all `a`. If `|t^n| <= l`, then `f(t^n)` and `f(1)` have distance at most `Bl + B` (enlarge `B`), so `|t'^(φ_1(n) - φ_1(0))| <= Bl + B'`. By (1) `Delta(l) <= B Delta'(Bl + B') + B^2`. The same holds with `E` and `E'` exchanged. ∎

## Step 4. The twist

Let `S` be the generators of `K`, and `s^` in `E` the generator over `s in S`. For a closed walk `w` with the labels `s_1,...,s_l` (generators or inverses) `s^_1 ... s^_l = t^(h(w))`. As `t` is central, `h` is additive for walks with the same base point and does not change under conjugation, or under free reduction. So `h` is a homomorphism from the group `Z_1` of integral 1-cycles of the Cayley graph to `Z`. For a map `g: K -> K'` choose a shortest path from `g(x)` to `g(xs)` for each edge, and for the reversed edge the reversed path. So each walk `w` has an image `g(w)`, with `|g(w)| <= B|w|` if `g` is coarsely Lipschitz. The *lift* of a walk that starts at `b_0 in E'` uses the generators over the labels.

**From a quasi-isometry to the numbers.** Let `f: E -> E'` be a quasi-isometry, `g` as in part 2. Let `w = (x_0, ..., x_l)`, `l >= 1`, be a closed walk in `K`, `a_0` over `x_0`, and `a_0, ..., a_l = a_0 t^(h(w))` the lift. Let `n in Z` and `y_j = f(a_j t^n)`. Then `d(y_(j-1),y_j)` is bounded, and `p'(y_j)` is close to `g(x_j)`. Choose `b_0` over `g(x_0)` close to `y_0`, and lift `g(w)` with start `b_0`; let `b_j` be the point over `g(x_j)`. So `b_l = b_0 t'^(h'(g(w)))`, and `d(b_(j-1),b_j)` is bounded. Choose `e_j in Z` with `b_j` close to `y_j t'^(e_j)`, `e_0 = 0`. The points `y_j t'^(e_(j-1))`, `y_(j-1) t'^(e_(j-1))`, `b_(j-1)`, `b_j`, `y_j t'^(e_j)` have bounded distances, one after the other. So `|t'^(e_j - e_(j-1))|` is bounded, so `|e_j - e_(j-1)|` is, and `|e_l| <= Bl`. Now `y_0` is close to `f(a_0) t'^(φ(n))` and `y_l` to `f(a_0) t'^(φ(n+h(w)))`, where `φ = φ_(a_0)`. So `b_0 t'^(h'(g(w)))` is close to `f(a_0) t'^(φ(n) + h'(g(w)))` and to `f(a_0) t'^(φ(n + h(w)) + e_l)`, and with a constant `B`

    (2)   | φ(n + h(w)) - φ(n) - h'(g(w)) | <= B|w|      for all n.

Let `λ` be a limit point of the bounded sequence `φ_1(n)/n`, `n -> ∞`, say for `n_i -> ∞`. By (1) `λ != 0`. For each `a in E` the points `a t^n` and `t^n` have distance `|a|`, for all `n`. So `φ_a - φ_1` is bounded (by a number that depends on `a`), and `λ` is also the limit of `φ_a(n_i)/n_i`. If `h = h(w) > 0`, write `n_i = m_i h + r_i`, `0 <= r_i < h`. By (2), used `m_i` times, `|φ(n_i) - φ(r_i) - m_i h'(g(w))| <= m_i B|w|`. Divide by `m_i` and let `i -> ∞`:

    | λ h(w) - h'(g(w)) | <= B|w|.

If `h(w) < 0`, take the reversed walk. If `h(w) = 0`, this is (2). The constant `B` does not depend on `w`.

**From the numbers to a quasi-isometry.** This direction is due to Whyte. Let `g: K -> K'` be a quasi-isometry and `|h'(g(w)) - λ h(w)| <= B|w|` for all closed walks. The function `θ(w) = h'(g(w)) - λ h(w)` is a homomorphism `Z_1 -> R`. Every integral cycle `z` is a sum of closed walks whose lengths add up to the norm `|z|_1`, the sum of the absolute values of the coefficients. So `|θ(z)| <= B|z|_1`; this then holds for rational and for real cycles. By the theorem of Hahn and Banach `θ` extends to a linear function `ψ` on all finite real 1-chains with `|ψ(z)| <= B|z|_1`.

Fix `b_0` over `g(1)`. For `a in E` choose a walk `w` from 1 to `p(a)`. Let `w^` be the end of its lift with start 1, so `a = w^ t^n`; and let `b_w` be the end of the lift of `g(w)` with start `b_0`. Put

    F(a) = b_w t'^[λ n - ψ(w)],      [ ] the integral part.

This does not depend on `w`: for another walk `v`, let `h` and `h'` be the numbers of the closed walk `w v^(-1)` and of its image. Then `w^ = v^ t^h`, `b_w = b_v t'^(h')`, and `a = v^ t^(n+h)`. And `λ(n+h) - ψ(v) = λ n - ψ(w) + λ h + θ(w v^(-1)) = λ n - ψ(w) + h'`, where `h'` is an integer. `F` lies over `g`. It is coarsely Lipschitz: for the step from `a` to `a s^` add `s` to `w`; then `b_w` moves by a bounded distance and `ψ(w)` changes by at most `B`. A step by `t` changes the exponent by at most `|λ| + 1`. Moreover `F(a t^m) = F(a) t'^(λ m + O(1))`.

A quasi-inverse `g'` of `g` satisfies the same condition with `1/λ`: let `w'` be a closed walk in `K'`. The walks `g(g'(w'))` and `w'` are joined by a ladder of `|w'|` closed walks of bounded length, so `h'(g(g'(w'))) = h'(w') + O(|w'|)`. And `h'(g(g'(w'))) = λ h(g'(w')) + O(|w'|)`. So there is a coarsely Lipschitz map `F': E' -> E` over `g'` with `F'(b t'^m) = F'(b) t^(m/λ + O(1))`. As `F'F` lies over a map close to the identity, `F'(F(a))` is close to `a t^(κ(a))` for some `κ: E -> Z`. The steps of `κ` are bounded, because `F'F` and the identity are coarsely Lipschitz and balls are finite. And `κ(a t^m) - κ(a)` is bounded for all `m`, so we may choose `κ` to depend only on `p(a)`. Then `a -> a t^(κ(a))` is a bijection of `E` with inverse `a -> a t^(-κ(a))`, and both are Lipschitz. So `d(a,a') <= B' d(F(a),F(a')) + B'` for some `B'`. Finally each point of `E'` is close to the image of `F`, as this is true for `g`, and on a fibre the exponent `λ m + O(1)` has bounded gaps. So `F` is a quasi-isometry. ∎

## Step 5. Amenable groups

Let `f: E -> K x Z^r` be a quasi-isometry, where `E` is a central extension of `K` by `C = Z^r`. We write `C` additively, and `|c|` for the norm in `Z^r`. For a closed walk `w` in `K` let `h(w) in Z^r` be its shift in `E`, defined as in step 4.

*The centre is not distorted in `E`.* By part 2 there is a `φ: Z^r -> Z^r` such that `f(c)` is close to `f(1)φ(c)` for all `c in C`. As in step 3, `φ` and a corresponding map for the quasi-inverse have bounded steps, and so `φ` satisfies (1), with norms in place of absolute values. In `K x Z^r` the distance of `f(1)φ(c)` and `f(1)φ(0)` is `|φ(c) - φ(0)|`. So `|c|` is at most `B` times the length of `c` in `E`, plus `B`. The element `h(w)` of `E` is a product of `|w|` generators. So `|h(w)| <= B|w|` for all closed walks with at least one step, with a new constant `B`.

*A homomorphism.* Treat each of the `r` coordinates of `h` for itself. As in step 4, there is a linear function `ψ` on the 1-chains, bounded by `B` on edges, with `ψ(w) = h(w)` for closed walks. `K` acts on the edges from the left, and `h(xw) = h(w)`. Let `m` be a mean on the bounded functions on `K` that is invariant under translations from the right, and replace `ψ` by the function `e -> m(x -> ψ(xe))`. It is still bounded by `B` on edges, it is still `h(w)` on closed walks, and it has the same value on `e` and `ye` for all `y in K`. So it has one value `β(s)` on all edges with label `s`. Together the coordinates give a `β(s) in R^r`, and `s^ -> β(s)`, `c -> c` for `c in C` defines a homomorphism `E -> R^r`: every relation of `E` has the form `s^_1 ... s^_l = h(w)`, for a closed walk `w` with these labels, up to relations in `C` and the relations that say that `C` is central.

*The splitting.* This homomorphism is the identity on `C`. So `C` is embedded in the abelianization of `E` modulo torsion, a free abelian group of finite rank. So there is a homomorphism `χ: E -> Z^r` that is injective on `C`. The group `χ(C)` has finite index in `Z^r`, so `E_0 = χ^(-1)(χ(C))` has finite index in `E`. And `E_0 = ker χ x C`, as `C` is central. The projection maps `ker χ` isomorphically to a subgroup `K_0` of `K`, the image of `E_0`, which has finite index.

The other direction is clear, as `K_0 x Z^r` has finite index in `K x Z^r`. ∎

(The last two parts prove the amenable case of Theorem 5 of Frigerio and Sisto again.)

## Step 6. The examples

**Groups over `Z wr Z`.** Let `β` be the bilinear form on the free abelian group with basis `x_i`, `i in Z`, with `β(x_i,x_j) = alpha_(j-i)` for `i < j` and 0 otherwise. On the pairs `(u,m)`, `m in Z`, the product `(u,m)(v,n) = (u+v, m+n+β(u,v))` defines a group in which `t = (0,1)` is central and `[x_i,x_j] = t^(alpha_(j-i))` for `i < j`. The shift `x_i -> x_(i+1)` preserves `β`, so it gives an automorphism. `E_alpha` is the semidirect product with `<s> = Z`. So `E_alpha/<t> = Z wr Z`; as this group has trivial centre, the centre of `E_alpha` is `<t>`.

*The distortion.* Let `M(l) = max_(1 <= n <= l) |alpha_n|`. Let a word of length `l` in `x_0, s, t` be equal to `t^m`. Move all letters `s` and `t` to the end. We get a product of `r <= l` factors `x_(i_a)^(ε_a)` with `|i_a - i_b| <= l`, times a power `t^q`, `|q| <= l`; the power of `s` is 0. By the formula for the product `m = q + sum_(a<b) ε_a ε_b β(x_(i_a), x_(i_b))`, plus the terms for the letters `x_i^(-1) = (-x_i, 0)`, which are 0 because `β(x_i,x_i) = 0`. So `|m| <= l + l^2 M(l)`. On the other hand, for `n <= l` the commutator `[x_0^l, x_n^l] = t^(l^2 alpha_n)` has length at most `4l + 4n <= 8l`, as `x_n^l = s^n x_0^l s^(-n)`. So

    l^2 M(l) <= Delta(8l),      Delta(l) <= l^2 M(l) + l.

*Continuum many.* Let `n_k = k!`. For a set `P` of natural numbers let `alpha^P_(n_k) = 2^(n_k)` for `k in P`, and let all other entries be 0. Let the groups for `P` and `P'` be quasi-isometric, and `k in P \ P'`. By part 3 `n_k^2 2^(n_k) <= Delta_P(8 n_k) <= B Delta_(P')(8B n_k + B) + B`. For large `k` we have `8B n_k + B < n_(k+1)`, so the right side is at most `B' n_k^2 2^(n_(k-1))` with a new constant. This is false for large `k`. So `P \ P'` is finite, and so is `P' \ P`. There are continuum many sets of natural numbers such that any two of them have an infinite difference in one direction or the other. ∎

*The product.* If `alpha_n != 0`, then `t^(l^2 alpha_n)` has length at most `4l + 4n`. So `|t^m|` is not at least `c m - 1/c` for any `c > 0`. In `Z x (Z wr Z)` the centre is not distorted. So by part 3 the groups are not quasi-isometric. (Step 5 gives the same: `t^(alpha_n)` is a commutator, so the image of `t` in the abelianization of `E_alpha` has finite order.)

**Permutational wreath products.** In `E = A wr_(H/N) H` the group `H` permutes the lamps through its action on `H/N`. So `N` commutes with all lamps, and with `H`. The quotient is `A wr (H/N)`, and it has crossing addresses, as `H/N` is infinite. So the first statement is part 2. For `H = Heis` the centre is generated by a commutator of `H`. So its image in the abelianization of `E` is trivial. By step 5 `t` would have infinite order there if `E` were quasi-isometric to `(A wr Z^2) x Z`. So it is not. ∎

**As many shapes as before.** By part 4 of the theorem in `holes-with-addresses-make-a-group-prime`, which holds for crossing addresses by `wreath-products-over-infinite-groups-are-prime`, `X -> G x X` is a reduction of quasi-isometry of all finitely generated groups to quasi-isometry of the groups `G x X`. It is given by a Borel function of the presentations. ∎

## Used without proof

For `k > 1` in step 1, Wall's resolution. In step 4 the theorem of Hahn and Banach, and in step 5 an invariant mean on `K`. Everything else is proved here or on the pages named above.
