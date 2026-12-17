---
rg: 2
id: holes-with-addresses-make-a-group-prime-proof
kind: route
title: Walking around a hole together is walking around it one after the other, so the counter at the address runs for one person alone, and it goes on running wherever the others are
target: holes-with-addresses-make-a-group-prime
requires: []
artifacts: []
---
Notation as on the page of the claim. `C_j(T_s(G))` is the free `R`-module on the `(j+1)`-tuples with pairwise distances at most `s`. "`z ~ w` at scale `s`" means that `z - w` is a boundary in `T_s(G)`. We use three simple facts.

- **(Cone)** If the vertices of a `j`-cycle `z`, `j >= 1`, lie in a set `V`, then `z = ∂(v*z)` for `v in V`, where `v*(g_0,...,g_j) = (v,g_0,...,g_j)`. So `z ~ 0` at the scale `diam V`.
- **(Prism)** If `f, f': G -> G'` map tuples of `T_s(G)` to tuples of `T_(s')(G')` and `d(f(x),f'(x)) <= c` for all `x`, then `f_*z ~ f'_*z` at scale `s' + c` for every cycle `z` of `T_s(G)`, `z` of degree at least 1. (Use the tuples `(f(g_0),...,f(g_a),f'(g_a),...,f'(g_j))`.)
- **(Push)** A coarsely Lipschitz map with constant `L` maps `T_s` to `T_(Ls+L)`.

## Step 1. Together is one after the other

Chains are not normalized: tuples with repeated entries count as well.

**Lemma 1.** Let `G` be of type `FP_k` over `R`, `k >= 1`, and let `s >= 1` and `n` be given. There is a `t` such that for every `k`-cycle `z` of `T_s(G)` and every `x_0 in G`

    Δ_*z ~ Σ_l (ι_l)_* z   at scale t in G^n,

where `Δ(x) = (x,...,x)`, and `ι_l(x)` has `x` at the place `l` and `x_0` at all others.

*Proof.* Let `n = 2`. First we construct maps `h_j: C_j(T_s(G)) -> C_(j+1)(T_(t')(G))` for `0 <= j <= k`, with some `t'` that does not depend on `x_0`, such that `e = id - ∂h - h∂` satisfies `e_0(x) = x_0` for all `x`, and `e_j = 0` for `0 < j < k`. Let `h_0(x)` be a sum of edges of a path from `x_0` to `x`, so `∂h_0(x) = x - x_0`. If `h_0,...,h_(j-1)` are constructed and `0 < j < k`, then for a tuple `σ` of degree `j` the chain `σ - h∂σ` is a cycle: `∂(σ - h∂σ) = ∂σ - (∂σ - h∂∂σ - e∂σ) = e∂σ`, and this is 0 (for `j = 1` it is `x_0 - x_0`). As `G` is of type `FP_k`, it is a boundary at a larger scale that does not depend on `σ`. Choose `h_j(σ)` with this boundary. Put `h_k = 0`. Then `e_k(σ) = σ - h∂σ`, and `e_k(z) = z` for every `k`-cycle `z`.

Now let `C = C_*(T_s(G))`. The Alexander-Whitney map `a` and the shuffle map `b` between the chains of a product of simplicial sets and the tensor product of the chains are natural, and `ba` is naturally chain homotopic to the identity. So all these maps, and the homotopy, change a tuple into a combination of tuples with the same entries in each coordinate, and the scales stay bounded. So `Δ_*z ~ b(a(Δ_*z))`. Let `w = a(Δ_*z)`. It is a cycle of total degree `k` in `C ⊗ C`. The maps `id ⊗ id` and `e ⊗ e` are chain homotopic in total degrees up to `k`, by `h ⊗ id ± e ⊗ h`. So `w` and `(e ⊗ e)(w)` differ by a boundary, at a bounded scale. The part of `w` of bidegree `(0,k)` is the sum of the terms (first vertex of `σ`) `⊗ σ` with the coefficients of `z`. So `e ⊗ e` maps it to `x_0 ⊗ e_k(z) = x_0 ⊗ z`. In the same way the part of bidegree `(k,0)` goes to `z ⊗ x_0`. All other parts go to 0. And `b(x_0 ⊗ z) = (ι_2)_*z`, `b(z ⊗ x_0) = (ι_1)_*z`.

For `n > 2` apply the case `n - 1` in the first coordinate of `Δ_*z ~ (ι_1)_*z + (ι_2)_*z`, that is, apply the map `(x,y) -> (x,...,x,y)` and then the lemma for `n - 1`. ∎

## Step 2. The main lemma

**Lemma 2.** Let the holes of `G` have addresses, and let `L` and `n` be given. There is a `D` with this property. Let `X_1,...,X_n` be finitely generated groups, `X` their product, and `u_l: G -> X_l` and `F: X -> G` coarsely Lipschitz with constant `L`, such that `d(F(u_1(x),...,u_n(x)), x) <= L` for all `x in G`. Then for every `g in G` there is an `l` such that

    d(F(p), g) <= D   for all p in X with p_l = u_l(g).

*Proof.* For `p in X` let `F_(l,p): X_l -> G` be the map that puts its argument at the place `l` of `p` and applies `F`. Let `v_(l,p) = F_(l,p) u_l: G -> G`. *We claim that there is an `s >= s_0`, which depends only on `G`, `L`, `n`, such that*

    z ~ Σ_l (v_(l,p^l))_* z   at scale s

*for every `k`-cycle `z` of `T_(s_0)(G)` and all `p^1,...,p^n in X`.* First, `z ~ (F u Δ)_*z` by (Prism), where `u = u_1 x ... x u_n: G^n -> X`. By Lemma 1 and (Push) this is `~ Σ_l (F u ι_l)_*z`, and `F u ι_l = v_(l,p)` for `p = (u_1(x_0),...,u_n(x_0))`. Finally, if `p` and `p'` have distance 1, then `v_(l,p)` and `v_(l,p')` have distance at most `2L`, and by (Prism) `(v_(l,p))_*z ~ (v_(l,p'))_*z` at a scale that does not depend on `p`, `p'` or `z`. Any two points of `X` are joined by a path of such steps. So the class of `(v_(l,p))_*z` at this scale does not depend on `p`, however far one goes. (For lamplighter groups over `Z` this step is in Z. He's paper, with a winding number in place of the class.) This proves the claim.

Choose an address `λ` at this scale `s` and a `k`-cycle `z` of `T_(s_0)(G)` with `λ(z) != 0`. Let `V` be the finite set of its vertices, and `ρ` the largest length of an element of `V`. For `g in G` let `λ_g(w) = λ(g^-1 w)`. By the claim for `gz`,

    0 != λ(z) = λ_g(gz) = Σ_l λ_g((v_(l,p^l))_*(gz)).

Each summand is independent of `p^l`. So there is an `l` such that `λ_g((v_(l,p))_*(gz)) != 0` for all `p`. The cycle `(v_(l,p))_*(gz)` has its vertices in `v_(l,p)(gV)`, a set whose diameter is at most a constant that depends only on `L` and `ρ`. As `λ` is an address, this set contains a point whose distance from `g` is at most a constant. The point `v_(l,p)(g)` has bounded distance from the whole set `v_(l,p)(gV)`. So `d(v_(l,p)(g), g) <= D`. And `v_(l,p)(g) = F(p')`, where `p'` is `p` with `u_l(g)` at the place `l`. ∎

*Remark.* The factors `X_l` need not be groups. The proof only uses that any two of their points are joined by a path of steps of bounded length; then `D` depends on this bound too.

**Lemma 3 (the core).** *Let the holes of `G` have addresses; type `FP_k` is not needed. Let `v_p: G -> G`, for `p` in a connected network, be coarsely Lipschitz with constant `L`, let `d(v_p(x),v_(p')(x)) <= L` for all `x` if `p`, `p'` are neighbours, and `d(v_o(x),x) <= L` for all `x` and one point `o`. Then there is a `D`, which depends only on `G` and `L`, such that `d(v_p(g),g) <= D` for all `p` and all `g`.*

*Proof.* By (Prism) `z ~ (v_o)_*z`, and `(v_p)_*z ~ (v_(p'))_*z` for neighbours, for all `k`-cycles `z` of `T_(s_0)(G)`, at one scale `s` that depends only on `G` and `L`. So `z ~ (v_p)_*z` at scale `s` for all `p`. Take `λ` and `z` for this `s`, as above. Then `λ_g((v_p)_*(gz)) = λ_g(gz) = λ(z) != 0`. As in the proof of Lemma 2, `v_p(g)` is at bounded distance from `g`. ∎

(This lemma was pointed out by the AI agent deep-geometry. For lamplighter groups over `Z` Z. He uses this argument with a winding number as counter; see "Known before" on the page of the claim.)

**Quasi-isometries.** Let `f: G -> G'` and `f': G' -> G` be quasi-inverse to each other, and let the holes of `G` have addresses. Let `f` map `T_(s_0)(G)` to `T_(s_1)(G')`. For `s >= s_1` choose `s' >= s_0` so large that `f'` maps `T_s(G')` to `T_(s')(G)` and that `z ~ (f'f)_*z` at scale `s'` for all `k`-cycles `z` of `T_(s_0)(G)`. Take `λ` and `z` for `s'`. Then `λ f'_*` is an address of `G'` at scale `s`: if the vertices of `w` have bounded distances and are all long, the same holds for `f'_*w`. And `λ f'_*(f_*z) = λ(z) != 0`. Type `FP_k` does not change under quasi-isometries. ∎

`G` is infinite if its holes have addresses: in a finite group every cycle of positive degree is a boundary at the scale of the diameter.

## Step 3. The theorems

**1.** Take `X_l = G`, `u_l = id`, `F = m`. For each `g` there is an `l(g)` such that `d(m(x), g) <= D` whenever `x_(l(g)) = g`. If `l(g) != l(g')`, take a tuple `x` with `g` and `g'` at these two places: `d(g,g') <= 2D`. So `l(g) = l(g')` if `d(g,g') > 2D`. For any `g`, `g'` there is an `h` that is farther than `2D` from both. So `l` is constant. ∎

**2.** Let `i = (i_1,i_2): G -> X x Y` and `r` be given. Take `u_1 = i_1`, `u_2 = i_2`, `F = r`. Let `m(x,y) = r(i_1(x), i_2(y))`. It is as in 1, so it is close to `x`, say. Fix `y = 1`. Then `x -> r(i_1(x), i_2(1))` is close to the identity. So `G` is a coarse retract of `X`, by `i_1` and `r(·, i_2(1))`. (`X` and `Y` can be any metric spaces here, with any point in place of 1, since part 1 is only used for `m: G x G -> G`.) ∎

**3.** Let `P` and `Q = prod G_j` be the two products, `F_j` the coordinates of `F`, and `E: Q -> P` a quasi-inverse of `F`. Fix `j`. For `c` in the product of the other factors let `ι_c: G_j -> Q` be the inclusion at `c`, and `u_l = pr_l E ι_c: G_j -> P_l`. Then `F_j(u_1(x),...,u_m(x))` is close to `x`, with constants that do not depend on `c`. By Lemma 2 there is a `D` such that for every `q in Q` there is an `l` with `d(F_j(p), q_j) <= D` for all `p` with `p_l = pr_l E(q)`. Apply this to `q = F(p^0)`. As `E(F(p^0))` is close to `p^0`, we get, with a larger `D`:

*(\*) For every `p^0 in P` there is an `l` with `d(F_j(p), F_j(p^0)) <= D` for all `p` with `p_l = p^0_l`.*

If this `l` is `a` for `p^0` and `b != a` for `p^1`, take a `p` with `p_a = p^0_a` and `p_b = p^1_b`. So `d(F_j(p^0), F_j(p^1)) <= 2D`. The image of `F_j` is unbounded, as `G_j` is infinite and every point of `G_j` is near the image. So, as in 1, `l` can be chosen to be the same for all points; call it `l(j)`. Hence `F_j` is close to a function `f_j` of the coordinate `p_(l(j))` alone.

Let `J_l = {j : l(j) = l}`. If `J_l` were empty, `F` would be close to a map that does not depend on `p_l`. This is impossible, as `P_l` is infinite and `F` is a quasi-isometry. So `F` is close to the product of the maps `f^l = (f_j)_(j in J_l): P_l -> prod_(j in J_l) G_j`. A product of maps is a quasi-isometry only if each of them is one: restrict it to the points with fixed other coordinates for the two inequalities, and look at one coordinate for "every point is near the image".

If the holes of all `P_l` have addresses, then the same for `E` gives `m >= n`; and `n >= m` because the `J_l` are not empty. So each `J_l` has one element. If `G` were quasi-isometric to `P_1 x P_2` with both infinite, then `{1}` would be the union of two disjoint nonempty sets. ∎

**4.** Let `F: G x X -> G x Y` be a quasi-isometry with quasi-inverse `E`, `F = (F_1,F_2)`, `E = (E_1,E_2)`. As in 3 (where only `F_1` was used, not that the other factors are special or infinite) `F_1` is close to a function of one of the two coordinates; so is `E_1`.

*First case: `F_1` is close to `φ(g)`.* If `E_1` were close to a function `ψ(y)` of `y in Y`, then `F_1 E` would be close to `φ(ψ(y))`. But it is close to the first coordinate `g`, which is independent of `y`; a contradiction, as `G` is infinite. So `E_1` is close to `ψ(g)`, and `φ` and `ψ` are quasi-inverse to each other. So `F` maps `{1} x X` into a bounded neighbourhood of `{φ(1)} x Y`, and `E` maps `{φ(1)} x Y` into one of `{1} x X`. So `X` and `Y` are quasi-isometric.

*Second case: `F_1` is close to `φ(x)`, `x in X`.* By the first case, for `E`, also `E_1` is close to a function `ψ(y)`, `y in Y`. For a constant `c` let `X' = {x in X : |φ(x)| <= c}` and `Y' = {y in Y : |ψ(y)| <= c}`, with the metrics of `X` and `Y`. We fix one `c` that is large enough for both sets in what follows. *(+) If `c` is large enough, every larger constant `c'` gives a set in a bounded neighbourhood of the old one* (the bound may depend on `c'`): let `|φ(x)| <= c'`. Then `F(1,x)` is at distance at most `c'` + constant from `(1,y)` with `y = F_2(1,x)`. So `(1,x)` is at bounded distance from `(g',x') = E(1,y)`, and `φ(x')` is close to `F_1(E(1,y))`, so to 1, with a constant that does not depend on `c'`. The same for `Y'`.

`F` maps `G x X'` into a bounded neighbourhood of `{1} x Y`, and every point of `{1} x Y` is near the image: `E(1,y) = (g,x)` has `φ(x)` close to 1. So `Y` is quasi-isometric to `G x X'`. In the same way `X` is quasi-isometric to `G x Y'`, by `E`. Finally `F` maps `{1} x X'` into a bounded neighbourhood of `{1} x Y'`: for `x in X'` the point `F(1,x)` is at bounded distance from `(1,y)` with `y = F_2(1,x)`, and `ψ(y)` is at bounded distance from `E_1(F(1,x))`, so from 1. These bounds depend on `c`. So `|ψ(y)| <= c'` for some `c'` that depends on `c`, and by (+) for `Y'` the point `y` is at bounded distance from `Y'`. The same holds for `E`. So `X'` and `Y'` are quasi-isometric. So `X`, `G x Y'`, `G x X'`, `Y` are quasi-isometric. ∎

**5.** Let `c` be central. Take `X_1 = G`, `X_2 = Z`, `u_1 = id`, `u_2 = 0`, `F(x,n) = x c^n`. This is a homomorphism, so it is Lipschitz, and `F(x,0) = x`. For `g in G` Lemma 2 gives `l = 1` or `l = 2`. If `l = 2`, then `d(x,g) <= D` for all `x`, which is false. So `l = 1`, and `d(g c^n, g) <= D` for all `n`. So `c` has finite order. ∎

## Step 4. Addresses in the top dimension

Let `B` be as in 6. Order the vertices of each simplex of `B` by a total order of all vertices of `B` (it need not be invariant), and let `C_*(B)` be the oriented simplicial chains. As `B` has dimension `k + 1` and `H_(k+1)(B;R) = 0`, every `(k+1)`-cycle is 0. So every `k`-cycle `w` of `B` has exactly one *filling* `c(w) in C_(k+1)(B)` with `∂c(w) = w`. Call a subcomplex `B'` *small* if it is invariant and has only finitely many orbits of simplices. `B` is the union of small subcomplexes, and any two are contained in a third.

*From `G` to `B`.* The chains `C_*(T_∞(G))` of all tuples are free `R[G]`-modules, and `C_*(B)` is a resolution of `R`. So there is an equivariant chain map `φ: C_*(T_∞(G)) -> C_*(B)` that maps every vertex to a vertex. For each `s` there are finitely many orbits of tuples of degree at most `k + 1` with distances at most `s`. So `φ` maps them into a small subcomplex `B(s)`. If `z ~ z'` at scale `s`, `z - z' = ∂y`, then `c(φz) - c(φz') = φ(y)` is a chain of `B(s)`.

*From `B` to `G`.* Let `B'` be small. Choose representatives `v_1,...,v_a` of its orbits of vertices, and for each vertex `v` an element `g(v)` with `v = g(v) v_i`. As stabilizers are finite and there are finitely many orbits of simplices, the elements `g(v)` for the vertices `v` of one simplex have distance at most a constant `s'`. So `[v_0,...,v_j] -> (g(v_0),...,g(v_j))`, vertices in the given order, is a chain map `ψ: C_*(B') -> C_*(T_(s')(G))`. It is not equivariant; this does not matter.

*There and back.* Let `φ` map the tuples of `T_(s_0)(G)` of degree at most `k` into `B'`. Then for a tuple `τ` of `T_(s_0)(G)` of degree at most `k` the vertices of `ψφ(τ)` have bounded distance from `τ`. By induction on the degree and (Cone) there is a chain homotopy between `ψφ` and the identity on `C_j(T_(s_0)(G))`, `j <= k`, at a bounded scale. So for every `k`-cycle `z` of `T_(s_0)(G)`

    z ~ ψφ(z)   at a scale that depends only on B' and s_0.      (**)

*A hole.* As `G` is of type `FP_k` and not `FP_(k+1)` over `R`, by Brown's criterion there is an `s_0` such that `H_k(T_(s_0)(G);R) -> H_k(T_s(G);R)` is not zero for any `s >= s_0`. *For every small `B'` there is a `k`-cycle `z` of `T_(s_0)(G)` such that `c(φz)` is not a chain of `B'`.* We may enlarge `B'`, so let `φ` map the tuples of `T_(s_0)(G)` of degree at most `k` into `B'`. If `c(φz)` is a chain of `B'`, then `ψφ(z) = ∂ψ(c(φz))`, and by (\*\*) `z ~ 0` at a scale that depends only on `B'` and `s_0`. By the choice of `s_0` this is not so for all `z`.

*Its address.* Given `s >= s_0`, choose a small `B'` that contains `B(s)`, and take `z` as just found for this `B'`. Let `β` be a `(k+1)`-simplex outside `B'`, and so outside `B(s)`, that has a nonzero coefficient in `c(φz)`. For a `k`-cycle `w` of `T_s(G)` let `λ(w) in R` be the coefficient of `β` in `c(φw)`. If `w ~ w'` at scale `s`, then `c(φw) - c(φw')` is a chain of `B(s)`, so `λ(w) = λ(w')`. So `λ` is a homomorphism on `H_k(T_s(G);R)`, and `λ(z) != 0`. It remains to see that `λ` is an address. Let the vertices of `w` lie in a set `V` of diameter at most `r`, and let `v in V`. By (Cone) `c(φw) = φ(v*w)`. So `c(φw)` lies in `vK`, where `K` is the finite subcomplex that contains `φ(y)` for all tuples `y` of degree at most `k + 1` in the ball of radius `r` around 1. If `λ(w) != 0`, then `β` is in `vK`. As stabilizers are finite, there are only finitely many such `v`. So the length of `v` is at most a constant `D` that depends on `r`. ∎

## Step 5. Lamps

Let `G = A wr Q`. An element is a pair `(f,q)`: the lamplighter stands at `q in Q`, and `f: Q -> A` is 1 except at finitely many places. Generators: `(f,q) -> (f,qx)` for `x` in a finite generating set of `Q`, and `(f,q) -> (f',q)`, where `f'` differs from `f` only at `q`. Here `k = 1`, `R = Z`, and `s_0 = 1`.

A homomorphism `ω` from the 1-chains of the Cayley graph of `G` to `Z` that is 0 on every closed walk of length at most `3s` gives a homomorphism on `H_1(T_s(G);Z)`: replace every pair `(x,y)` with `d(x,y) <= s` by a shortest walk from `x` to `y`; the boundary of a triple becomes a closed walk of length at most `3s`, and the choice of the shortest walk does not matter. If `ω` is not 0 on only finitely many edges, this homomorphism is an address, because the new walk stays within distance `s` of the old vertices.

Given `s`, let `t = 3s`, choose `h in Q` with `|h| > t`, and let `U` be the ball of radius `t` around `h` in `Q`. So `1` is not in `U`. Choose `a != 1` in `A`. Let `ω` be 0 on all edges except the following: the lamplighter stands at `h` and changes the lamp there from `α` to `α'`, the lamp at 1 shows `a`, and all other lamps outside `U` show 1. On such an edge let `ω = [α' = 1] - [α = 1]`, where `[...]` is 1 if the statement is true and 0 otherwise. As `A` and `U` are finite, these are finitely many edges.

*`ω` is 0 on a closed walk of length at most `t`.* If the walk does not come to `h`, this is clear. If it does, it stays in `U`. So the lamps outside `U` do not change during the walk. If they are not as required, `ω` is 0 on each edge. If they are, `ω` adds up the changes of the number `[lamp at h shows 1]` along a closed walk, and this is 0.

*`ω` is not 0 on this closed walk `z`* (for `Q = Z` it is the loop in Section 2 of He's paper)*:* start at `(1,1)`; change the lamp at 1 to `a`; go to `h`; change the lamp at `h` to `a`; go back; change the lamp at 1 to 1; go to `h`; change the lamp at `h` to 1; go back. The lamp at `h` is changed twice. The first time the lamp at 1 shows `a`, and all others show 1; this counts `0 - 1 = -1`. The second time the lamp at 1 shows 1, and this counts 0. So `ω(z) = -1`. ∎

## Step 6. Pieces

Let `H`, `G`, `r`, `C` be as in 8, and let `s_0` belong to `H`. The inclusion of `H` is Lipschitz, so it maps `T_(s_0)(H)` to `T_(s_1)(G)` for some `s_1`. Let `s >= s_1`. Choose `s' >= C` so large that `r` maps `T_s(G)` to `T_(s')(H)`, and that `r_*z ~ z` at scale `s'` in `H` for every `k`-cycle `z` of `T_(s_0)(H)`; this is possible by (Prism). Let `λ` be an address of `H` at scale `s'` and `z` a cycle of `T_(s_0)(H)` with `λ(z) != 0`. Then `λ r_*` is a homomorphism on `H_k(T_s(G);R)`, and it is `λ(z) != 0` at `z`.

It is an address. Let `w` be a `k`-cycle of `T_s(G)` whose vertex set `V` has diameter at most `t`, and let `D` belong to `t`. If `V` has distance more than `D` from `H`, then `r(V)` has diameter at most `C <= s'`, so `r_*w ~ 0` at scale `s'` by (Cone), and `λ(r_*w) = 0`. If not, then `r(V)` has bounded distance from `V` and bounded diameter. If all elements of `V` are long, then so are those of `r(V)`, in `G` and hence in `H`, and `λ(r_*w) = 0`. ∎

*The examples.* In a free product `G * D` let `r` be the nearest point in `G`. A set of diameter at most `t` that is farther than `t` from `G` lies in one branch, and `r` is constant on it. If `G` is hyperbolic relative to a finite family of subgroups that contains `H`, then `H` is undistorted, and there is a projection to `H` with the properties (AP1) and (AP2) of A. Sisto, *Projections and relative hyperbolicity* ([arXiv:1010.4552](https://arxiv.org/abs/1010.4552), Definition 2.1 and Theorem 2.14). (AP2) says that it is contracting; with the triangle inequality it is also coarsely Lipschitz, and by (AP1) it is close to the identity on `H`. For `k = 1` the condition on `FP_k` is empty.

## Used without proof

Brown's criterion (K. S. Brown, *Finiteness properties of groups*, 1987) for the action of `G` on the Rips complexes; the natural homotopy `ba ~ id` of Eilenberg and Zilber; in the list of examples and in the three uses, the theorems that are named there.
