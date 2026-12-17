---
rg: 2
id: size-duality-decides-the-critical-exponent-proof
kind: route
title: "One large cell for the lower bound; one bounded filling, repeated at all scales with efficient cells, for the upper bound"
target: size-duality-decides-the-critical-exponent
requires:
  - large-fillings-force-heavy-tails
  - integral-test-for-random-primitives
---

The notation is that of the claim. `M = Γ\K` is a closed manifold and a finite complex. `C` stands for constants that do not depend on `n`. The number `|u|` of a chain `u` is the sum of the absolute values of its coefficients.

*Remark on complexes.* Between two contractible complexes on which `Γ` acts freely with finitely many orbits of cells there are chain maps that commute with `Γ` and send each cell to a finite chain. They carry primitives in `L^p` to primitives in `L^p`. So it does not matter which complex is used for `c`.

## Part 1

Represent `c` by an invariant cochain of degree `k` on `K`, also called `c`. Then `c_n(σ) = c(D_n(σ))` is an invariant cochain, since `c(δ^n(γ) D_n(σ)) = c(D_n(σ))`. It is a cocycle, and its class is `(δ^n)^* c = λ^(wn) c`. The invariant cochains form a space of finite dimension, and the class of `c` is not 0. So there is `ε > 0` such that every invariant cocycle in the class `λ^(wn) c` has a value of absolute value at least `ε λ^(wn)` on some cell. There are finitely many orbits. So there is one cell `σ` of dimension `k` such that for infinitely many `n` the chain `u_n = D_n(σ)` satisfies

```text
|c(u_n)| >= ε λ^(wn),        |∂u_n| = |D_n(∂σ)| <= C λ^(a_(k-1) n).
```

By the theorem quoted above, with `θ = a_(k-1)/w < 1`, no measurable primitive is in `L^θ`. (If `a_(k-1) = 0`, then the boundaries are bounded, and there is no measurable primitive at all.)

## Part 2

**Dual form.** Let `j = d - k`. Represent the Poincaré dual of `c` by an invariant cycle `z` of dimension `j` on `K`, with real coefficients. On the dual cell structure of `K` the cells of dimension `i` correspond to the cells of dimension `d - i` of `K`. A chain of dimension `j + 1` on `K` is a cochain of degree `k - 1` on the dual structure, and "the boundary of `h` is `z`" says, up to signs, that `h` is a primitive of a representative of `c`. (If the cell structure of `K` has no dual one, first carry `h` and `z` to an invariant triangulation, by an equivariant chain map. The coefficients become finite sums of the old ones.) So we look for a random chain `h` of dimension `j + 1` on `K` with invariant law, with boundary `z`, and with coefficients in `L^p`.

**One bounded filling.** `D_1(z)` is invariant under `δ(Γ)`. So `z` and `D_1(z)` are cycles on the closed manifold `M_1 = δ(Γ)\K`. We claim that in `H_j(M_1; R)`

```text
[z]  =  λ^w [D_1(z)].                                                             (1)
```

Let `π: M_1 -> M` be the covering, and `f: M -> M_1` a map that induces `δ` on the fundamental groups; it is a homotopy equivalence, and `D_1` induces the same map in homology. We orient `M_1` as a covering of `M`; if `f` changes the orientation, a sign enters below. The cycle `z` on `M_1` is the transfer of `z` on `M`, so it is dual to `π^* c`. The class of `D_1(z)` is `f_*[z]`, and it is dual to `(f^-1)^* c`, up to the degree `±1` of `f`. Now `f^* π^* c = (πf)^* c = δ^* c = λ^w c`, so `π^* c = λ^w (f^-1)^* c`. This is (1), up to the sign; if the sign is `-1`, write `-λ^w` in place of `λ^w` here and in the definition of `W_n` below. So there is a chain `V` of dimension `j + 1` on `K`, invariant under `δ(Γ)`, with bounded coefficients, and with the boundary `z - λ^w D_1(z)`.

**Comparing `D_n D_1` and `D_(n+1)`.** Both are chain maps over `δ^(n+1)`. We need chains `H_n(σ)` with `D_n D_1 - D_(n+1) = ∂H_n + H_n ∂` and `H_n(γσ) = δ^(n+1)(γ) H_n(σ)`, such that `H_n(σ)` has at most `C λ^(a_(i+1) n)` cells if `σ` has dimension `i`. This is the coherence that the theorem asks for. For `D_n = D^n` with one chain map `D` we have `H_n = 0`. In the examples it is checked below.

**Random scales.** Let `C_0 = Γ`, and, given a left coset `C_n` of `δ^n(Γ)`, choose `C_(n+1)` uniformly among the left cosets of `δ^(n+1)(Γ)` in `C_n`, independently for all `n`. The law of the sequence is invariant under `Γ`. Choose `g` in `C_n` and `t` in `Γ` with `C_(n+1) = g δ^n(t) δ^(n+1)(Γ)`, and put

```text
z_n  =  g D_n(z),
W_n  =  λ^(wn) g D_n(tV)  +  λ^(w(n+1)) g δ^n(t) H_n(z).
```

As in the proof for lines this does not depend on the choices, because `V` is invariant under `δ(Γ)` and `z` under `Γ`. The boundary of the first term is `λ^(wn) z_n - λ^(w(n+1)) g δ^n(t) D_n(D_1(z))`, and the boundary of the second is `λ^(w(n+1)) g δ^n(t) (D_n D_1(z) - D_(n+1)(z))`. So

```text
boundary of W_n  =  λ^(wn) z_n - λ^(w(n+1)) z_(n+1),        z_0 = z,
```

if we take for `D_0` the identity.

**The price.** The coset `C_n` has the density `λ^(-Qn)`. Each cell of dimension `j + 1` goes to at most `C λ^(a_(j+1) n)` cells. So with `a = a_(j+1) = a_(d-k+1)` a coefficient `h_n` of `W_n` satisfies

```text
P(h_n ≠ 0)  <=  C λ^((a - Q) n),        E |h_n|  <=  C λ^((a - Q + w) n),
E |h_n|^p   <=  P(h_n ≠ 0)^(1-p) (E |h_n|)^p  <=  C λ^((a - Q + pw) n)     for p < 1.
```

This has a finite sum if `p < (Q - a)/w`. So `h = sum of all W_n` converges absolutely at almost every cell, and it is in `L^p`. The share of the cells in `z_n` is at most `C λ^((a_j - Q) n)`, with a finite sum since `a_(d-k) < Q`. So almost surely each cell lies in only finitely many `z_n`, and the boundary of `h` is `z`. QED

Part 3 follows from parts 1 and 2. If the sizes add up to `Q`, then `a_(d-k+1) < Q` says that `a_(k-1) > 0`. If `a_(k-1) = 0`, there is no measurable primitive, by part 1. Without the condition `a_(d-k+1) < Q` part 2 would be false: for `Γ = Z` and `k = d = 1` the equation `h(Tx) - h(x) = 1` has no measurable solution.

## The Heisenberg groups: what is proved and what is missing

*For dimension 3 the criterion applies as it stands. For dimension 5 and more the two steps set in italics below are not finished, and the claim does not use them.*

Let `G` be the real Heisenberg group of dimension `d = 2n + 1`, `K = G` with an invariant cell structure, and `δ_s` the dilations, by `s` in the `2n` horizontal directions and by `s^2` in the centre. For `δ = δ_2` the index of the image is `2^(2n+2)`.

**Good cells.** *There is a map `f: K -> G` that commutes with `Γ`, such that `f` is Lipschitz on the cells of dimension at most `n` for the Carnot-Carathéodory metric, and Lipschitz on all cells for the Riemannian metric.* Define `f` on one cell of each orbit, by induction on the dimension. For cells of dimension `i <= n` one has to extend a Lipschitz map from the sphere of dimension `i - 1` to the ball, for the Carnot-Carathéodory metric. This is possible for `i - 1 <= n - 1` (S. Wenger and R. Young, *Lipschitz extensions into jet space groups*, 2010; known from memory, to be checked). For larger cells use that `G` is a contractible manifold.

**Sizes.** On cells of dimension `i <= n`, `δ_s f` is Lipschitz with a constant times `s` for the Carnot-Carathéodory metric, so also for the smaller Riemannian metric. So the image has volume at most `C s^i`. The differential of `δ_s` stretches volumes of dimension `i` at most by the factor `s^(i+1)`, because only one direction is stretched by `s^2`. So cells of dimension `i > n` have images of volume at most `C s^(i+1)`. Now push the images into the skeleton of the cell structure (H. Federer and W. Fleming), with the same centres of projection in all translates of a cell. For good centres the volumes grow at most by a constant factor, also for finitely many chains at the same time. The result is a chain map `D_n` over `δ^n`, with `a_i = i` for `i <= n` and `a_i = i + 1` for `i > n`.

**Coherence.** `D_n D_1` and `D_(n+1)` come from the maps `δ^n f δ f` and `δ^(n+1) f`, up to the projections, which move points only by a bounded distance. We have `δ^n f δ f = δ^n (f δ f)`, and `f δ f` and `δ f` are two maps over `δ` that have a bounded distance. Build a homotopy between them by the same induction: on the product of a cell of dimension `i` with an interval, Lipschitz for the Carnot-Carathéodory metric if `i + 1 <= n`. Apply `δ^n` and push into the skeleton. This gives `H_n` with the bounds `C λ^(a_(i+1) n)`. *The step with the projections needs to be written out.*

**Classes.** The cohomology of `Γ` with real coefficients is that of the Lie algebra. In degree `k <= n` it has the weight `k`, in degree `k > n` the weight `k + 1` (M. Rumin; L. Santharoubane). So `w = a_k`, `a_(k-1) < w` for `k >= 1`, and `a_(d-k) < Q`. And for `i <= n` we have `d - i > n` and `a_i + a_(d-i) = i + d - i + 1 = 2n + 2 = Q`. So part 3 applies to every class.

## The product of the Heisenberg group of dimension 3 with `Z`

Let `H` be the Heisenberg group with its complex `K_3` as in `moving-lines-to-infinity-sees-more-than-growth`, and `K = K_3 × R`, with the edges `T` in the new direction. Let `δ(x) = x^2`, `δ(y) = y^2`, `δ(c) = c^4`, `δ(t) = t^4`. The index is `2^6`. On `K_3` let `D_n` send the edges `X, Y` to straight paths, and the edge `C(1)` to a path with at most `C 2^n` edges `X, Y` from 1 to `c^(4^n)`. The boundary of each 2-cell of `K_3` goes to a closed path of length at most `C 2^n`, which bounds at most `C 2^(3n)` cells. On the edges `T` let `D_n` be the straight path of length `4^n`, and take products. Then edges have the size at most `2^(2n)`, and 2-cells the size at most `2^(3n)`: for the products of an edge of `K_3` with `T` it is `2^n · 4^n`. So `a_2 = 3`.

The class `c` of degree 3 that is dual to the lines in direction `x` is `Y* ∧ C* ∧ T*` in the invariant forms, with the weight `1 + 2 + 2 = 5`. With `d = 4`, `k = 3`: `a_(k-1) + a_(d-k+1) = a_2 + a_2 = 6 = Q`, and `a_1 <= 2 < 6`. So the critical exponent is 3/5. Coherence: the homotopies `H_n` are needed only on `z`, so on edges `X`, where `D_n D_1` and `D_(n+1)` are the same path. So `H_n(z) = 0`.

One sees the lower bound directly: let `u_2` be a 2-chain in `H` whose boundary has length `R` and that meets `R^3` lines, and `u = u_2 × [0, R^2]`. Its boundary has at most `C (R · R^2 + 2 R^3)` cells, and `c(u) = R^5`.

## Not only powers

Let `φ` be as in the claim. The smallest concave function `φ*` above `φ` satisfies `φ* <= 2φ`. Let `P_n = C λ^((a-Q)n)` be the bound for `P(h_n ≠ 0)`. By the inequality of Jensen on the set where `h_n ≠ 0`, and since `x φ*(F/x)` does not decrease in `x`,

```text
E φ(|h_n|)  <=  P_n φ*( E|h_n| / P_n )  <=  C' λ^(-(Q-a)n) φ(λ^(wn)).
```

The integral of `φ(t) t^(-1-q)`, `q = (Q-a)/w`, from `λ^(w(n-1))` to `λ^(wn)` is at least a constant times the right side. So the sum over `n` is finite, and `φ` is subadditive and continuous for `t > 0`. QED

*If the sizes add up to `Q`, this is exact.* Then `q = a/w` with `a = a_(k-1) > 0`. Part 1 gives for every `n` a chain with whole coefficients, value at least `ε λ^(wn)` and at most `C λ^(an)` cells in the boundary; the cell `σ` may depend on `n`. The filling function `Φ_c` does not decrease, so `Φ_c(ℓ) >= ε' ℓ^(w/a)` for all large `ℓ`. By Theorem 2, part 2, of `integral-test-for-random-primitives` every measurable primitive has weight at least `β = 1 - a/w`. Here `β - 2 = -1 - q`. So if the integral of `φ(t) t^(-1-q)` diverges, Theorem 1 there says that `φ(|h|)` is not integrable for some coefficient `h`.

## Theorem 2

*Balanced classes have the exponent `1 - r/w`.* By (L) and the theorem quoted in part 1, no primitive is in `L^(1 - r/w)`; for `r = w` the boundaries are bounded and there is none at all. For the other half let `h_n` be a coefficient of `W_n`. As in part 2

```text
E |h_n|^p  <=  P(h_n ≠ 0)^(1-p) (E |h_n|)^p  <=  C λ^((r - w + pw)n)     for p < 1,
```

with a finite sum if `p < 1 - r/w`. The probabilities that a cell lies in `Z_n` have a finite sum, so almost surely each cell lies in only finitely many `Z_n`. So the sum of the `W_n` has the boundary `Z_0`. For `r = w` nothing is claimed by this half.

*Products, (L).* Let `λ', w', r'` belong to `c'`. For each `n` choose `n'` with `λ'^(r'n')` equal to `λ^(rn)` up to a bounded factor. Put `ρ = λ^(rn)`. Then `λ^(wn) = ρ^(N(c))`, and `λ'^(w'n')` is `ρ^(N(c'))` up to a bounded factor. The chain `u_n × u'_(n')` has whole coefficients, and its value `c(u_n) c'(u'_(n'))` and its mass are of the order `ρ^(N(c) + N(c'))`. Its boundary has at most `|∂u_n| |u'_(n')| + |u_n| |∂u'_(n')|` cells, so at most `C ρ^(N(c) + N(c') - 1)`.

*Products, (U).* Take the product of the two actions, so that the two families are independent. Go from `Z_n × Z'_(n')` to the next pair by raising one index at a time, always such that `λ^(rn)` and `λ'^(r'n')` stay equal up to a bounded factor. The step that raises `n` is filled by `W_n × Z'_(n')`, the step that raises `n'` by `± Z_n × W'_(n')`. By independence probabilities and means multiply. So with `ρ` as above a coefficient of `Z_n × Z'_(n')` is not 0 with probability at most `C ρ^(-N(c)-N(c'))`, and its mean absolute value is at most `C`. For both kinds of fillings the bounds are `C ρ^(1-N(c)-N(c'))` and `C ρ`. These bounds survive a sum of boundedly many steps. So if we group the steps by the powers of 2 between which `ρ` lies, we get (U) with `λ = 2`, `r = 1` and `w = N(c) + N(c')`. QED

*Examples.* The top class of `Z` is balanced with `r = w = 1`: `u_n` is a segment, and `Z_n` is `2^n` times a random coset of `2^n Z`. If part 3 applies to a class `c`, and also `a_k = w` and `a_(d-k) = Q - w`, then `c` is balanced with `r = w - a_(k-1)`: take `u_n = D_n(σ)` as in part 1, where the cell `σ` may depend on `n` (part 1 gives one for every `n`), `Z_n = λ^(wn) z_n` and `W_n` as in part 2. For the Heisenberg group of dimension 3 and the dilation by 2 this is so in the degrees 2 and 3, with the sizes 0, 1, 3, 4 and `Q = 4`; the size of 3-cells is the isoperimetric inequality for the growth degree 4. So `N = 3/2` and `N = 4`.

## Theorem 3

Let `δ(x_1) = x_1^λ`, `δ(x_2) = x_2^(λ^2)`, with a `λ` that is chosen at the end, divisible by 4. The index of the image is `λ^10`, so `Q = 10`. Here `d = 4`, `k = 3`. The class dual to lines in direction `x_2` has the weight `1 + 3 + 4 = 8`, the other one `2 + 3 + 4 = 9`. We show that `a_2 = 5` is possible. Then `a_2 + a_2 = Q`, and part 3 of the theorem gives 5/8 and 5/9. (`D_n` sends the lines to straight paths, so the homotopies `H_n` are 0 on `z`; and `a_1 <= 4 < Q`.)

Let `s = λ^n`, `S = s^2`. `D_n` sends the edges to words in `x_1^s` and `x_2^S` of bounded length, following `x_3 = [x_1, x_2]`, `x_4 = [x_1, x_3]`. So the boundary of a 2-cell goes to a closed path that is a word of bounded length in `x_1^s` and `x_2^S`. *Claim: such a path bounds at most `C s^5` cells.*

**Levels.** The elements `x_2, x_3, x_4` generate a group isomorphic to `Z^3`. We write it additively, with `x_2 = e_2`, `x_3 = e_3 + e_4/2` and `x_4 = e_4`. Then `x_1^t x_2 x_1^(-t)` is `v_t = e_2 + t e_3 + (t^2/2) e_4`, and `x_1^t x_3 x_1^(-t)` is `w_t + e_4/2` with `w_t = e_3 + t e_4`. The lattice consists of the points `(x, y, z)` with whole `x`, `y` and `z - y/2`. At level `t`, that is after `x_1^t`, the steps `v_t` and `e_4` cost one edge each, and `2w_t`, which is `x_3^2 x_4^(-1)`, costs three. A parallelogram of the steps `v_t` and `2w_t` costs three cells. The closed path is a closed polygon in `R^3` with boundedly many sides `± S v_(as)`, `a` a bounded whole number, each at the level `as`.

**Cheap planes.** The plane spanned by `v_t` and `w_t` has the normal `n_t = (t^2/2, -t, 1)`. Measure levels in units of `s` and the three coordinates in units of `s^2, s^3, s^4`; then `v_a = (1, a, a^2/2)` and `n_a = (a^2/2, -a, 1)`. The planes with the normals `n_a` and `n_b`, `a ≠ b`, meet in the direction `d_ab = (1, (a+b)/2, ab/2)`, and

```text
n_t · d_ab  =  (t - a)(t - b)/2.                                                  (2)
```

**Pushing the sides.** Let `p_1, ..., p_m` be the corners, and let the side from `p_i` to `p_(i+1)` have the direction `v_(a_i)`. Consecutive sides with equal `a_i` are joined, so `a_(i-1) ≠ a_i`. Choose a rational `t` different from all `a_i`. By (2) there is a number `h_i` such that `p_i' = p_i + h_i d_(a_(i-1) a_i)` lies in the plane through 0 with the normal `n_t`. The quadrilateral `p_i, p_(i+1), p_(i+1)', p_i'` lies in one plane with the normal `n_(a_i)`, since its side `v_(a_i)` and both `d` are orthogonal to `n_(a_i)`. So the polygon is the sum of the boundaries of `m` plane quadrilaterals and of the plane polygon `p_1' ... p_m'`, each in a cheap plane, with whole coefficients.

*Example.* For the sides `v_0, v_1, -v_0, -v_1` and `t = 1/2` the new corners are `(0,0,0), (2,1/2,0), (4,2,1/2), (2,3/2,1/2)`.

**Counting.** Every side that is not one of the old ones is shared by two of these pieces, at two levels `as` and `bs`, and has the direction `d_ab`. In the old units it consists of `O(s^2)` copies of a bounded multiple of

```text
q  =  v_(as) + (b - a)(s/2) w_(as)  =  v_(bs) + (a - b)(s/2) w_(bs).
```

- *Inside a piece* at its level only steps `v` and `2w` are used, `O(s^2)` and `O(s^3)` of them on boundedly many sides. This costs at most `C s^5` cells.
- *Walls.* A step `v` or `2w` has at most `C s^2` or `C s` edges at every other level between. So a side has at most `C s^2 · s^2 = C s^4` edges at each level, and carrying it over `C s` levels costs at most `C s^5`.
- *Change of path.* At level `bs` each copy of `q` is given by two paths, the carried one and the one in steps `v_(bs), 2w_(bs)`. Together they have `O(1)` edges `x_2`, `O(s)` edges `x_3` and `O(s^2)` edges `x_4`, and so bound at most `C s^3` cells. There are `O(s^2)` copies.
- *The segments in direction `x_1`.* The walls leave such segments over the corners. Over `p_i` this is the segment of the given path between the levels `a_(i-1) s` and `a_i s`. Over `p_i'` three of them meet, from `a_(i-1) s` to `a_i s` to `ts` and back, and cancel. So the chain has exactly the given boundary.

*Denominators.* The words in `x_1^s` and `x_2^S` are the same for all `n` and all `λ`, one for each orbit of 2-cells. So only finitely many numbers `a_i`, `t`, `h_i` occur, and they are rational. Take for `λ` a number divisible by 4 times a common multiple of their denominators. Then for all `n >= 1` the corners lie in the lattice, the numbers `(b - a)s/4` are whole for all levels that occur, so that `q` is a path of steps `v` and `2w`, and the sides consist of whole copies of whole multiples of `q`. This proves the claim. QED

## Proposition 4

`c` has a primitive in `L^p` over the action on `X` if and only if `c` goes to 0 in `H^k(Γ; L^p(X))`, under the inclusion of the constants. For `p < 1` the space `L^p(X)` is only a metric vector space, but `Γ` acts on it linearly, and nothing more is used.

*1.* If `c` goes to 0 over `X` and `c'` over `X'`, both go to 0 over `X × X'` with the diagonal action, and so does `c + c'`. If `p(c) < p(c')`, then `p(c + c') > p(c)` is impossible, since `c = (c + c') - c'`, and `p(-c') = p(c')`.

*2.* The first sentence is clear: restrict the action. Let `G` have finite index, and let the restriction of `c` go to 0 over an action of `G` on `X`. Let `Y` be the induced action of `Γ`, with a probability measure. By the lemma of Shapiro `H^k(Γ; L^p(Y)) = H^k(G; L^p(X))`, and the image of `c` on the left corresponds to the image of its restriction on the right. So `c` goes to 0 over `Y`. The restriction is not 0, since real cohomology goes injectively to subgroups of finite index.

*The example.* First the lower bounds for `p(c)`. The coordinate classes in the three parts are pulled back from the quotients `H × Z`, `Z^3` and `H`. There they have, by Theorem 2 and its examples, `N = 3/2 + 1`, `1 + 2` and `4`, so the numbers 3/5, 2/3, 3/4. A primitive over an action of a quotient is also one over the same action of the group, so the number does not get smaller. By rule 1 every class in one of the three parts has at least the number of this part.

Now the upper bounds. Let `c` be in the first part and not 0. Then there is `t` in `Z^2` such that the restriction to `H × <t>` is not 0. It is the product of a class `v` in `H^2(H; R)` with a class of `Z`. All of `H^2(H; R)` has the weight 3 under the dilation, so part 1 of the first theorem gives chains as in (L) for every `v`, also for one that is not a multiple of a rational class. The half of Theorem 2 about (L) gives chains for the product, and so at most 3/5. By rule 2 `p(c) <= 3/5`. Let `c` be in the second part and not 0. Then for some `g` in `H` the restriction to `<g> × Z^2`, which is isomorphic to `Z^3`, is not 0, and `p(c) <= 2/3`. In the third part use the restriction to `H`, with 3/4. The three numbers are different, so rule 1 gives the statement for sums. QED
