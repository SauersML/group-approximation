---
rg: 2
id: surface-groups-have-square-root-energy-function-proof
kind: route
title: The phase of the relator is twice the area of a closed polygon, and the regular polygon is best; for the upper bound push each mistake outwards along random rays on a flat branched surface
target: surface-groups-have-square-root-energy-function
requires: [frobenius-stability-is-a-ground-state-trace-bound]
---
Norms of matrices are unnormalized 2-norms. Inner products are linear in the second variable. Let `n = 4g`, so `t_g = tan(pi/n) <= 1`, and let `x_1 x_2 ... x_n` be the relator `[a_1,b_1] ... [a_g,b_g]`, where each `x_j` is a generator or an inverse. Each generator occurs once, and its inverse occurs once. Of the
cited claim only the definition of `E` is used; `Psi` may be infinite-dimensional there.

**Lemma 1 (polygons).** *Let `z_0, z_1, ..., z_n = z_0` be points in a complex Hilbert space, `n >= 3`. Then `|sum_(j=1)^n Im <z_(j-1), z_j>| <= (1/2) cot(pi/n) sum_(j=1)^n ||z_j - z_(j-1)||^2`.*
Proof. Write `z_j = sum_(m mod n) exp(2 pi i j m/n) y_m`. The left sum is `n sum_m sin(2 pi m/n) ||y_m||^2`. The sum on the right is `n sum_m 4 sin^2(pi m/n) ||y_m||^2`. For `m = 0` both terms vanish. For `1 <= m <= n-1` we have
`|sin(2 pi m/n)| = (1/2) |cot(pi m/n)| 4 sin^2(pi m/n)`, and `|cot(pi m/n)| <= cot(pi/n)`. QED

**Lemma 2 (lower bound for one vector).** *Let `U_s`, `s in S`, be unitary operators on a Hilbert space such that the relator takes the value `exp(i theta) 1`, `|theta| <= 1`. Let `xi` be a unit vector and `eps^2 = sum_s ||U_s xi - xi||^2`. Then `eps^2 >= t_g |theta| - 5 |theta|^(3/2)`.*
Proof. Write `U` also for the values of words. Let `p_j = U(x_1 ... x_j) xi` and `q_j = p_j - xi`. Then `q_0 = 0` and `q_n = (exp(i theta) - 1) xi`, so `||q_n|| <= |theta|`. The length of step `j` is
`||p_j - p_(j-1)|| = ||U(x_j) xi - xi||`, and this is the same for a generator and its inverse. So `sum_j ||q_j - q_(j-1)||^2 = 2 eps^2`.

Next, `<p_(j-1), p_j> = <xi, U(x_j) xi>`. The values for a generator and its inverse are complex conjugates. So `sum_j Im <p_(j-1), p_j> = 0`. Insert `p_j = xi + q_j`:

    <p_(j-1), p_j> = 1 + <xi, q_j> + <q_(j-1), xi> + <q_(j-1), q_j>.

The imaginary parts of the two middle terms add up to `Im <xi, q_j> - Im <xi, q_(j-1)>`, and the sum over `j` is `Im <xi, q_n> = sin(theta)`. Hence

    sin(theta) = - sum_(j=1)^n Im <q_(j-1), q_j>.                                             (1)

Close the polygon: let `z_j = q_j` for `j < n` and `z_n = z_0 = 0`. This changes the last term of (1) by at most `||q_(n-1)|| |theta|`. The last step has length at most `eps`, so `||q_(n-1)|| <= eps + |theta|`. The square of the length of the last side becomes at most
`||q_n - q_(n-1)||^2 + 2 eps |theta| + theta^2`. By Lemma 1,

    |sin(theta)| <= (1/2) cot(pi/n) (2 eps^2 + 2 eps |theta| + theta^2) + |theta| (eps + |theta|).

Multiply by `t_g = tan(pi/n) <= 1`: `t_g |sin(theta)| <= eps^2 + 2 eps |theta| + 2 theta^2`. If `eps^2 >= t_g |theta|` there is nothing to prove. Otherwise `eps <= |theta|^(1/2)`. As `|sin(theta)| >= |theta| - |theta|^3/6`, we get
`eps^2 >= t_g |theta| - (1/6 + 2 + 2) |theta|^(3/2)`. QED

**Item 1, lower bound.** Let `Psi` be a unitary representation of `Gamma_g` on `H` and `W : C^k -> H` an isometry. On the Hilbert space of Hilbert--Schmidt operators `X : C^k -> H` let `U_s X = Psi(s) X phi(s)^*`. These are unitary operators, and a word `w` acts by `X -> Psi(w) X phi(w)^*`. So the
relator acts as `exp(-i theta)`. Take `xi = k^(-1/2) W`. Then `||U_s xi - xi||^2 = ||Psi(s) W - W phi(s)||^2/k`, and Lemma 2 gives the bound for every `Psi` and `W`.

**Item 1, upper bound.** Let `Omega` be the ground state in the Fock space of one oscillator, `D(z)`, `z in C`, the displacement operators, and `R(alpha)` the rotations. We use

    D(z) D(w) = exp(i Im(z conj(w))) D(z + w),    R(alpha) D(z) R(alpha)^(-1) = D(exp(i alpha) z),
    R(alpha) R(beta) = R(alpha + beta),    R(2 pi) = 1,    R(alpha) Omega = Omega,    <Omega, D(z) Omega> = exp(-|z|^2/2).

Let `zeta = exp(2 pi i/n)`, `l > 0`, `e_j = l zeta^(j-1)` for `1 <= j <= n`. These are the sides of a regular `n`-gon, so `sum e_j = 0`. Let `gamma = pi + pi/g`. Define angles `beta_0, ..., beta_n`, for each block `m = 1, ..., g`, by

    beta_(4m-4) = 0,   beta_(4m-3) = -gamma,   beta_(4m-2) = 0,   beta_(4m-1) = gamma,   beta_(4m) = 0,

and put `X_j = R(-beta_(j-1)) D(e_j) R(beta_j)`. We claim that `X_(4m-1) = X_(4m-3)^(-1)` and `X_(4m) = X_(4m-2)^(-1)`. As `D(z)^(-1) = D(-z)`,

    X_(4m-3) = D(e_(4m-3)) R(-gamma),       X_(4m-1) = D(e_(4m-1)) R(gamma),
    X_(4m-2) = R(gamma) D(e_(4m-2)),        X_(4m)   = R(-gamma) D(e_(4m)).

So `X_(4m-3)^(-1) = R(gamma) D(-e_(4m-3)) = D(-exp(i gamma) e_(4m-3)) R(gamma)`, and `X_(4m-2)^(-1) = D(-e_(4m-2)) R(-gamma) = R(-gamma) D(-exp(i gamma) e_(4m-2))`. Since `-exp(i gamma) = exp(i pi/g) = zeta^2`, both claims hold.
Now let `V(a_m) = X_(4m-3)` and `V(b_m) = X_(4m-2)`; this is the formula in the claim. The value of the relator is

    X_1 X_2 ... X_n = D(e_1) D(e_2) ... D(e_n) R(beta_n) = exp(i sum_(i<j) Im(e_i conj(e_j))) 1,

because `beta_0 = beta_n = 0` and `sum e_j = 0`. Let `P_j = e_1 + ... + e_j`. The exponent is `sum_j Im(P_(j-1) conj(e_j)) = sum_j Im(P_(j-1) conj(P_j))`, which is minus twice the area of the polygon with vertices `P_j`. The area of a regular `n`-gon with side `l` is `(n/4) l^2 cot(pi/n)`. So the
relator is `exp(-i theta_0)` with `theta_0 = (n/2) l^2 cot(pi/n) = 2 g l^2/t_g`. If `theta = 0`, then `phi` is a representation and `E(phi) = 0`. For given `theta > 0` choose `l` with `theta_0 = theta`. For `theta < 0` take the complex conjugate operators, in the basis of the oscillator states.

Then `Psi(s) = phi(s) (x) V(s)` satisfies the relation exactly. Let `W v = v (x) Omega`. Then `Psi(s) W v - W phi(s) v = phi(s) v (x) (V(s) Omega - Omega)`. Here `V(a_m) Omega` and `V(b_m) Omega` are `D(z) Omega` with `|z| = l`, and `||D(z) Omega - Omega||^2 = 2 - 2 exp(-l^2/2) <= l^2`. So
`E(phi) <= k * 2g * l^2 = k t_g |theta|`.

**Item 2, lower bound.** Let `k` be the smallest integer with `2 pi/k <= x^(1/2)`, and `theta = 2 pi/k`. Let `phi(a_1), phi(b_1)` be the clock and shift matrices of size `k` with `[phi(a_1), phi(b_1)] = exp(i theta)`, and `phi = 1` on the other generators. Then
`D(phi)/k = |exp(i theta) - 1|^2 <= theta^2 <= x`. As `k <= 2 pi x^(-1/2) + 1`, we have `theta >= x^(1/2) - x/(2 pi)`. By item 1, `e(x) >= t_g theta - 5 theta^(3/2) >= t_g x^(1/2) - 6 x^(3/4)`.

**Item 2, upper bound.** Let `phi : S -> U(k)` and let `u` be the value of the relator, with `||u - 1||^2 <= x k`. We may assume `x > 0`.

*(a) A flat surface.* For a generator `s` let `rho(s)` be the rigid motion of the plane `C` that belongs to `V(s)` with `l = 1`: a rotation followed by a translation by a vector of length 1. By the computation above, the motion of the word `x_1 ... x_j` is `z -> P_j + exp(i beta_j) z`, so `rho` is a
homomorphism from `Gamma_g` to the group of rigid motions, and the words `x_1 ... x_j` move `0` around the corners `P_0, ..., P_(n-1)` of a regular `n`-gon `Q` with side 1. Its area is `A = g cot(pi/n) = g/t_g`.
Let `G = rho(Gamma_g)`, a finitely generated group that is solvable, hence amenable, as an abstract group. Let `Y` be the Cayley complex of the presentation of `Gamma_g`, divided by the kernel of `rho`. It is a connected surface. Its vertices are the elements `y` of `G`. There is one edge `(y, s)` from `y` to `y rho(s)` for each `s in S`, and one
cell `c_y` for each `y`, with the relator, read from `y`, as its boundary. Each edge `(y, s)` lies in exactly two cells, which are different because the corners `P_0, ..., P_(n-1)` are distinct, and they run through it in opposite directions.

Let `F : Y -> C` map `y` to `y(0)`, edges to segments of length 1, and `c_y` to the polygon `y(Q)`. All these polygons are positively oriented. So `F` is a local isometry in the interior of the edges as well, for the metric on `Y` in which every cell is a copy of `Q`. At a vertex the `n` angles add up to `(n-2) pi`, a multiple of `2 pi`.
There `F` is branched if `g >= 2`. All cells have the same shape, so `Y` is complete, and a straight path in `Y` continues for ever or runs into a vertex.

*(b) Rays.* Fix a point `o in C` on none of the lines through the segments `F(y, s)`. These are countably many lines, so this excludes only a null set of `o`, which does not matter for the integration in (e). Choose a point `q_y` in every cell `c_y`, and let `R_y` be the ray in `Y` that starts at `q_y` and on which `F` moves straight away from `o`. Outside a null set of choices no `F(q_y)` is `o`, the rays do not meet vertices, they are disjoint, and no edge contains a piece of a ray. We assume this. `F` is injective on each ray.

For an edge `(y, s)` let `N(y, s)` be the number of rays that cross it. Let `T(y, s)` be the set of all points of `Y` that one meets on the straight paths that start at the points of the edge and move towards `o` under `F`, up to `o`. For all but countably many starting points these paths do not meet a vertex. So `F` maps `T(y, s)`
injectively onto the triangle with corners `o, F(y), F(y rho(s))`, up to null sets, and preserves area. A ray `R_c` crosses the edge exactly if its starting point lies in `T(y, s)`, up to null sets, and it crosses the edge at most once. We also assume that `N(y, s)` is finite for every edge; by (d) this holds with probability 1 for random points. A ray that meets a cell crosses its boundary or starts in it, so then only finitely many rays meet any given cell.

*(c) A true representation.* Let `Y'` be `Y` without the points `q_y`. It deformation retracts to the graph of vertices and edges. So there is a flat bundle `B` on `Y'` with fiber `C^k`, unique up to isomorphism, with fibers `C^k` at the vertices, such that the transport along `(y, s)`, from the end to the beginning, is `phi(s)`. Around the boundary
of each cell the transport is `u`. For a point `p` of `R_y` let `sigma(p)` be the transport along the loop that follows the ray inwards from `p`, goes once around `q_y`, and returns. It is conjugate to `u` or `u^(-1)`, and it is parallel along the ray, because no other ray and no other point `q` matters for transport in `B` along the ray.
Cut `B` along all rays, and glue the two sides of `R_y` again by `sigma` or `sigma^(-1)`, so that the new transport around `q_y` is `1`. This is possible: the rays are disjoint closed subsets of `Y'`, only finitely many meet a given cell, `sigma` is parallel along the ray, so the new bundle is flat, and a small circle around `q_y` meets no ray except `R_y`, once. This gives a flat bundle on `Y'` whose transport around each `q_y` is trivial, that is, a flat bundle on `Y`. Its fibers at the vertices are still `C^k`. Let `tau(y, s)` be its transport along `(y, s)`, from the end to the
beginning. It is `phi(s)` with `N(y, s)` factors inserted, each conjugate to `u` or `u^(-1)`. So

    ||tau(y, s) - phi(s)|| <= N(y, s) ||u - 1||.                                               (2)

The boundary of each cell is contractible in `Y`. So the operators `Psi(s) (d_(y rho(s)) (x) w) = d_y (x) tau(y, s) w` on `l^2(G) (x) C^k` satisfy the relation, and `Psi` is a unitary representation of `Gamma_g`. For a finitely supported real function `h` on `G`, not zero, let `W w = sum_y h(y) d_y (x) w`. Then
`Psi(s) W w - W phi(s) w = sum_y d_y (x) (h(y rho(s)) tau(y, s) - h(y) phi(s)) w`. For unitary matrices `tau, phi` we have `||h' tau - h phi||^2 = k (h' - h)^2 + h h' ||tau - phi||^2`. So for `h >= 0`, by (2),

    (sum h^2) E(phi) <= sum_s sum_y [ k (h(y rho(s)) - h(y))^2 + h(y) h(y rho(s)) N(y, s)^2 x k ].          (3)

*(d) Random points.* Choose the points `q_y` independently and uniformly in their cells. Then `N(y, s)` is a sum of independent indicators with probabilities `p_c = area(T(y, s) in c)/A`. Their sum is `m := area(T(y, s))/A = |(F(y) - o) x e|/(2A)`, where `e = F(y rho(s)) - F(y)` and `x` is the cross product. It is finite, so with probability 1
only finitely many rays cross the edge. As there are countably many edges, all assumptions in (b) hold with probability 1. The expectation of `N^2` is `m^2 + sum p_c (1 - p_c) <= m^2 + m`.

*(e) The choice of `h`.* Let `b = x^(1/2)/A`, `f(z) = exp(-b |z|^2/4)`, and let `K` be a finite subset of `G`. Take `h(y) = f(F(y) - o)` for `y in K` and `h = 0` elsewhere. Integrate the expectation of (3) over `o in C`. If `y` and `y rho(s)` lie in `K`, the first term gives
`k int (f(z + e) - f(z))^2 dz <= k int (e . grad f)^2 dz = (k/2) int |grad f|^2 dz`, since `|e| = 1` and `f` is radial. If only one of them lies in `K` it gives `k int f^2`. In the second term use `h h' <= (h^2 + h'^2)/2`. The number `m` is the same for `z` and `z + e`. So this term gives at most
`x k int f(z)^2 (m(z)^2 + m(z)) dz` with `m(z) = |z x e|/(2A)`. The integral of `sum h^2` is `|K| int f^2`. Let `< . >` be the mean for the probability density `f^2/int f^2`, a Gaussian with variance `1/b` in each coordinate. Then

    < |grad f|^2/f^2 > = (b^2/4)(2/b) = b/2,     < m^2 > = 1/(4 A^2 b),     < m > <= < m^2 >^(1/2) = 1/(2 A b^(1/2)).

For a suitable `o` and suitable points `q_y` the quotient of the two sides of (3) is at most the quotient of these integrals. Hence

    E(phi)/k <= eps_K + 2g ( b/4 + x/(4 A^2 b) + x/(2 A b^(1/2)) ),

where `eps_K` is the number of pairs `(y, s)` with exactly one of `y, y rho(s)` in `K`, divided by `|K|`. As `G` is amenable, `eps_K` can be made arbitrarily small. With `b = x^(1/2)/A` and `A = g/t_g` the first two terms in the bracket are equal and give `2g * x^(1/2)/(2A) = t_g x^(1/2)`. The last one gives
`g x^(3/4) A^(-1/2) = (g t_g)^(1/2) x^(3/4) <= x^(3/4)`, because `g tan(pi/(4g)) <= 1`. QED for item 2.

**Item 3.** Let `lambda` be the regular representation and `M = sum_s (lambda(s) + lambda(s)^*)`. As `Gamma_g` is not amenable for `g >= 2`, Kesten's theorem gives `||M|| < 4g`. Let `delta_g = 4g - ||M||`. Let `Psi` be `lambda` on `l^2(Gamma_g; K)`, `K` a Hilbert space. As in item 1 let `U_s X = Psi(s) X phi(s)^*`. The space of
Hilbert--Schmidt operators `C^k -> l^2(Gamma_g; K)` is `l^2(Gamma_g; K')` with `K' = K (x) conj(C^k)`, and `(U_s F)(y) = rho_s F(s^(-1) y)` with unitary operators `rho_s` of `K'`. So `|sum_s (U_s F + U_s^* F)(y)| <= (M |F|)(y)`, where `|F|(y)` is the norm of `F(y)`. Hence
`sum_s ||U_s F - F||^2 = 4g ||F||^2 - <F, sum_s (U_s + U_s^*) F> >= delta_g ||F||^2`. Take `F = W`, with `||W||^2 = k`. QED
