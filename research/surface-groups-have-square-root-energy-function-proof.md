---
rg: 2
id: surface-groups-have-square-root-energy-function-proof
kind: route
title: The phase of the relator is twice the area of a closed polygon, the regular polygon is best and is realized by rigid motions of the plane; general mistakes are spread along the integers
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

**Item 2, upper bound.** Let `phi : S -> U(k)` with `||u - 1||^2 <= x k`, where `u` is the value of the relator. Write `a = phi(a_1)`, `b = phi(b_1)`, and let `v` be the product of the other commutators `[phi(a_i), phi(b_i)]`, `i >= 2`, in their order. So `a b a^(-1) b^(-1) v = u`. The map `T(y) = v a y a^(-1)` on
`k x k` matrices preserves distances and maps unitary matrices to unitary matrices. As `a b a^(-1) = u v^(-1) b`, we have `T(b) = v u v^(-1) b`, so `||T(b) - b|| = ||u - 1||`. Hence `||T^j(b) - b|| <= |j| ||u - 1||` for all integers `j`.

Let `H = l^2(Z) (x) C^k`, with basis vectors `d_j`, `j in Z`, of `l^2(Z)`, and define

    Psi(a_1) (d_j (x) w) = d_(j+1) (x) a w,    Psi(b_1) (d_j (x) w) = d_j (x) T^j(b) w,    Psi(s) = 1 (x) phi(s) for the other s.

On `d_j (x) C^k` the commutator `[Psi(a_1), Psi(b_1)]` is `a T^(j-1)(b) a^(-1) T^j(b)^(-1) = v^(-1)`. So the relation holds exactly. Let `h` be a real function on `Z` with `sum h^2 = 1`, and `W w = sum_j h(j) d_j (x) w`. This gives

    E(phi) <= k sum_j |h(j) - h(j-1)|^2 + sum_j h(j)^2 ||T^j(b) - b||^2 <= k ( sum_j |h(j) - h(j-1)|^2 + x sum_j j^2 h(j)^2 ).

Let `beta = x^(1/2) <= 1` and let `h(j)` be proportional to `exp(-beta j^2/2)`. Put `q = exp(-pi^2/beta) <= 10^(-4)`. By Poisson summation `Z(beta) := sum_j exp(-beta j^2) = (pi/beta)^(1/2) (1 + 2 sum_(m>=1) q^(m^2))` and
`sum_j exp(-beta (j + 1/2)^2) = (pi/beta)^(1/2) (1 + 2 sum_(m>=1) (-1)^m q^(m^2))`. The quotient of the second by the first is at least `(1 - 2q)/(1 + 3q) >= 1 - 5q`. So
`sum_j |h(j) - h(j-1)|^2 = 2 - 2 sum_j h(j) h(j-1) <= 2 - 2 exp(-beta/4) (1 - 5q) <= beta/2 + 10 q`.
As `q` increases with `beta`, `sum_j j^2 h(j)^2 = - Z'(beta)/Z(beta) <= 1/(2 beta)`. Together `E(phi)/k <= beta/2 + 10 q + x/(2 beta) = x^(1/2) + 10 q`.

**Item 3.** Let `lambda` be the regular representation and `M = sum_s (lambda(s) + lambda(s)^*)`. As `Gamma_g` is not amenable for `g >= 2`, Kesten's theorem gives `||M|| < 4g`. Let `delta_g = 4g - ||M||`. Let `Psi` be `lambda` on `l^2(Gamma_g; K)`, `K` a Hilbert space. As in item 1 let `U_s X = Psi(s) X phi(s)^*`. The space of
Hilbert--Schmidt operators `C^k -> l^2(Gamma_g; K)` is `l^2(Gamma_g; K')` with `K' = K (x) conj(C^k)`, and `(U_s F)(y) = rho_s F(s^(-1) y)` with unitary operators `rho_s` of `K'`. So `|sum_s (U_s F + U_s^* F)(y)| <= (M |F|)(y)`, where `|F|(y)` is the norm of `F(y)`. Hence
`sum_s ||U_s F - F||^2 = 4g ||F||^2 - <F, sum_s (U_s + U_s^*) F> >= delta_g ||F||^2`. Take `F = W`, with `||W||^2 = k`. QED
