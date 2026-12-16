---
rg: 2
id: frobenius-stability-forces-degree-two-gap-proof
kind: route
title: Spread a cochain over a large multiplicity space, where nonlinear errors vanish in the Frobenius norm, round, and average back
target: frobenius-stability-forces-degree-two-gap
requires: [schatten-stability-always-has-a-linear-rate]
---
All norms `|| . ||` without index are Frobenius norms on matrices, or maxima of them over `S` or `R`.
`|| . ||_op` is the operator norm and `|| . ||_1` the trace norm. By the cited claim there are `C_0` and
`delta_0 > 0` such that every `phi : S -> U(k)` with `def(phi) <= delta_0` has a homomorphism `psi`
with `||psi(s) - phi(s)|| <= C_0 def(phi)`. For `N >= 1` let `E = id (x) (1/N) Tr : M_k (x) M_N -> M_k`.
We use

(1) `||y (x) 1_N|| = N^(1/2) ||y||`,  `||E(x)|| <= N^(-1/2) ||x||`,  `||E(x)|| <= ||E(x)||_1 <= N^(-1) ||x||_1`.

**Expansion of relators.** Let `pi : Gamma -> U(k)` be a homomorphism, let `Gamma` act on `M_k` by
`g . x = pi(g) x pi(g)^*`, and let `x : S -> M_k` be any map. Put `psi(s) = (1 + x(s)) pi(s)`. For a
relator `r = s_1 ... s_l` put `g_i = s_1 ... s_(i-1)`. Since `pi(r) = 1`,

(2) `psi(r) = prod_i (1 + g_i . x(s_i)) = 1 + (dx)(r) + Q(x,x)(r) + T(x)(r)`,

where `Q(x,y)(r) = sum_(i<j) (g_i . x(s_i)) (g_j . y(s_j))` and `T(x)(r)` is the sum of the products of
three or more of the factors `g_i . x(s_i)`, in increasing order of `i`. The same formula holds for
`M_k (x) M_N` with the action through `pi (x) 1`. There `d` and `Q(y (x) 1, . )`, `Q( . , y (x) 1)`
commute with `E`, because `E` is an equivariant `M_k`-bimodule map.

**The cup product.** Let `z_1, z_2` be as in 2 of the claim. The product `z_1 cup z_2` is zero if and
only if there is a map `y : Gamma -> Hom(U,W)` such that

    g -> ( 1  z_1(g)  y(g) ; 0  1  z_2(g) ; 0  0  1 ) . diag(W, V, U)(g)

is a homomorphism, since the condition on `y` is `y(gh) = y(g) + g.y(h) + z_1(g) (g.z_2(h))`. Such a
homomorphism is given by its values on `S`, and by (2) the condition on the relators is

(3) `d y = - Q(z_1, z_2)` for a map `y : S -> Hom(U,W)`.

So `z_1 cup z_2 = 0` if and only if (3) has a solution.

**Proof of 1.** *Reductions.* Let `V` be a finite-dimensional unitary representation, `k = 1 + dim V`
and `pi = 1 + V` on `C^k`. Then `V = Hom(C, V)` is a direct summand of `M_k` with the action
`g . x`, and the orthogonal projection onto it is equivariant and commutes with `d`. So it is enough to
prove 1 for the representations `M_k` with the action by `pi`. Write `b = b' + i b''` with `b', b''`
skew-adjoint valued. The action and `d` preserve skew-adjoint maps, and `||db'||, ||db''|| <= ||db||`. So
it is enough to consider `b : S -> u(k)` skew-adjoint. If `db = 0` there is nothing to prove. Both
sides of 1 are homogeneous, so we may assume `||db|| = delta_0/2`.

In the rest of this step, `k`, `pi` and `b` are fixed, `N` tends to infinity, and `O(.)` may
depend on `k`, `pi` and `b` but not on `N`. Put

    phi_N(s) = exp( N^(-1/2) b(s) (x) 1_N ) (pi(s) (x) 1_N) in U(kN).

By (2), `phi_N(r) - 1 = ( N^(-1/2) (db)(r) + O(N^(-1)) ) (x) 1_N`, where `O(N^(-1))` is a matrix in
`M_k`. By (1) its norm is `||(db)(r)|| + O(N^(-1/2))`. For large `N` this is at most `delta_0`. So
there is a homomorphism `psi_N : Gamma -> U(kN)` with
`||psi_N(s) - phi_N(s)|| <= C_0 ||db|| + O(N^(-1/2))`. Put `w_N(s) = psi_N(s) (pi(s) (x) 1)^* - 1`. Then

(4) `||w_N(s) - N^(-1/2) b(s) (x) 1_N|| <= C_0 ||db|| + O(N^(-1/2))`.

In particular `||w_N(s)|| = O(1)`, and `||w_N(s)||_op <= 2`. Put `c_N = N^(1/2) E(w_N)`, a map
`S -> M_k`. By (4) and (1), `||c_N(s) - b(s)|| <= C_0 ||db|| + O(N^(-1/2))`. Since `psi_N` is a
homomorphism, (2) gives `d w_N = - Q(w_N, w_N) - T(w_N)`. The right side is a sum of products of at
least two factors `g . w_N(s)`, so its trace norm is `O(1)`. By (1), `d c_N = N^(1/2) E(d w_N)`
has norm `O(N^(-1/2))`. (We use `||xy||_1 <= ||x|| ||y||` and `||x y||_1 <= ||x||_op ||y||_1`.) The maps `c_N` are bounded in a finite-dimensional space. Let `c` be a limit
point. Then `dc = 0` and `||c - b|| <= C_0 ||db||`. This proves 1 for `M_k` and skew-adjoint `b`, with
the constant `C_0`. For general `b` the constant is `2 C_0`.

**Proof of 2.** *Skew-adjoint cocycles.* Let `pi : Gamma -> U(k)` and let `z : S -> u(k)` be a
skew-adjoint 1-cocycle for the action `g . x`, that is, `dz = 0`. We show that
`dy = - Q(z,z)` has a solution `y : S -> M_k`. Now `O(.)` may depend on `k`, `pi` and `z`. Put
`phi_N(s) = exp(N^(-1/2) z(s) (x) 1_N)(pi(s) (x) 1_N)`. As `dz = 0`, the computation above gives
`def(phi_N) = O(N^(-1/2))`. So for large `N` there is a homomorphism `psi_N` with
`||psi_N(s) - phi_N(s)|| = O(N^(-1/2))`. Define `w_N` as before and `v_N = w_N - N^(-1/2) z (x) 1_N`.
Since `exp(N^(-1/2) z(s)) - 1 - N^(-1/2) z(s) = O(N^(-1))` in `M_k`, (1) gives

(5) `||v_N(s)|| = O(N^(-1/2))`,  `||w_N(s)|| = O(1)`,  `||w_N(s)||_op = O(N^(-1/2))`.

By (2) and `dz = 0`, `0 = d v_N + Q(w_N, w_N) + T(w_N)`. Multiply by `N` and apply `E`. Put
`y_N = N E(v_N)`. By (1) and (5), `||y_N(s)|| <= N^(1/2) ||v_N(s)|| = O(1)`. Next,

    N E(Q(w_N, w_N)) = Q(z,z) + N^(1/2) ( Q(z, E(v_N)) + Q(E(v_N), z) ) + N E(Q(v_N, v_N)).

Here `||E(v_N)|| = O(N^(-1))`, so the second term is `O(N^(-1/2))`. The trace norm of `Q(v_N, v_N)`
is `O(N^(-1))`, so by (1) the third term is `O(N^(-1))`. Every term of `T(w_N)` is a product of at
least three factors. Its trace norm is at most a constant times
`||w_N||_op ||w_N||^2 = O(N^(-1/2))`, where `||w_N||` is the maximum over `S`; so `N E(T(w_N))` is
`O(N^(-1/2))`. Hence `d y_N + Q(z,z)` tends to 0. The `y_N` are bounded, and a limit point `y`
satisfies `dy = - Q(z,z)`.

*General case.* Let `z_1, z_2` be as in 2. Let `pi = W + V + U` on `C^k`, and regard `Hom(V,W)`,
`Hom(U,V)` and so on as blocks of `M_k`. Then `z = z_1 + z_2 - z_1^* - z_2^*` is a skew-adjoint
1-cocycle for `pi`. So there is `y` with `dy = - Q(z,z)`. The projection to the block `Hom(U,W)`
is equivariant. The block of `Q(z,z)` there is `Q(z_1, z_2)`, because `z` has no diagonal
blocks, so the only way from `U` to `W` in two steps is through `V`. So
the block of `y` solves (3), and `z_1 cup z_2 = 0`.

**Consequence (i).** Use on `V^S` and `V^R` the Euclidean norms; this changes `C` by a factor that
depends only on `|S|` and `|R|`. Then 1 passes to Hilbert space sums: apply it in each summand. So
the image of `d_V` is closed for `V` a sum of finite-dimensional ones. A free resolution of `Z` over
`Z Gamma` can be chosen with bases a point, `S`, `R` in degrees 0, 1, 2. So `H^2(Gamma; V)` is a closed
subspace of `V^R` modulo a closed subspace.

**Consequence (ii).** By 1, there is `c > 0`, independent of `pi`, such that every nonzero singular value
of `d_pi : (C^k)^S -> (C^k)^R` is at least `c`. The singular values depend continuously on
`pi in Hom(Gamma, U(k))`. So the rank of `d_pi` is locally constant, and so is
`dim Z^1(Gamma; pi) = k |S| - rank d_pi`. For a character `chi`, `dim Z^1(chi)` equals
`dim H^1(Gamma; chi) + 1` if `chi` is not trivial, and `b_1(Gamma)` if `chi` is trivial. QED
