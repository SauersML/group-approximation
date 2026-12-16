---
rg: 2
id: fp-nil-approximated-group-is-not-residually-finite-proof
kind: route
title: Reduce Abels' group modulo q^r with q^r = 1 mod p^n and measure the cyclic centre by arc length on the circle
target: fp-nil-approximated-group-is-not-residually-finite
requires: []
---
Put `R = Z[1/p]`. For real `y` let `||y||` be the distance from `y` to the nearest integer.

**1. `Gamma` is finitely presented, solvable and not residually finite.** `A` is finitely presented
(Abels, *An example of a finitely presented solvable group*, LMS Lecture Note Ser. 36 (1979),
205--211). The first and the last diagonal entry of every `g` in `A` are 1, so
`g E_14 = E_14 = E_14 g`. Hence `z(R)` is central in `A`, and `z(x) z(y) = z(x+y)`. So `Gamma` is the
quotient of `A` by the normal closure of the single element `z(1)`, and it is finitely presented. It is
solvable because `A` consists of upper triangular matrices. It contains `z(R)/z(Z)`, which is
isomorphic to `Z[1/p]/Z`, a nontrivial divisible group. A homomorphism from `Gamma` to a finite group
kills every divisible subgroup. So `Gamma` is not residually finite.

**2. The finite groups.** Let `r_n = (p-1) p^(n-1)` and `m_n = q^(r_n)` for `n >= 1`. By Euler's theorem
`m_n = 1` modulo `p^n`, and `m_n` tends to infinity. Since `p` is invertible modulo `m_n`, there is a
ring homomorphism `rho_n : R -> Z/m_n`. Apply it to the matrix entries. This gives a homomorphism
`rho_n : A -> GL_4(Z/m_n)`. Let `A_n` be its image.

*`A_n` is a `q`-group.* The kernel of `GL_4(Z/m_n) -> GL_4(Z/q)` is a `q`-group. The image of `A_n` in
`GL_4(Z/q)` consists of upper triangular matrices with diagonal entries 1, because `p = 1` modulo `q`.
So this image is also a `q`-group.

*The length function.* Let `C_n = { I + j E_14 : j in Z/m_n }`. It is contained in `A_n`, it is central in
`A_n`, and it is cyclic of order `m_n`. Define

    L_n(I + j E_14) = || j/m_n ||,       L_n(g) = 1  for g in A_n outside C_n.

`L_n` is zero only at the identity, and `L_n(g) = L_n(g^(-1))`. It is constant on conjugacy classes,
because `C_n` is central. It satisfies `L_n(gh) <= L_n(g) + L_n(h)`: if one of `g, h` is not in `C_n`,
the right side is at least 1; if both are in `C_n`, this is the triangle inequality on the circle `R/Z`.
So `d_n(g,h) = L_n(g^(-1)h)` is a bi-invariant metric on `A_n`.

**3. The limit length.** We show that `L(g) = lim_n L_n(rho_n(g))` exists for every `g` in `A`, with

    L(z(x)) = ||x||  for x in R,        L(g) = 1  for g in A outside z(R).

*Central elements.* Let `x = a/p^k` with `a` in `Z` and `k >= 0`. Let `n >= max(k,1)`. Then `p^k` divides
`m_n - 1`; put `t = (m_n - 1)/p^k`. Since `p^k t = -1` modulo `m_n`, the inverse of `p^k` modulo `m_n` is
`-t`. So `rho_n(x) = -a t` modulo `m_n`, and

    -a t/m_n = -(a/p^k)(1 - 1/m_n) = -x + x/m_n.

Hence `L_n(rho_n(z(x))) = || -x + x/m_n ||`, which tends to `||x||`.

*Other elements.* If `g` is in `A` but not in `z(R)`, then `g - I` has a nonzero entry `y` in a position
different from `(1,4)`. Write `y = a/p^k` with `a` a nonzero integer. For `m_n > |a|` the number `m_n`
does not divide `a`, so `rho_n(y)` is not zero. So `rho_n(g)` is not in `C_n`, and
`L_n(rho_n(g)) = 1`.

*A shorter way, used in the Lean proof.* The exact limit is not needed, and `m_n` may be any powers of `q` that tend to
infinity. Let `x = a/p^k` and let `j` be the integer with `|j| <= m_n/2` that represents `rho_n(x)`. Then `p^k j = a` modulo
`m_n`. If `|j| < m_n/(2 p^k)` and `m_n > 2|a|`, then `|p^k j - a| < m_n`, so `p^k j = a` and `x = j` is an integer. So for
`x` outside `Z` the length `L_n(rho_n(z(x))) = |j|/m_n` is at least `1/(2 p^k)` for all large `n`, and for `x` in `Z` it is `|x|/m_n`
for all large `n`, which tends to 0.

**4. Approximation.** For `x` in `R` we have `||x|| = 0` if and only if `x` is in `Z`. So `L(g) = 0` if and
only if `g` is in `z(Z)`. As a limit of invariant length functions composed with homomorphisms, `L` is
symmetric, subadditive and constant on conjugacy classes. In particular `L(g z) = L(g)` for `z` in
`z(Z)`. So `L` defines an invariant length function on `Gamma` that vanishes only at the identity.

Choose a map `s : Gamma -> A` that is a section of the quotient map, with `s(1) = 1`, and put
`phi_n = rho_n o s : Gamma -> A_n`. For `g, h` in `Gamma` the element `s(gh)^(-1) s(g) s(h)` is in
`z(Z)`. So

    d_n(phi_n(g) phi_n(h), phi_n(gh)) = L_n(rho_n(s(gh)^(-1) s(g) s(h))) -> 0,
    d_n(1, phi_n(g)) = L_n(rho_n(s(g))) -> L(g).

Put `delta(g) = L(g)/2`; this is itself an invariant length function on `Gamma`. For a finite `S` and `eps > 0`, the map `phi_n` with `n` large satisfies both
conditions in the definition. So `Gamma` is approximated by the finite `q`-groups `A_n`.

**5. No stability.** Let `Gamma = <X | R_0>` be a finite presentation. The homomorphism from the free group
on `X` to `A_n` that extends `phi_n|_X` sends a relator `w` in `R_0` to `rho_n(w(s(x)))`, where `w(s(x))` is
in `z(Z)`. So its length tends to 0, and `phi_n|_X` is an asymptotic homomorphism in the sense of the
survey, with values in finite `q`-groups with bi-invariant metrics. Let `c` be the image of `z(1/p)` in `Gamma`. Every homomorphism
`pi_n : Gamma -> A_n` satisfies `pi_n(c) = 1` by step 1. But `d_n(phi_n(c), 1)` tends to `||1/p|| = 1/p`.
Suppose that homomorphisms `pi_n` satisfy `d_n(phi_n(g), pi_n(g)) -> 0` for all `g` in a finite generating
set of `Gamma`. By bi-invariance and the asymptotic multiplicativity of `phi_n` the same then holds for every `g` in `Gamma`, in particular for `c`,
which is a contradiction. So `Gamma` is not stable for this class. QED
