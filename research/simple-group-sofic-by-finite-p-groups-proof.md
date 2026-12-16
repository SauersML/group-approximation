---
rg: 2
id: simple-group-sofic-by-finite-p-groups-proof
kind: route
title: The class S_p is closed under regular wreath products and extensions by Z, and iterated wreath powers over Z with their shift give a simple derived group
target: simple-group-sofic-by-finite-p-groups
requires: []
---
Notation: `[a,b] = a b a^(-1) b^(-1)`, `G'` is the derived subgroup, and `<<x>>_G` is the normal closure of
`x` in `G`. `S_p` is the class defined in the claim. "Generic" means: for all points outside a set whose
proportion tends to 0 as the approximations that are used get better.

## Part A. Closure properties of S_p

**A1.** The definition only involves finite subsets. So `S_p` is closed under subgroups and under countable
directed unions. The group `Z` is in `S_p`: let `j` act on `Z/p^k` by `x -> x + j`, for large `k`.

**A2. Extensions by Z.** Let `M` be in `S_p`, let `tau` be an automorphism of `M`, and let
`G = M x| <t>` with `t m t^(-1) = tau(m)`. Then `G` is in `S_p`.

*Proof.* Let `F` be a finite subset of `G`, contained in `{ m t^j : m in F_0, |j| <= J }` with `F_0` a
finite subset of `M`. Let `n = p^k > J`, with `k` so large that `J/n < eps/2`. Choose `phi_0 : M -> H_0 <= Sym(X)` that satisfies the two conditions
with a small `eps_0` for the finite set of all `tau^(-i)(m)` and `tau^(-i+j)(m)` with `m` in `F_0`,
`0 <= i < n` and `|j| <= J`. Let `Y = {0,1,...,n-1} x X` and define

    Phi(m t^j)(i, x) = ( i', phi_0(tau^(-i')(m)) x ),     i' = the residue of i + j modulo n in {0,...,n-1}.

Each `Phi(g)` is in the wreath product `H_0^n x| Z/n`, which acts on `Y`, and this is a `p`-group.

*Multiplicativity.* Let `g = m t^j` and `h = m_1 t^(j_1)`, so `gh = m tau^j(m_1) t^(j+j_1)`. Let `i_1` be
the residue of `i + j_1` and `i_2` the residue of `i_1 + j`. The second factor `Phi(h)` moves `(i,x)` to
`(i_1, phi_0(tau^(-i_1)(m_1)) x)`. So

    Phi(g)Phi(h)(i,x) = ( i_2, phi_0(tau^(-i_2)(m)) phi_0(tau^(-i_1)(m_1)) x ),
    Phi(gh)(i,x)      = ( i_2, phi_0( tau^(-i_2)(m) tau^(-i_2+j)(m_1) ) x ).

If `0 <= i_1 + j < n`, then `i_2 - j = i_1`, and the two results agree for all but `eps_0 |X|` points `x`.
This condition fails for at most `J` values of `i`. So the proportion of bad points is at most
`J/n + eps_0`.

*Few fixed points.* If `j != 0` then `Phi(m t^j)` has no fixed point, because `0 < |j| < n`. If `j = 0` and
`m != 1` then `tau^(-i)(m) != 1` for every `i`, so at most `eps_0 |Y|` points are fixed. QED

**A3. Regular wreath products.** Let `A` and `B` be in `S_p`. Then `A wr B = A^(B) x| B` is in `S_p`. Here
`A^(B)` is the group of finitely supported functions `f : B -> A`, and `(b.f)(c) = f(b^(-1) c)`.

*Proof.* Let `F` be a finite subset of `A wr B`. Let `E` be a finite subset of `B` that contains 1, all `b`
and `b b_1`, and the supports of all `f` and of all `b.f_1`, for `(f,b), (f_1,b_1)` in `F`. Take
`phi_A : A -> H_A <= Sym(X)` and `phi_B : B -> H_B <= Sym(D)` that are good for large finite sets and small
constants `eps_A`, `eps_B`. The set for `phi_A` and the set for `phi_B` depend only on `F`. Let
`Y = X^D x D`, where `X^D` is the set of functions `xi : D -> X`.

For `e` in `D` call `e` *good* if the points `phi_B(c)^(-1) e`, `c` in `E`, are pairwise different. Generic
`e` are good. For `(f,b)` with `b` in `E` and support of `f` in `E` define

    Phi(f,b)(xi, d) = (xi', d'),   d' = phi_B(b) d,

where `xi' = xi` if `d'` is not good, and if `d'` is good then

    xi'( phi_B(c)^(-1) d' ) = phi_A(f(c)) xi( phi_B(c)^(-1) d' )   for c in E,
    xi'(e) = xi(e)  for all other e.

For all other elements put `Phi = 1`. Each `Phi(f,b)` is the product of the permutation
`(xi,d) -> (xi, phi_B(b) d)` and a permutation that maps every fibre `X^D x {d'}` to itself by an element of
`H_A^D`. So `Phi` has values in `(H_A^D)^D x| H_B`, which is a finite `p`-group.

*Multiplicativity.* Let `(f,b), (f_1,b_1)` be in `F`. Their product is `(f . (b.f_1), b b_1)`. Let `d` be
generic, `d_1 = phi_B(b_1) d` and `d_2 = phi_B(b) d_1`. For generic `d` we have `d_2 = phi_B(b b_1) d`, the
points `d_1` and `d_2` are good, and `phi_B(c_1)^(-1) d_1 = phi_B(b c_1)^(-1) d_2` for all `c_1` in the
support of `f_1`. So `Phi(f,b) Phi(f_1,b_1)` changes the coordinate of `xi` at `phi_B(c)^(-1) d_2` by
`phi_A(f(c)) phi_A(f_1(b^(-1) c))`, for `c` in `E`, and no other coordinates. `Phi` of the product changes it
by `phi_A( f(c) f_1(b^(-1) c) )`. For a uniformly random `xi` each coordinate is uniformly distributed in `X`.
So for generic `d` the two results agree for all but a proportion of at most `|E| eps_A` of the `xi`.

*Few fixed points.* Let `(f,b)` be in `F` and not trivial. If `b != 1`, then `phi_B(b) d != d` for generic
`d`. If `b = 1`, then `d' = d`, and there is `c` with `f(c) != 1`. For good `d` the coordinate at
`phi_B(c)^(-1) d` is changed for all but a proportion `eps_A` of the `xi`. QED

## Part B. The construction

**B1. Wreath powers over Z.** (P. Hall, *Wreath powers and characteristically simple groups*, 1962.) Let `K` be
a nontrivial countable group. Let `Omega` be the set of functions `w : Z -> K` with `w(i) = 1` for all but
finitely many `i`. For `k` in `K` and `i` in `Z` let `k^(i)` be the permutation of `Omega` that replaces `w(i)`
by `k w(i)` if `w(j) = 1` for all `j > i`, and fixes `w` otherwise. Then `k -> k^(i)` is an injective
homomorphism with image `K^(i)`. Let `s` be the shift, `(s w)(i) = w(i-1)`. Then `s k^(i) s^(-1) = k^(i+1)`.
For `a <= b` let `L_(a,b)` be the group generated by `K^(a), ..., K^(b)`. Put

    L = union of the L_(-n,n),        P(K) = < L, s >.

*`L_(a,b)` is isomorphic to `L_(a,b-1) wr K` for `a < b`.* All elements of `L_(a,b)` fix every `w` with
`w(j) != 1` for some `j > b`. On the remaining `w`, the group `K^(b)` changes only `w(b)`, by left
multiplication. An element of `L_(a,b-1)` acts only on those `w` with `w(b) = 1`, and it does not change
`w(b)`. So the conjugate of `L_(a,b-1)` by `k^(b)` acts only on the `w` with `w(b) = k`. The conjugates for
different `k` have disjoint supports. So they commute and generate their direct sum, and `K^(b)` permutes them
regularly.

*`P(K) = L x| <s>`.* `s` normalizes `L`. Let `m != 0`. An element of `L_(-n,n)` fixes every `w` with
`w(j) != 1` for some `j > n`, and `s^m` does not. So no nontrivial power of `s` is in `L`.

**B2. The main property.** Embed `K` in `P(K)` by `k -> k^(0)`. *If `x` in `K` is not trivial, then `K'` is
contained in `<<x>>_(P(K))`.* Moreover, *for every `k` in `K` there is `z` in `P(K)'` with
`z y z^(-1) = k y k^(-1)` for all `y` in `K`.*

*Proof.* Let `q = x^(1) = s x^(0) s^(-1)`. It is in `<<x>>`. For `u` in `K` put

    z_u = [u^(0), q] = u^(0) * ( q u^(0) q^(-1) )^(-1).

The second factor acts only on the `w` with `w(1) = x`, and `K^(0)` acts only on the `w` with `w(1) = 1`. As
`x != 1`, the second factor commutes with `K^(0)`. So `z_u` and `u^(0)` act in the same way on `K^(0)` by
conjugation. Since `z_u` is a commutator, this gives the second statement, with `z = z_k`. For `v` in `K` we get
`[z_u, v^(0)] = [u,v]^(0)`. Since `q` is in `<<x>>`, so is `z_u`, and so is `[u,v]^(0)`. QED

**B3. The group.** Let `G_0 = Z` and `G_(n+1) = P(G_n)`, with `G_n` contained in `G_(n+1)` as in B2. Let `S` be the
union of the `G_n` and `T = S'`. Then `T` is the union of the `G_n'`.

*`T` is simple.* Let `x, y` be in `T` with `x != 1`. Choose `n` with `x` in `G_n` and `y` in `G_n'`. By B2 for
`K = G_n`, `y` is a product of conjugates of `x` and `x^(-1)` by elements `k` of `G_(n+1)`. By the second
statement of B2 for `K = G_(n+1)`, for each such `k` there is `z` in `G_(n+2)'`, which is contained in `T`, with
`z x z^(-1) = k x k^(-1)`. So `y` is in `<<x>>_T`.

*`T` is not abelian.* `G_1` contains `L_(0,1) = Z wr Z`. So `T` contains the derived subgroup of `Z wr Z`,
which is not trivial and torsion-free. A simple abelian group is finite. So `T` is not abelian.

*`T` is in `S_p`.* If `K` is in `S_p`, then so is `L_(a,b)` for all `a <= b`, by A3 and induction on `b - a`,
starting from `L_(a,a) = K^(a)`. So `L` is in `S_p` by A1, and `P(K)` is in `S_p` by A2. By induction every `G_n` is
in `S_p`, and so are `S` and `T` by A1. The groups do not depend on `p`.

*`T` is torsion-free and elementary amenable.* Both properties hold for `Z`. They pass to subgroups, to
directed unions, to restricted wreath products and to extensions by `Z`. For torsion in `A wr B` with `A` and `B`
torsion-free: a torsion element has trivial image in `B`, so it is in `A^(B)`, which is torsion-free. QED

**C. Remark used in the claim file.** A non-abelian simple group `T` is not locally residually solvable. Let
`a, b` be in `T` with `x = [a,b] != 1`. There is a finitely generated subgroup `Q` of `T` that contains `a, b` and
has `a, b` in `<<x>>_Q`. Suppose `Q` is residually solvable. Let `Q^(k)` be the derived series and let `k` be
the largest number with `a, b` in `Q^(k)`. It exists, because `a` and `b` are not both trivial. Then `x` is in
`Q^(k+1)`, which is normal in `Q`. So `a` and `b` are in `Q^(k+1)`, a contradiction.

Every nontrivial finitely generated subgroup of `T` maps onto `Z`: the group `Z` has this property, and it passes to
subgroups, to extensions and to directed unions, hence to restricted wreath products.

**Related work.** D. Holt and S. Rees, *Some closure results for C-approximable groups*, Pacific J. Math. 287 (2017),
393--409, arXiv:1601.01836, prove closure results of the kind of A2 and A3 for other classes and metrics.
