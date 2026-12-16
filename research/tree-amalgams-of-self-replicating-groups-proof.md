---
rg: 2
id: tree-amalgams-of-self-replicating-groups-proof
kind: route
title: The exchange of the edge factors applies the recursion to relations and to H_1, and a commutator of an element moving a vertex with an element of a half-tree group gives the derived subgroup of the latter
target: tree-amalgams-of-self-replicating-groups
requires: []
---

Notation as in the target. `[g,h] = g h g^-1 h^-1`, `q r^(c) q^-1 = r^(q(c))` for `q in F`. `R'` is the derived subgroup. `|X| >= 2` because `P != 1`, and `R` is not abelian: some `p in P` moves some `x in X`, and `R` contains elements with images `p` and `r^(x)`,
`r != 1`, under `psi`. `E_1 = R x 1` and `E_2 = 1 x R` are the factors of the edge group. So `E_1 = theta(R)`, `E_2 = kappa(R)` in `W_1`, and `E_1 = kappa(R)`, `E_2 = theta(R)` in `W_2`. `F_1`, `F_2` are the copies of `F`.

## 1. Finite presentation

**The gluing.** Let `W_E = E wr_C F`, `kappa_E(f) = f^(0)`, and `theta_E = phi : E -> E^X x| P <= W_E`. Let `Sigma` be a finite generating set of `E`, and

    N^ = < W_(E,1) * W_(E,2)  |  kappa_E(s)_2 = theta_E(s)_1,  kappa_E(s)_1 = theta_E(s)_2   for s in Sigma >.

It is finitely presented, as `E` is and `F` is finite, and the relations hold for all `f in E` in place of `s`. Let `J_i` be the kernel of `E -> N^`, `f -> kappa_E(f)_i`. If `phi(f) = (f_x)` with trivial permutation and all `f_x in J_1`, then `kappa_E(f)_2 = theta_E(f)_1 = prod_x (f_x^(x))_1 = 1`,
because `(f_x^(x))_1` is conjugate to `kappa_E(f_x)_1`; `F` is transitive. So `phi^-1(J_1^X) <= J_2`, and `phi^-1(J_2^X) <= J_1` in the same way. By induction `K_n <= J_1` and `K_n <= J_2`, so `ker(pi) <= J_1` and `ker(pi) <= J_2`. So `W_(E,i) -> N^`
factors through `R wr_C F = W_i`, and `N^` is the quotient of `W_1 * W_2` by `kappa(r)_2 = theta(r)_1`, `kappa(r)_1 = theta(r)_2` for `r in R`. This is `Gamma`.

**`R` finitely presented.** Take `E = R`, `phi = psi`. Then all `K_n` are trivial.

**`R` finitely generated and contracting.** There is a finite set `S` that generates `R`, contains `1`, is closed under inverses and under sections, and contains the nucleus: take the nucleus, a finite generating set and its inverses, and all their sections; there are finitely many, because
in a contracting group every element has finitely many sections. As `S` is finite, there is `m >= 1` such that all sections of `s t`, `s, t in S`, at words of length `m` are in the nucleus, hence in `S`. Let

    E = < S  |  all relations of length at most 3 between elements of S that hold in R >.

A relation `s t u = 1` in `R` gives relations of length `3` between the sections of `s`, `t`, `u` at suitable letters, and a relation between the root permutations. So `s -> (s_x) pi_s` defines `phi : E -> E wr_X P`, and `pi` carries `phi` to `psi`. By induction `K_n <= ker(pi)`, since `psi` is injective.
Let `f in ker(pi)` be a product of `l` elements of `S`. The `m`-th iterate of `phi` gives `f` a trivial permutation of the words of length `m`, and at each such word a section `f_w in ker(pi)` that is a product of `l` elements of `S`. Group them in pairs. The product of a pair is a section of
some `s t` at a word of length `m`, up to the relations of `E`, and equals in `R` an element `u in S`; the relation of length `3` holds in `E`. So `f_w` is a product of at most `(l+1)/2` elements of `S`. After finitely many steps all sections are single elements of `S` that are trivial in `R`,
hence trivial in `E`. So `f in K_n` for some `n`.

**`R` with an L-presentation as in item 1.** Let `U` be the free group on `S`, `K` the kernel of `U -> R`, and choose a homomorphism `phi : U -> U wr_X P` that lifts `psi`. Then `phi(sigma(s)) = (t_(s,x))_x` with trivial permutation, where `t_(s,x_0) s^-1 in K` and `t_(s,x) in K` for `x != x_0`. Add these finitely many
elements of `K` to `Q`. Let `N^` be given as above with `U` in place of `E`, and with the further relations `kappa_U(q)_1 = kappa_U(q)_2 = 1` for `q in Q`. It is finitely presented. Define `J_1`, `J_2` as before; they contain `Q`. Modulo `J_1^X` the homomorphisms `r -> phi(sigma(r))` and `r -> r^(x_0)` agree on `S`, so they agree. So for `r in J_1`
all coordinates of `phi(sigma(r))` are in `J_1`, and `kappa_U(sigma(r))_2 = theta_U(sigma(r))_1 = 1`. Thus `sigma(J_1) <= J_2`, and in the same way `sigma(J_2) <= J_1`. So `sigma^n(Q) <= J_1`, `J_2` for all `n`, and `K <= J_1`, `J_2`. The end of the argument is the same as above, and `N^ = Gamma`.

## 2. The action on the tree

Let `T` be the Bass--Serre tree of `Gamma`, `e` the edge with stabilizer `E_1 x E_2`, `v_1`, `v_2` its ends. The edges at `v_1` correspond to `C` by `w e -> w(0)`, `w in W_1`, because `theta(R) kappa(R) = R^C x| P` is the preimage of `P = F_0`. In the same way at `v_2`. So `T` is regular of degree
`|C| >= 3`. Let `T_1`, `T_2` be the half-trees of `T` without `e`, `v_i in T_i`.

**`E_2` fixes `T_1` pointwise, `E_1` fixes `T_2` pointwise.** Show by induction on `n` that they fix the vertices at distance at most `n` from `v_1`, `v_2` there. Let `n >= 1`, and let `q e`, `q in F_1`, `q(0) = x in X`, be another edge at `v_1`. Behind it lies `q T_2`. In `W_1`,
`E_2 = R^(0) = q R^(y) q^-1` with `y = q^-1(0) in X`, and `R^(y) <= theta(R) = E_1`, which fixes the vertices of `T_2` at distance at most `n - 1` from `v_2`. So `E_2` fixes those of `q T_2` at distance at most `n - 1` from `q v_2`. The other case is the same.

**`Gamma` acts faithfully.** Let `(r,s)` be in the kernel. In `W_1` it is `theta(r) kappa(s)`, which acts on the edges at `v_1` by the root permutation of `r`; this is trivial. So the element is `prod_x r_x^(x) s^(0)`. Let `x in X` and `q in F_1`, `q(0) = x`. Then `q^-1 (r,s) q` is in the kernel, and its
place `0` is `r_x`. So it is `(r', r_x)` for some `r'`. In `W_2` we see in the same way that the root permutation of `s` is trivial, and that each `s_x` is the first component of an element of the kernel. By induction all iterated sections of `r` and `s` have trivial root permutations. So `r = s = 1`.

For an edge `f = g e` and the half-tree `Y` behind `f` as seen from one of its ends, let `R_Y` be that of the groups `g E_1 g^-1`, `g E_2 g^-1` that fixes everything outside `Y`. It does not depend on `g`, since `E_1 x E_2` normalizes `E_1` and `E_2`.

**(*)** *Let `g in Gamma`, `g != 1`. There is a half-tree `Y` such that `[ [a,g], b ] = [a,b]` for all `a, b in R_Y`.* As the action is faithful, `g v != v` for some vertex `v`. At most two of the at least three edges at `v` are excluded if we ask for an edge `f` at `v` that is not on the geodesic
from `v` to `g v` and whose image `g f`, an edge at `g v`, is not on it either. Let `Y` be the half-tree behind `f` as seen from `v`. Then `Y` and `g Y` are disjoint. `h = g a^-1 g^-1` fixes everything outside `g Y`, and `b` everything outside `Y`. So they commute, and `[[a,g],b] = [a h, b] = [a,b]`.

## 3. Normal subgroups

**Item 2.** `R` is not abelian, so `M != 1`. Let `K != 1` be a normal subgroup of `Gamma`, `1 != g in K`, and `Y` as in (*). Then `[a,b] in K` for `a, b in R_Y`. `R_Y` is conjugate to `E_1` or to `E_2`. If `E_1' <= K`, then in `W_1` we have `E_1' = theta(R') = (R^X x| P)' >= (R')^(x)` for `x in X`; conjugating by
an element of `F_1` that takes `x` to `0`, `E_2' = (R')^(0) <= K`. If `E_2' <= K`, argue in `W_2`. So `M <= K`.

**Item 3, the quotient.** Let `P` be perfect. `M` contains `theta(R')_1 = (R^X x| P)'_1 >= P'_1 = P_1`. The point stabilizers of `F` are conjugate to `P` and generate `F`. So `F_1 <= M`, and in the same way `F_2 <= M`. If `F_1` becomes trivial, all `r^(c)`, `c in C`, become equal to one another, so `r^(c)` and `s^(c)` commute, being
equal to elements at different places. So `W_1` modulo the normal closure of `E_1' E_2'` is `A`, by `r^(c) q -> [r]`, and the edge group goes to it by `(r,s) -> theta_A[r] + [s]`. For `W_2` it is `(r,s) -> [r] + theta_A[s]`. Both maps `A x A -> A` are onto. So `Gamma/M`, the pushout, is `A x A` modulo the sum of their
kernels `{(r, -theta_A r)}` and `{(-theta_A s, s)}`. By the first map this is `A` modulo `{s - theta_A^2 s}`. It is abelian, so `[Gamma,Gamma] <= M`, and `M <= [Gamma,Gamma]` is clear. If `M = Gamma`, `Gamma` is simple by item 2. If `Gamma` is simple, `M = Gamma`, since `M != 1`.

**Item 3, `M` is simple.** Let `P` also have no fixed point in `X`.

- *`R'' = R'`.* Let `G = R^X x| P`, isomorphic to `R`, and let `V = G''`, normal in `G`. As `P` is perfect, `P <= G'`, and `P <= V`. So in `G/V` the element `r^(x)` equals `r^(px)` for all `p in P`. Every `x` has some `p` with `p x != x`, so `r^(x)` commutes in `G/V` with `s^(x)`. So `G/V` is abelian, and `G' <= V`.
- *`M` is transitive on the edges of `T`.* `F_1, F_2 <= M`, `F_i` is transitive on the edges at `v_i`, and `T` is connected. Elements of `Gamma` keep the two types of vertices. So `Gamma = M (E_1 x E_2)`, and every conjugate of `E_i'` in `Gamma` is a conjugate by an element of `M`.
- Let `K != 1` be normal in `M`, `1 != g in K`, and `Y` as in (*). For `a, b in R_Y' <= M` we get `[a,b] in K`, so `R_Y'' = R_Y' <= K`. This group is conjugate in `M` to `E_1'` or `E_2'`, so `K` contains one of them, and by the argument for item 2, with elements of `F_1`, `F_2 <= M`, the other. So `K` contains all conjugates of both, and `K = M`.

## 4. The examples

`b^k` has sections `b^k`, `alpha^k`, `beta^k`, so by induction on the levels `b^n = 1`, and `b` has order `n`. Let `E = P * <b>`, with `<b>` cyclic of order `n`, and

    phi : E -> E wr_X P,    phi(p) = p,    phi(b) = b^(x_0) alpha^(x_1) beta^(x_2),        pi : E -> R  the obvious map.

This is a homomorphism, and `pi` carries it to `psi`. If `f in E` has `l` syllables, every coordinate of `phi(f)` has at most `(l+1)/2`, because only the syllables from `<b>` contribute, at most one each. As in section 1, `K_n <= ker(pi)`. Let `f in ker(pi)`. If `l <= 1`, then `f = p`, which is trivial, or `f = b^k` with `n | k`; so
`f = 1`. If `l >= 2`, the permutation of `phi(f)` is trivial, and its coordinates are in `ker(pi)` and shorter, so by induction they are in `K_j` for some `j`, and `f in K_(j+1)`. So item 1 applies.

The bound on the syllables shows that all deep sections of an element of `R` lie in the finite set `P u <b>`, so `R` is contracting. **`R` is not finitely presented.** Suppose it is. Then `ker(pi)` is the normal closure of a finite set, so `ker(pi) = K_j` for some `j`. `K_j` is the kernel of the `j`-th iterate of `phi`, whose target has a subgroup of finite index isomorphic to
`E^(X^j)`. `E = P * <b>` is virtually free. So `R` is virtually torsion-free, and its free abelian subgroups have rank at most `|X|^j`. But `R` is infinite, since it is isomorphic to `R wr_X P`, so it has an element of infinite order. As `R` contains a copy of `R^(X^m)` for every `m`, it contains free abelian groups of rank `|X|^m`.
This is a contradiction for `m > j`.

Let `chi : E -> Z/n` be trivial on `P` with `chi(b) = 1`. If `phi(f) = (f_x) q`, then `chi(f) = sum over x of chi(f_x)`: both sides are homomorphisms in `f`, and they agree on `P` and on `b`. So `chi` is trivial on all `K_j`, by induction, and it factors through `R`. `R` is generated by the perfect group `P` and by `b`, so `A` is
generated by `[b]`, and it is cyclic of order `n`. `theta_A[b] = [b] + [alpha] + [beta] = [b]`. By item 3, `Gamma/[Gamma,Gamma] = A`, and `[Gamma,Gamma]` is simple. It is infinite and finitely presented, because it has finite index in `Gamma`, which is infinite and finitely presented.
