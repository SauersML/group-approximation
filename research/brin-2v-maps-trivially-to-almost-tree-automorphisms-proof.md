---
rg: 2
id: brin-2v-maps-trivially-to-almost-tree-automorphisms-proof
kind: route
title: "A central element of a perfect group without finite quotients has no dilating fixed point, and finitely generated groups without such elements permute finitely many cones"
target: brin-2v-maps-trivially-to-almost-tree-automorphisms
requires:
  - thompson-v-finitely-presented-infinite-simple
  - brin-groups-nv-are-fp-and-simple
---

**Notation.** `X*` is the set of finite words, `[p]` the cone of infinite words that begin with `p`. For `k` in `Aut(X*)` and a word `a`, `k(aw) = k(a) k|_a(w)` with `k|_a` in `Aut(X*)`. Write `A_d = A_(d,1)`. Choose `r` disjoint cones in
`X^omega` and extend by the identity: this embeds `A_(d,r)` in `A_d` and `V_(d,r)(G)` in `V_d(G)`. So let `r = 1`, except in part 3. An `h` in `A_d` has *pieces*: complete prefix codes `u_1,...,u_m` and `v_1,...,v_m` and `g_i` in `Aut(X*)` with `h(u_i w) = v_i g_i(w)`.
The distance of two points of `X^omega` is `d^(-l)`, where `l` is the length of their longest common prefix.

## 1. The depth cocycle

For `x` in `[u_i]` put `c(h,x) = |v_i| - |u_i|`. On `[u_i]` the map `h` multiplies all distances by `d^(-c(h,x))`, and `X^omega` has no isolated points, so `c(h,x)` depends only on `h` and `x`. It is an integer, and
`c(gh,x) = c(g,hx) + c(h,x)`.

Let `D(h)` be the set of `x` with `hx = x` and `c(h,x) != 0`.

**Lemma 1.** `D(h)` is finite, and `g D(h) = D(g h g^(-1))` for all `g` in `A_d`.

*Proof.* Let `x` in `D(h)` lie in `[u_i]`. Then `[u_i]` and `[v_i]` both contain `x`, so one contains the other. If `|v_i| > |u_i|`, then `h` maps `[u_i]` into itself and multiplies distances by a number less than 1, so `x` is its only fixed point in
`[u_i]`. If `|v_i| < |u_i|`, the same holds for `h^(-1)` and `[v_i]`. So each piece contains at most one point of `D(h)`. If `hx = x`, then
`c(g h g^(-1), gx) = c(g,x) + c(h,x) + c(g^(-1),gx) = c(h,x)`, since `c(g^(-1),gx) = -c(g,x)`. []

## 2. The group P = C(C,Z) x| V

**Lemma 2.** `P` is perfect and has no proper subgroup of finite index. The constant function `1_C` is central in `P`. (The first statement is also in arXiv:2407.07703.)

*Proof.* The last statement is clear. Let `q` be a homomorphism from `P` to a finite or to an abelian group. Then `q(V) = 1`, because `V` is infinite, simple and not abelian. So `q(v f v^(-1)) = q(f)` for `f` in `C(C,Z)`, and `v 1_S v^(-1) = 1_(vS)`. For any two nonempty
clopen sets `S, S'` different from `C` there is a `v` in `V` with `vS = S'`, so `q(1_S) = q(1_(S'))`. Split `S` into two nonempty clopen sets: `q(1_S) = q(1_S)^2`, so `q(1_S) = 1`. The functions `1_S` with `S` as above generate `C(C,Z)`, since
`1_C = 1_S + 1_(C - S)`. So `q` is trivial. []

**Lemma 3.** Let `phi: L(Gamma) -> A_d` be a homomorphism, `gamma` in `Gamma`, and `h` the image of the constant function `gamma`. Then `D(h)` is empty.

*Proof.* The map `f -> gamma^f`, `v -> v` is a homomorphism `P -> L(Gamma)`. Let `psi: P -> A_d` be its composition with `phi`; then `psi(1_C) = h`. As `1_C` is central, `P` permutes the finite set `D(h)` through `psi`, by Lemma 1. By Lemma 2 it fixes every
point of `D(h)`. Let `x` be such a point. By the cocycle identity `p -> c(psi(p),x)` is a homomorphism `P -> Z`, so it is zero by Lemma 2. But at `p = 1_C` it is `c(h,x) != 0`. []

## 3. Finitely generated groups with D empty

**Lemma 4** (compare Le Boudec and Wesolek, arXiv:1604.04162v3, Theorem 1.4; the proof follows `almost-automorphism-torsion-subgroups-are-rf-proof`). Let `H` be a finitely generated subgroup of `A_d` with `D(h)` empty for all `h` in `H`. Then `H` is residually finite, and it has a subgroup of finite index that embeds in a
finite power of `Aut(X*)`, and in a finite power of `G` if `H` lies in `V_d(G)`.

*Proof.* Let `S = S^(-1)` be a finite generating set. Fix pieces for each `s` in `S`, with all `g_i` in `G` if `H` lies in `V_d(G)`. Let `E` be at least the length of all code words `u_i` that occur, `K >= 1` at least all `|c(s,x)|`, and `B = K d^E`.

*(a) `|c(h,x)| <= B` for all `h` in `H` and all `x`.* As `c(h^(-1),hx) = -c(h,x)`, it is enough to exclude `c(h,x) > B`. Let `h = s_m ... s_1`, `x_0 = x`, `x_i = s_i x_(i-1)` and `t(i) = c(s_i ... s_1, x)`, so `t(0) = 0` and `t(m) > B`. For each integer
`0 <= l < t(m)` let `i(l)` be the last `i` with `t(i) <= l`. Then `i(l) < m`, `t(i) > l` for all `i > i(l)`, and `l - K < t(i(l)) <= l`. So the numbers `t(i(l))` take at least `t(m)/K > d^E` values. Hence there are `i < j` among the `i(l)` such that `x_i` and `x_j` have the
same prefix `T` of length `E`, and `t(n) > t(i)` for all `n > i`. Let `n` run from `i` to `j`. By induction there are words `T_n` and `k_n` in `Aut(X*)` with

`s_n ... s_(i+1) (Tw) = T_n k_n(w)` for all infinite `w`, and `|T_n| = E + t(n) - t(i) >= E`.

For `n = i` take `T_i = T`, `k_i = 1`. For the step, `|T_n| >= E`, so `T_n = u T'` with `u` a code word of `s = s_(n+1)`, and with the piece `uw -> v g(w)` of `s` we get `s(T_n k_n(w)) = v g(T') (g|_(T') k_n)(w)`. The length changes by
`|v| - |u| = c(s, x_n)`, as `x_n` lies in `[T_n]`, and `t(n+1) >= t(i)`. For `n = j` the point `x_j` begins with `T_j` and with `T`, and `|T_j| > |T| = E`. So `T_j = Ty` with `y` not empty. The element `h' = s_j ... s_(i+1)` of `H` maps
`[T]` into itself by `Tw -> Ty k_j(w)`. This is a contraction of a complete space, so it has a fixed point `z`, and `c(h',z) = |y| > 0`. So `D(h')` is not empty, a contradiction.

*(b) If `|p| >= E + B` and `h` is in `H`, then `h(pw) = q k(w)` for all `w`, with a word `q` of length between `|p| - B` and `|p| + B` and `k` in `Aut(X*)`; and `k` is in `G` if `H` lies in `V_d(G)`.* Induction on the length `m` of `h = s_m ... s_1`. If
`s_(m-1) ... s_1` maps `pw` to `q' k'(w)`, then `|q'| >= |p| - B >= E` by (a), so `q' = u T'` for a code word `u` of `s_m`, and `s_m` maps `q' k'(w)` to `v g(T') (g|_(T') k')(w)`. The bound on the length of `v g(T')` is (a) for `h`.

*(c)* Let `n >= E + 2B` and let `F_n` be the set of all cones `h[p]` with `h` in `H` and `|p| = n`. By (b) it is a finite set of cones `[q]` with `|q| >= n - B >= E + B`, and `H` permutes it. Let `H_n` be the kernel of this action. It is
normal and of finite index. By (b) an `h` in `H_n` satisfies `h(pw) = p k_p(w)` for `|p| = n`, and `h -> (k_p)_p` is an injective homomorphism from `H_n` to `Aut(X*)^(d^n)`, or to `G^(d^n)`. An element of all `H_n` with `n >= E + 2B` maps every cone
of depth at least `E + 2B` to itself, so it is the identity. So `H` is residually finite. []

## 4. The theorem and the corollary

**Part 1.** Let `H` be the image of the constant functions. It is finitely generated, and `D(h)` is empty for all `h` in `H` by Lemma 3. Apply Lemma 4.

**Part 2.** Let `Gamma` have no nontrivial finite quotient. Then it has no nontrivial residually finite quotient, so by part 1 `phi` is trivial on the constant functions. `Gamma` is perfect, because a nontrivial finitely generated abelian group has a nontrivial finite quotient. For `gamma` in `Gamma` and a clopen set `S`
let `gamma_S` be the function with value `gamma` on `S` and `1` elsewhere. For `delta` in `Gamma` the commutator of `delta_S` with the constant function `gamma` is `[delta,gamma]_S`, so `phi([delta,gamma]_S) = 1`. As `Gamma` is perfect,
`phi(gamma_S) = 1` for all `gamma` and `S`. These functions generate `C(C, Gamma)`.

**Part 3, "only if".** Let `Gamma` be finitely generated and `L(Gamma)` a subgroup of `A_(d,r)`. By part 1 some subgroup `Gamma_0` of finite index `k` in `Gamma` embeds in `Aut(X*)^m`. By the induced action on the `k` cosets of `Gamma_0` the group `Gamma` embeds in the
permutational wreath product of `Gamma_0` with `Sym(k)`, so in that of `Aut(X*)` with `Sym(km)`. This group acts faithfully by automorphisms on the rooted tree whose root has `km` children and whose other vertices have `d` children. Let `Y` be a set
with `max(km,d)` elements and view this tree as a subtree of `Y*`; extend the action trivially to the branches that leave the subtree, that is, by `k(sa) = k(s)a` for `s` in the subtree when the first letter of `a` leads out of it. This embeds `Gamma` in `Aut(Y*)`.

**Part 3, "if".** Let `Gamma <= Aut(Y*)`. As above, enlarge `Y` so that `Y = {0,1,2,...,d-1}` with `d >= 3`. Let `Q` be the set of points of `C` that end in `000...`. It is dense in `C` and invariant under `V`. Each `q` in `Q` other than `q_0 = 000...` is
`w1000...` for exactly one binary word `w`; write `w = w(q)`. Take the disjoint union `Z` of `Y^omega` and of `d - 2` further copies `Z_2,...,Z_(d-1)` of `Y^omega`. For `2 <= j <= d-1` and `q` in `Q` let `B(j,q)` be the cone `[w(q) j]` in `Y^omega` if
`q` is not `q_0`, and `Z_j` if `q = q_0`. The sets `B(j,q)` are disjoint, each is identified with `Y^omega`, and together they are the complement of `C = {0,1}^omega` in `Z`. Let `L(Gamma)` act on `Z` as follows, for `x` in `C` and `y` in `Y^omega`:

- `v` in `V` maps `x` to `v(x)` and the point `y` of `B(j,q)` to the point `y` of `B(j,vq)`;
- `f` in `C(C,Gamma)` fixes `x` and maps the point `y` of `B(j,q)` to the point `f(q)(y)` of `B(j,q)`.

This is an action, because `v f v^(-1)` acts on `B(j,q)` by `f(v^(-1)q)`. It is faithful on `V` because `V` acts faithfully on `C`, and an element `fv` that acts trivially has `v = 1` and then `f = 1` on the dense set `Q`, so `f = 1`. It is an action by
elements of `A_(d,d-1)`:

- Let `v` map `u_i x` to `v_i x` for complete binary prefix codes `(u_i)`, `(v_i)`. If `q = u_i s 1000...`, then `vq = v_i s 1000...`. So `v` maps the cone `[u_i]` of `Y^omega` to `[v_i]` by `u_i y -> v_i y`. The remaining sets are the `B(j,q)` with `q = q_0` or
  `w(q)` a proper prefix of some `u_i`. They are finitely many, and `v` maps each of them to a set `B(j,vq)` by the identification.
- Let `f` be constant on the cones `[u]` of `C` with `|u| = n`, with value `gamma_u`. For `gamma` in `Gamma` let `k_gamma` in `Aut(Y*)` be given by `k_gamma(sja) = sj gamma(a)` for a binary word `s` and a letter `j >= 2`, and `k_gamma(s) = s`. Then `f` acts on the cone `[u]`
  of `Y^omega` by `uy -> u k_(gamma_u)(y)`, and on the finitely many other sets `B(j,q)` by `f(q)` in `Gamma`.

At last, `A_(d,d-1)` is one of the groups `A_(d,r)`. []

**Corollary.** `V` is finitely generated, infinite and simple. So it has no nontrivial finite quotient. `L(V)` is a subgroup of `2V`: let `v` in `V` act by
`(x,y) -> (vx, y)` and `f` in `C(C,V)` by `(x,y) -> (x, f(x)y)`. For `n >= 2` let `2V` act on the first two coordinates, so `L(V)` is a subgroup of `nV`. By part 2 the kernel of a homomorphism `nV -> A_(d,r)` contains
`C(C,V) != 1`. As `nV` is simple, the homomorphism is trivial. []
