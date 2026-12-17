---
rg: 2
id: twisted-houghton-group-contains-its-own-mitosis-proof
kind: route
title: "Without one coordinate the space looks as before, so the group acts again over one cone of this coordinate, and V moves the cones"
target: twisted-houghton-group-contains-its-own-mitosis
requires:
  - twisted-brin-thompson-finite-presentation-criterion
---

**The definition.** Let `H` act faithfully on `S`. A *brick* is given by a map `u` from `S` to finite words in 0 and 1 that is the empty word at almost all points: `B(u)` is the set of all `k` in `C^S` such that `k(s)` begins with `u(s)` for all `s`. Let `i_u: C^S -> B(u)` put `u(s)` in front of `k(s)` for each `s`. An element `g` of `H` acts on `C^S` by permuting coordinates, `(gk)(gs) = k(s)`. `SV_H` is the group of all homeomorphisms `f` of `C^S` for which there are two partitions of `C^S` into bricks, `B(u_1), ..., B(u_m)` and `B(v_1), ..., B(v_m)`, and `g_1, ..., g_m` in `H`, with `f = i_(v_r) g_r i_(u_r)^-1` on `B(u_r)`.

**1. Finitely presented and simple.** `H_3` is finitely presented (Brown, *Finiteness properties of groups*, J. Pure Appl. Algebra 44 (1987), Theorem 5.1: Houghton's group on `n` rays is of type `F_(n-1)` and not of type `FP_n`). It contains all finite permutations of `S`, so it has one orbit on `S` and one on the subsets with two elements. By 2 below, the stabilizer of `s_0` is isomorphic to `H_3`, so finitely generated, and all stabilizers are conjugate. By `twisted-brin-thompson-finite-presentation-criterion` `SV_(H_3)` is finitely presented, and it is simple as the action is faithful (Belk and Zaremsky, arXiv:2001.04579, Theorem 3.4). It contains `V`, so it isn't abelian. So it is perfect, and `Hom(A, R) = 0`.

**2. A ray without its first point is a ray.** Let `s_0 = (1,0)`, and let `j: S -> S - {s_0}` move the points of the first ray one step outwards and fix the others. For a permutation `g` of `S` let `g'` be the permutation with `g'(s_0) = s_0` and `g' = j g j^-1` elsewhere. As `j` is a translation far out on each ray, `g` is in `H_3` if and only if `g'` is. So `g -> g'` is an isomorphism from `H_3` to the stabilizer of `s_0`.

**3. The group acts again.** Write a point of `C^S` as `(k_0, k)`, with `k_0` in `C` its coordinate at `s_0`, and `k` in `C^(S - {s_0})`; the bijection `j` identifies this second space with `C^S`. For `a` in `A` and a clopen set `E` in `C` let

    a_E(k_0, k) = (k_0, a k)  if k_0 is in E,      a_E(k_0, k) = (k_0, k)  otherwise.

*`a_E` lies in `A`.* `E` and its complement are finite unions of cones. Let `[w]` be a cone in `E`, and let `a = i_v g i_u^-1` on the brick `B(u)`. Let `u'` be `w` at `s_0` and `u(j^-1 s)` at the other points `s`, and `v'` in the same way. Then on `B(u')` the map `a_E` is `i_(v') g' i_(u')^-1`, since `g'` fixes `s_0`. Over the cones in the complement `a_E` is the identity. So `a_E` has the required form.

The map `a -> a_E` is a homomorphism, injective for `E` not empty. If `E` and `F` are disjoint, `a_E` and `b_F` commute and `a_(E u F) = a_E a_F`. For `p` in `V` let `p*(k_0, k) = (p k_0, k)`; this lies in `A`, and `p* a_E (p*)^-1 = a_(pE)`.

**4. The mitosis.** Let `h(a) = a_[00]`, let `s` in `V` exchange `[00]` and `[01]`, and let `d` in `V` replace the beginning `00` by `0`, `01` by `10` and `1` by `11`. Then

    s* h(a) (s*)^-1 = a_[01]  commutes with all h(b),      d* h(a) (d*)^-1 = a_[0] = a_[00] a_[01].

So `A` contains its own mitosis. QED

**The general statement.** Step 3 and step 4 use only that `g'` lies in `H` for each `g` in `H`. That `SV_H` is finitely generated if `H` is and has finitely many orbits on `S` is Theorem A of the paper of Belk and Zaremsky.
