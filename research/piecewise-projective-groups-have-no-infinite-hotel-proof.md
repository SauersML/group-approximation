---
rg: 2
id: piecewise-projective-groups-have-no-infinite-hotel-proof
kind: route
title: A commutator that acts in all rooms at once moves a whole interval in each room, and only finitely many rooms can share one interval
target: piecewise-projective-groups-have-no-infinite-hotel
requires:
  - nonhyperlinear-by-copies-of-a-perfect-group
---

Notation as in the claim. For a group `B` of homeomorphisms of `M` let `supp(B)` be the union of the sets `supp(b)`, `b in B`; its complement is the set of common fixed points of `B`. The boundary points of a component of `supp(B)` are fixed by `B`. `[B,B]` is the commutator subgroup.

**Hölder's theorem.** A group of orientation-preserving homeomorphisms of the line or the circle in which only the identity has a fixed point is abelian.

**Cyclic order.** Let `h` be tame, and let `Comp(h)` be the finite set of components of `supp(h)`. A homeomorphism that commutes with `h` permutes `Comp(h)`. On the line it keeps the order of the components, so it preserves each one. On the circle it keeps their cyclic order. *Let `Z(h)` be the group of all permutations of `Comp(h)` that keep the cyclic order (on the line: the trivial group).* It is a finite cyclic group, and only its identity fixes an element of `Comp(h)`.

## The examples are tame

A projective map that is not the identity has at most two fixed points on the projective line. A real-analytic function on a compact interval that is not constant takes each value finitely often; apply this to `h(x) - x` near a fixed point of `h`, in a local coordinate of `M`, and use that each piece is compact (after adding the point at infinity) and connected. So on each of its finitely many pieces such a homeomorphism `h` is the identity or has finitely many fixed points. Hence the set of fixed points has finitely many components, and so has `supp(h)`.

## 1. Two commuting groups

Let `B_1` and `B_2` be subgroups of a tame group that commute with each other, and `D_i = [B_i,B_i]`.

**(1.1)** *`D_1` fixes all boundary points of `supp(b)`, for each `b in B_2`; and the same with 1 and 2 exchanged.* `B_1` acts on `Comp(b)` through the abelian group `Z(b)`. So `D_1` preserves each component and fixes its end points. As there are finitely many components, each boundary point of `supp(b)` is such an end point.

**(1.2)** *Let `x` lie in `supp(D_1)` and in `supp(D_2)`, let `I` be the component of `supp(D_1)` that contains `x`, and `J` that of `supp(D_2)`. Then `I = J`; each element of `B_1` and each element of `B_2` moves all points of `I` or none; and `I` is not all of `M`.*
No point of `I` is fixed by `D_1`. So by (1.1) `I` contains no boundary point of `supp(b)`, `b in B_2`: each `b in B_2` moves all points of `I` or none. Some `b in D_2` moves `x`, so `I` lies in `supp(D_2)`, hence in `J`. Exchange 1 and 2: `J` lies in `I`, and each element of `B_1` moves all points of `J = I` or none. If `I = M`, then `B_1` acts freely on `M`, so it is abelian by Hölder's theorem, and `D_1` is trivial, against `x in supp(D_1)`.

So `I` is an open interval, with one or two end points in `M`, and `D_1` and `D_2` preserve it. An element that preserves `I` and moves all of its points moves them all in the same direction, forwards or backwards.

**(1.3)** *Let `x` and `I` be as in (1.2), and let `d in D_2` move `x`. Then `I` is in `Comp(d)`. Let `u in D_1` move the points of `I`. Then there is `t in B_1` such that `u` moves all points of the interval `tI` in the direction opposite to that in which it moves the points of `I`. In particular `tI != I`, so this cannot happen on the line.*

*Proof.* The component of `supp(d)` that contains `x` lies in `J = I`, and `d` moves all points of `I`. So `I` is in `Comp(d)`. `B_1` commutes with `d` and acts on `Comp(d)` through a subgroup of `Z(d)`. Let `I_1 = I, I_2, ..., I_m` be the orbit of `I`, and `K` the stabilizer of `I` in `B_1`. By the remark on `Z(d)`, `K` is the kernel of the action, so it is normal and preserves each `I_i`, and `B_1/K` is cyclic. So `D_1` lies in `K`.

Each element `k` of `K` moves all points of `I_i` or none: write `I_i = tI` with `t in B_1` and use (1.2) for `t^-1 k t`. So the group of homeomorphisms of `I_i` induced by `K` acts freely. By Hölder's theorem it is abelian.

We may suppose that `d` moves the points of `I` forwards; then it does the same on each `I_i = tI`, as `d = t d t^-1` and `t` preserves the orientation. Choose a coordinate `I_i -> R`, preserving the direction, in which `d` is `y -> y + 1`. An element `k in K` commutes with `d`; let `r_i(k)` be its translation number, the limit of `k^n(y)/n`. It does not depend on `y` or on the coordinate. As the elements of `K` commute with each other on `I_i`, `r_i : K -> R` is a homomorphism. If `k` moves the points of `I_i` forwards, then `k(y) - y` is a positive continuous function with period 1, so it is at least some `e > 0`, and `r_i(k) > 0`. In the same way for backwards. So the sign of `r_i(k)` is the direction in which `k` moves the points of `I_i`.

Let `t in B_1` map `I_i` to `I_j`. As `t` commutes with `d`, `r_j(t k t^-1) = r_i(k)`. So the homomorphism `r = r_1 + ... + r_m` from `K` to `R` satisfies `r(t k t^-1) = r(k)` for all `t in B_1`. Its kernel `K'` is therefore normal in `B_1`, and `K/K'` is central in `B_1/K'`. As `B_1/K` is cyclic, `B_1/K'` is abelian. So `D_1` lies in `K'`, that is, `r(u) = 0`. But `r_1(u) != 0`. So some `r_i(u)` has the opposite sign. QED

**(1.4)** *Let `u in D_1` and `v in D_2`, `u != 1`. Then some component of `supp(uv)` lies in `supp(u)`.*

*Proof.* By (1.1) `v` fixes the boundary points of `supp(u)`; `u` fixes them too. So `uv` fixes them, and it is enough to find a point of `supp(u)` that `uv` moves: the component of `supp(uv)` that contains it contains no boundary point of `supp(u)`.

Let `x` be a point that `u` moves. If `v` fixes `x`, then `uv(x) = u(x) != x`. If `v` moves `x`, we are in the situation of (1.2), and `u` and `v` move all points of `I`. If they move them in the same direction, `uv` moves `x`. If not, take `tI` from (1.3). As `v` commutes with `t in B_1`, it moves the points of `tI` in the same direction as those of `I`. And `u` moves them in the direction opposite to its direction on `I`. So on `tI` both have the same direction, and `uv` moves all points of `tI`, a subset of `supp(u)`. QED

## 2. Many commuting groups

**(2.1)** *Let `P_k`, `k in N`, be subgroups of a tame group that commute with each other, let `u_k in [P_k,P_k]` for each `k`, and let `y` be a point of `M`. Then only finitely many `u_k` move `y`. On the line at most one of them does.*

*Proof.* On the line this follows from (1.3), which is contradictory there. On the circle suppose that some `u_k` moves `y`; call one such index 0, and let `k` be another one. Let `I` be the component of (1.2) for `P_k` and `P_0`; it is the component of `supp([P_0,P_0])` that contains `y`, so it does not depend on `k`. By (1.3) with `d = u_0`, `I` is in `Comp(u_0)`. Let `M_k`, a subgroup of the finite cyclic group `Z(u_0)`, be the group of permutations of `Comp(u_0)` that `P_k` induces.

Let also `u_l` move `y`, with `l` different from `k` and 0. Then `M_k != M_l`. For let `M_k = M_l`. By (1.3) there is `t in P_k` such that `u_k` moves the points of `tI` and of `I` in opposite directions. There is `s in P_l` that induces the same permutation of `Comp(u_0)` as `t`; so `sI = tI`. But `s` commutes with `u_k` and preserves the orientation, so `u_k` moves the points of `sI` in the same direction as those of `I`. This is a contradiction.

So the number of `k` for which `u_k` moves `y` is at most 1 plus the number of subgroups of `Z(u_0)`. QED

## 3. Proof of the theorem

We may replace `L` by its image and all homomorphisms by their compositions with `phi`. So let `L` be tame.

*The map `b -> b_(k) := b_oo b_k^-1` is a homomorphism from `P` to `L`.* As `c_(k)` commutes with `P_k`, we have `(bc)_(k) = b_oo c_oo c_k^-1 b_k^-1 = b_oo c_(k) b_k^-1 = b_oo b_k^-1 c_(k) = b_(k) c_(k)`. Let `P_(k)` be its image. It commutes with `P_k`.

Let `a in [P,P]`. Then `a_k in [P_k,P_k]`, `a_(k) in [P_(k),P_(k)]` and `a_oo = a_(k) a_k = a_k a_(k)`, as the two factors commute. Let `N' = {k : a_k != 1}`. By (1.4), for `B_1 = P_k`, `B_2 = P_(k)`, `u = a_k` and `v = a_(k)`, there is for each `k in N'` a component `C_k` of `supp(a_oo)` that lies in `supp(a_k)`. There are finitely many components. By (2.1) each of them is `C_k` for only finitely many `k`, on the line for at most one. So `N'` is finite, and on the line it has at most as many elements as `supp(a_oo)` has components.

Let now `P` be perfect and `M` the circle. Then `P_k = [P_k,P_k]` acts trivially on `Comp(h)` for each `h` that commutes with it, since `Z(h)` is abelian. So `tI = I` in (1.3), which is a contradiction. So at most one `a_k` moves a given point, and we get the same inequality as on the line. QED

## 4. Proof of Corollary 1

(H4) gives the hypotheses of the theorem for `L = G`, and `A` lies in `[P,P]` by (H0). Let `phi : G -> H` be a homomorphism to a tame group. In `G` each `a_k`, `a in A`, is conjugate to `a_o` by (H3), and `a_o` to `a`. So if `phi(a) != 1`, then `phi(a_k) != 1` for all `k in N`, against the theorem, as `N` is infinite. So `phi` is trivial on `A`.

Now let `psi : G -> E` be a homomorphism to a group `E` with a central subgroup `C` such that `E/C` is tame. By what was shown, `psi(A)` lies in `C`. For `a in A`, `a_k` lies in `[P_k,P_k]`, and `P_k` lies in `A`. So `psi(a_k)` lies in the commutator subgroup of the abelian group `psi(A)`, and it is 1. As `a` is conjugate to `a_k`, `psi(a) = 1`. So `psi(z) = 1` and `psi(z_o) = 1`, as `z_o` is conjugate to `z`. Now `z_o x = c x z_o` gives `psi(c) = 1`.

The group of all lifts of a group of homeomorphisms of the circle to the line is a central extension of it by the integers. QED

## 5. Proof of Corollary 2

Let `phi : G -> H` have central kernel, where `H` is a group of orientation-preserving homeomorphisms of `M`, and let `A` satisfy (H2) and be generated by elements `s` of order at most two. Let `s` be one of them. Then `phi(s)` and `phi(s_o)` commute, their squares are 1, and they are conjugate in `H`. On the line an element of finite order is the identity. On the circle a finite group of orientation-preserving homeomorphisms is cyclic, so it has at most one element of order two. In both cases `phi(s) = phi(s_o)`: they are both trivial, or both the only element of order two in the group that they generate.

So `s_o = s u_s` with a central element `u_s` of `G`. Writing `z` as a product of such generators, `z_o = z u` with `u` central. By (H2) `z` commutes with `x`. So `z_o` commutes with `x`, and `z_o x = c x z_o` gives `c = 1`. QED

## 6. Commuting commutator subgroups on the circle can share an interval

This shows that (1.3) is needed. Let `p` and `q` be coprime and greater than 1. Cut the circle into `pq` equal arcs, numbered by the pairs `(i,j) in Z/p x Z/q` such that the rotation by one arc adds `(1,1)`, and choose on one arc a homeomorphism `f` without fixed points in the interior; carry it to all arcs by rotations. Let `B_1` be generated by the rotation that adds `(1,0)` and by the map `f_1` that is `f` on the arcs `(0,j)`, for all `j`, and the identity elsewhere. Let `B_2` be generated by the rotation that adds `(0,1)` and by the map `f_2` that is `f` on the arcs `(i,0)`, for all `i`, and the identity elsewhere. The two groups commute. The commutator of `f_1` with the first rotation is `f` or its inverse on the arcs `(0,j)` and on the arcs `(i,j)` with one other `i`. So the commutator subgroups of `B_1` and of `B_2` both move all points in the interior of all arcs. For `f` piecewise projective with finitely many pieces all these maps are so (take the projective line with the rotations of `PSO(2)`).

In the same way, with pairwise coprime numbers `p_1, ..., p_n` greater than 1, arcs numbered by the product of the `Z/p_i`, and `B_i` generated by the rotation that adds 1 in place `i` and by the map that is `f` on the arcs with number 0 in place `i`, one gets `n` commuting groups whose commutator subgroups all move all points in the interior of all arcs (a remark of the referee).
