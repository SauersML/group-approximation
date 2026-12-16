---
rg: 2
id: piecewise-projective-groups-have-no-infinite-hotel-proof
kind: route
title: Commuting perfect groups with finitely many pieces have disjoint supports, so one element for all rooms has a fixed point at each wall
target: piecewise-projective-groups-have-no-infinite-hotel
requires:
  - nonhyperlinear-by-copies-of-a-perfect-group
---

Notation as in the claim. For a group `B` of homeomorphisms of `M` let `supp(B)` be the union of the sets `supp(b)`, `b in B`; its complement is the set of common fixed points of `B`.

**Hölder's theorem.** A group of orientation-preserving homeomorphisms of the line or the circle in which only the identity has a fixed point is abelian.

## The examples are tame

A projective map that is not the identity has at most two fixed points on the projective line. A real-analytic function on a compact interval that is not constant takes each value finitely often; apply this to `h(x) - x` near a fixed point of `h`, in a local coordinate of `M`, and use that each piece is compact (after adding the point at infinity) and connected. So on each of its finitely many pieces such a homeomorphism `h` is the identity or has finitely many fixed points. Hence the set of fixed points has finitely many components, and so has `supp(h)`.

## Lemma. Let `B_1` and `B_2` be perfect subgroups of a tame group that commute with each other. Then `supp(B_1)` and `supp(B_2)` are disjoint.

*Proof.*

(1) *Let `b in B_2`. All boundary points of `supp(b)` are fixed by `B_1`.* As `B_1` commutes with `b`, it preserves `supp(b)`, and so it permutes the finitely many components of this set. On the line it preserves their order, so it preserves each one. On the circle it preserves their cyclic order, so it acts on the set of components through a finite cyclic group. As `B_1` is perfect, this action is trivial. So `B_1` preserves each component and fixes its end points. As there are finitely many components, each boundary point of `supp(b)` is such an end point. The same holds with `B_1` and `B_2` exchanged.

(2) Suppose that a point `x` lies in both supports. Let `I` be the component of `supp(B_1)` that contains `x`, and `J` the one of `supp(B_2)`. No point of `I` is fixed by `B_1`. So by (1), for each `b in B_2` the interval (or circle) `I` contains no boundary point of `supp(b)`: either `b` moves all points of `I` or none. Some `b` moves `x`, so `I` lies in `supp(b)`, hence in `J`. In the same way `J` lies in `I`. So `I = J`, and by the same argument each element of `B_1` moves all points of `J = I` or none.

(3) The end points of `I`, if there are any, are fixed by `B_1`, so `B_1` preserves `I`. By (2) the group of homeomorphisms of `I` that `B_1` induces acts freely. By Hölder's theorem it is abelian, and as `B_1` is perfect, it is trivial. But `x` lies in `I` and in `supp(B_1)`. This is a contradiction. QED

## Proof of the theorem

We may replace `L` by its image and all homomorphisms by their compositions with `phi`. So let `L` be tame.

*The map `a -> a_(k) := a_oo a_k^-1` is a homomorphism.* As `b_(k)` commutes with `A_k`, we have `(ab)_(k) = a_oo b_oo b_k^-1 a_k^-1 = a_oo b_(k) a_k^-1 = a_oo a_k^-1 b_(k) = a_(k) b_(k)`. So its image `A_(k)` is perfect. It commutes with `A_k` by hypothesis. By the lemma `A_(k)` acts trivially on `U_k := supp(A_k)`. The element `a_k` maps `U_k` to itself, and `a_oo = a_(k) a_k`. So

    (*)   a_oo = a_k  on U_k,   for all a in A and k in N.

By continuity this is also true on the closure of `U_k`. By the lemma again, the sets `U_k` are pairwise disjoint.

Fix `a in A` and let `N' = {k : a_k != 1}`. For `k in N'` choose a point `x_k` that is moved by `a_k`. It lies in `U_k`. Let `W_k` be the component of `U_k` that contains it, and `C_k` the component of `supp(a_oo)` that contains it; by (*) the point `x_k` is in this set.

If `W_k` is all of `M` for some `k`, then `U_j` is empty for all `j != k`. So `N' = {k}`, and `supp(a_oo)` is not empty. The inequality holds.

Otherwise each `W_k` has at least one end point in `M`. The end points of `W_k` in `M` are not in `U_k`, so `a_k` fixes them, and by (*) on the closure `a_oo` fixes them too. So `C_k` contains none of them, and `C_k` lies in `W_k`. As the sets `W_k` are pairwise disjoint, the components `C_k`, `k in N'`, are pairwise different. So `N'` has at most as many elements as `supp(a_oo)` has components. QED

## Proof of Corollary 1

By 1.1 of `nonhyperlinear-by-copies-of-a-perfect-group-proof` the groups `A_k` commute with each other. With (H4) the hypotheses of the theorem hold for `L = G`. Let `phi : G -> H` be a homomorphism to a tame group. In `G` each `a_k` is conjugate to `a_o`, and `a_o` to `a`. So if `phi(a) != 1`, then `phi(a_k) != 1` for all `k in N`, against the theorem, as `N` is infinite. So `phi` is trivial on `A`.

Now let `psi : G -> E` be a homomorphism to a group `E` with a central subgroup `C` such that `E/C` is tame. By what was shown, `psi(A)` lies in `C`. So it is abelian, and as `A` is perfect, `psi(A) = 1`. So `psi(z) = 1`, and `psi(z_o) = 1`, as `z_o` is conjugate to `z`. Now `z_o x = c x z_o` gives `psi(c) = 1`.

The group of all lifts of a group of homeomorphisms of the circle to the line is a central extension of it by the integers. QED

## Proof of Corollary 2

Let `phi : G -> H` have central kernel, where `H` is a group of orientation-preserving homeomorphisms of `M`, and let `A` satisfy (H2) and be generated by elements `s` of order at most two. Let `s` be one of them. Then `phi(s)` and `phi(s_o)` commute, their squares are 1, and they are conjugate in `H`. On the line an element of finite order is the identity. On the circle a finite group of orientation-preserving homeomorphisms is cyclic, so it has at most one element of order two. In both cases `phi(s) = phi(s_o)`: they are both trivial, or both the only element of order two in the group that they generate.

So `s_o = s u_s` with a central element `u_s` of `G`. Writing `z` as a product of such generators, `z_o = z u` with `u` central. By (H2) `z` commutes with `x`. So `z_o` commutes with `x`, and `z_o x = c x z_o` gives `c = 1`. QED
