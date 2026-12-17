---
rg: 2
id: curvature-identifies-closed-manifolds
kind: claim
root: true
title: "Every closed manifold of dimension at least five carries a metric whose curvature tensor identifies it up to finite covers, so curvature conditions can express exactly the properties that pass to finite covers"
---

**PROVED for every dimension `n >= 9`:** `curvature-tensor-identifies-closed-manifolds`, read by two independent readers (AIs). Dimension 9 rests on a computation: the ranks of five linear systems with 405 unknowns, modulo a prime. One reader compared the program with the equation line by line. The other rebuilt the five systems from the formula printed in the proof, with a program of their own, and found the same ranks; so did five other systems with other random numbers. From dimension 10 on the proof is by hand. **OPEN for `n = 5, 6, 7, 8`** (a plan that ends in finite computations: `research/artifacts/drafts-1217/curvature-dimensions-5-to-8-draft.md`)**.** A question of our own of 16 December 2026; for curvature we found no earlier source. Two weaker statements hold in small dimensions too: with finitely many derivatives of the curvature (`curvature-jets-identify-closed-manifolds`), and for properties of the tangent bundle (`curvature-tensor-and-tangent-bundle`).

**For triangulations the same phenomenon is in print.** D. Cooper, L. Mavrakis and P. Patel, *Combinatorial characterizations and branched manifolds* ([arXiv:2510.06514](https://arxiv.org/abs/2510.06514), 2025), study families of manifolds that are given by a finite list of allowed local triangulations. Their Theorem 6.2, applied to a closed manifold `M`, says that there is such a list whose manifolds are exactly the finite covers of `M`. They do not ask which families that pass to finite covers arise in this way, and curvature does not occur there.

## In plain words

Curvature is measured at single points. Topology is about the whole space. Famous theorems say that curvature of one kind or another forces a certain topology: if a closed surface is positively curved everywhere, it is a sphere or a projective plane. How much can curvature say in this way?

There is one obvious limit. A finite cover of a space looks the same as the space near every point. So whatever a curvature condition can express must pass to finite covers. The question is whether this is the **only** limit. If so, there is a curvature condition that a closed 5-manifold can satisfy exactly when it is simply connected, another one exactly when it is a sphere, and one for every other property that passes to finite covers. No curvature condition says "not simply connected", because projective space is covered by the sphere.

## Precise statement

All manifolds are closed, connected and smooth, of dimension `n`. `Curv` is the space of algebraic curvature tensors on `R^n`. For a metric `g` on `M` let `A(g)` in `Curv` be the set of all curvature tensors of `g`, at all points of `M` and in all orthonormal frames. It is compact and invariant under `O(n)`.

**Conjecture 1.** *Let `n >= 5`. Every `M` has a metric `g` and an `e > 0` such that every `N` that has a metric `h` with `A(h)` in the `e`-neighbourhood of `A(g)` is a finite cover of `M`.*

**Conjecture 2.** *Let `n >= 5`, and let `P` be a class of closed `n`-manifolds that contains with `M` all manifolds diffeomorphic to `M` and all finite covers of `M`. Then there is an open `O(n)`-invariant set `U` in `Curv` such that `M` is in `P` if and only if `M` has a metric with all its curvature tensors in `U`.*

The converse of Conjecture 2 is clear: a metric can be pulled back to a finite cover.

**The two conjectures are equivalent.** *2 implies 1:* take for `P` the finite covers of `M`; `A(g)` is compact in `U`, so a neighbourhood of it lies in `U`. *1 implies 2:* first, 0 is not in `A(g)`. Otherwise every closed `n`-manifold, scaled up until it is almost flat, would be a finite cover of `M`, the sphere and the torus too, and the fundamental group of `M` would be finite and infinite.
There are only countably many closed manifolds up to diffeomorphism. Take the neighbourhoods given by Conjecture 1 for the members of `P`, with compact closures that avoid 0. Scaling a metric multiplies its curvature by a constant, so we can scale them until they are pairwise disjoint. Let `U` be their union. A connected `N` with curvature in `U` has it in one of them, so `N` is a finite cover of a member of `P`. []

**Small dimensions.** For `n = 2` both are false: if a metric on the sphere has its curvature in `U`, then `U` contains a positive number, and the projective plane has a metric with that constant curvature. For `n = 3` both are false for every `M`, and for `n = 4` the exact set `A(g)` identifies `M`, while its neighbourhoods are open; both of these are written proofs that nobody but their author has read yet (`open-curvature-conditions-in-dimension-three`, `curvature-set-identifies-closed-4-manifolds`). Dimension 5 is where a count of dimensions begins to leave room (see "What is left").

## Why it would matter

- It would answer in one sentence what pointwise curvature can know about topology. So far there are single theorems: positive curvature on surfaces, positive Ricci curvature in dimension 3 (Hamilton 1982), quarter pinching (Brendle and Schoen 2009).
- "Simply connected", "is the standard sphere", "has amenable fundamental group", "is aspherical" would each be a curvature condition. None of these looks like something that can be seen at a point.
- The proof for `n >= 9` has a tool that may be useful elsewhere: control of a metric when its curvature is only known to be *close* to given values, with no bound on how fast it changes.

## What is known

- **Curvature near one value does not identify.** For `n >= 4` there are closed manifolds with curvature as near to -1 as one likes that carry no metric of constant curvature (M. Gromov and W. Thurston, *Pinching constants for hyperbolic manifolds*, Invent. Math. 1987). So `g` must have curvature that varies and that tells the points of `M` apart.
- **Some conditions say nothing.** Every closed manifold of dimension at least 3 has a metric of negative Ricci curvature (J. Lohkamp, *Metrics of negative Ricci curvature*, Ann. of Math. 1994).
- **Only one direction can hold.** Finite covers can satisfy a condition that the base does not: for positive scalar curvature see https://arxiv.org/abs/2506.13885.
- **Conditions that survive surgery** are a different, coarser kind: S. Hoelzel, *Surgery stable curvature conditions*, https://arxiv.org/abs/1303.6531.
- **Classes of metrics given by sets of tensors** are discussed as such by M. Gromov, *Sign and geometric meaning of curvature* (1991), near the end, for `O(n)`-invariant convex cones. Seen in excerpts only; there we saw no question about which classes of manifolds arise.
- **Exactly equal data with derivatives** are classical: see `curvature-jets-identify-closed-manifolds`.
- **Without compactness** the topology disappears: https://arxiv.org/abs/1009.2912.
- *The check of 16 December 2026:* six web searches, read in excerpts only, for the statement, for the question, and for the same thing in the language of local rules and of weak limits; titles in OpenAI's list of preprints. The first two items above are quoted from memory. A second round on 17 December, web and DataCite, found nobody who asked the question. arXiv's own search is still to come.

## What we can prove

1. **From dimension 9 on both conjectures hold:** `curvature-tensor-identifies-closed-manifolds`.
2. **With derivatives** both conjectures hold for every `n >= 2`, if `R` is replaced by the list `(R, ∇R, ..., ∇^m R)` with some `m` that depends on `n` only: `curvature-jets-identify-closed-manifolds`. For `n >= 5` the pair `(R, ∇R)` is enough: `curvature-tensor-and-tangent-bundle`.
3. **The curvature tensor alone, small dimensions:** in even dimensions `n >= 4` it can tell the sphere from every other closed manifold, and orientable manifolds from the others; for `n >= 5` it sees several properties of the tangent bundle: `curvature-tensor-and-tangent-bundle`.

## What is left

The analysis in the proof for `n >= 9` works in every dimension in which a generic metric has two properties at every point. Write `R` for the curvature tensor and `S` for its derivative; `ξ^2∧H` are the products of a covector squared with a symmetric tensor (Kulkarni–Nomizu).

- **G2.** `X·R` is not of the form `ξ^2∧H` for any `X ≠ 0` in `so(n)`. (The same with `S(v)` added, `v ≠ 0`, holds from dimension 5 on.)
- **G3.** If `E` in `End(R^n)` and a linear map `X : R^n -> so(n)` are such that `v -> S(Ev) - X(v)·R` satisfies the second Bianchi identity, then `E` is a multiple of 1 and `X = 0`.

A generic metric has them at every point if the tensors that violate them have codimension larger than `n`. G2 holds for a generic metric from `n = 5` on, and G3 from `n = 9` on. For G3 in the dimensions 6 to 8 there are many more equations than unknowns. For `n = 5` there are 75 equations for 74 unknowns, so G3 should fail on a 3-dimensional set in every `M^5`.

**A reduction to finitely many tensors** (ours, read as correct by one independent reader). *The bad tensors form a closed cone that is invariant under all rotations, also complex ones. If its codimension were at most `n`, it would meet every linear space of dimension `n+1`. Take a space spanned by `n+1` tensors of different weights under one circle of rotations. By Borel's fixed point theorem one of these `n+1` tensors would be bad.* So for each dimension it is enough to write down `n+1` tensors and to see that they are good, which is a computation of ranks modulo a prime.

*Dimension 9* is settled in this way. The same computation also succeeded for 10, 11 and 12, where the proof by hand does not need it.

*Dimensions 5 to 8.* There this cannot work: a tensor with a weight different from 0 has too few components, and a count of the equations of each weight shows that not enough such tensors can be good, whatever their entries are. This says nothing against the statement itself, since tensors with a weight are very special. One needs other test tensors, or an argument by the rank of `E`: for `n = 5`, where G3 should fail at some points, it is enough that solutions `(E,X) ≠ 0` with `E` of rank at most `r` have codimension larger than `n - r`.

## Attempts

1. **"The Weyl part moves faster than the Ricci part."** Contract the law (*) of attempt 6 completely. A mixture is impossible if `|a-a'|^2 - 4|Ric(a)-Ric(a')|^2 + (s(a)-s(a'))^2 > 0` for all different `a, a'` in `A(g)`. This holds for every Einstein metric.
   *Where it dies:* we cannot find such a metric on every `M`. Close to a flat torus there seems to be no room for one: in parallel frames the integral of the left side over all pairs of points vanishes to leading order. *What would save it:* a sufficiently generic Einstein metric on every closed manifold of dimension at least 5 (whether Einstein metrics always exist there is itself open), or a weaker substitute.
   Attempt 6 replaces this single number by all entries of `R ∧ R`.
2. **"The Ricci part moves faster than the Weyl part."** The opposite inequality would also exclude mixtures.
   *Where it dies:* it would make the curvature tensor a function of its traceless Ricci part. That part has one dimension less than `A(g)` for a generic metric. So this cannot happen.

### Attempts to refute the conjecture (16 December 2026, by hand, unread by others)

Notation: `Λ` = tensors `x²∧H`; `W`, `Ric0`, `s` = Weyl part, traceless Ricci part, scalar curvature; `c_n = 4(n-3)/(n-2)`.

3. **A folding map with exactly the same tensors.** Every `N` with the same tensors as a generic `(M,g)` has a map `f : N -> M`; it might fold or have degree 0.
   *Where it dies:* at the second Bianchi identity. It is a linear system for the differential of `f` and the difference of the connections, and for generic `(R, ∇R)`, `n >= 5`, its only solutions are multiples of the identity. If the two sets of tensors are exactly equal, `f` is a covering. The written proof was read by one other reader. *What would save the attempt:* dimension 4, where there are 20 equations for 40 unknowns. (There the derivatives of higher order decide, again against the attempt: `curvature-set-identifies-closed-4-manifolds`, unread.)
4. **Fine mixtures of values in `A(g)`.** Then `N` could be any manifold that carries the average.
   *Where it dies:* for small jumps, because no tangent space of a generic `A(g)` meets `Λ` outside 0 (count of dimensions done for `n = 5`). Finite mixtures built from single waves fail by a count of parameters, which is not a proof. *Large jumps* are excluded for `n >= 9` by the proof above: a smooth metric has a first scale at which its curvature changes by a fixed amount, and at that scale the mixture would be a map from flat space to `M`.
5. **A manifold on which every metric fails.**
   *Where it dies:* a generic enough Einstein metric identifies its manifold, also among nearly equal sets (sketch). So a counterexample `M` would have no such Einstein metric, and we know of no obstruction to Einstein metrics in dimension at least 5.

**What these attempts say about a proof.** Let `y` be a point of `M` with `|W|² = c_n |Ric0|²`. The tensor at `y`, turned uniformly in all directions, has constant curvature as its average, and this mixture passes every test by quadratic functions. So a proof with quadratic functions needs a metric on `M` with `|W|² ≠ c_n |Ric0|²` everywhere. Whether every closed `M` has a metric with `|W|² > c_n |Ric0|²` everywhere is open to us. There are more quadratic functions than the entries of `R ∧ R`: all products of two curvature forms are weakly continuous, a space of dimension 225 instead of 15 for `n = 5`.
The proof for `n >= 9` uses no quadratic functions, so this obstacle does not concern it.

### An older plan for a proof

6. **Quadratic laws for all jumps.** Products of curvature behave well in the limit. If metrics converge and their curvatures converge only on average, then the average of `R ∧ R` is still the product of the averages: `R ∧ R` is a divergence up to small terms, as in the Gauss–Bonnet theorem. So a fine mixture of values `a` in `A(g)` with average `c` must satisfy

    average of (a - c) ∧ (a - c)  =  0.                                  (*)

- **Small jumps.** Near one value `a` the question is whether some linear function of `t ∧ t` is positive for all `t ≠ 0` tangent to `A(g)`. The products `t ∧ t` lie in a space of dimension 1, 15, 105, 490 for `n = 4, 5, 6, 7`; the quadratic forms on the tangent space have dimension 55, 120, 231, 406. So from `n = 7` on there is room for *every* quadratic form, and for a generic metric small jumps should be impossible. (We did not prove this; it is no longer needed for `n >= 9`.)
- **Large jumps** between far apart values of `A(g)` were the open part of this plan. One would have to choose `g` on a given `M` so that (*), together with the same law for `R ∧ R ∧ R` and so on, leaves only the trivial mixture.
   *Where it stops:* at large jumps, for the reason given just above. For `n >= 9` this plan is no longer needed.
