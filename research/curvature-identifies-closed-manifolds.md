---
rg: 2
id: curvature-identifies-closed-manifolds
kind: claim
root: true
title: "Every closed manifold of dimension at least five carries a metric whose curvature tensor identifies it up to finite covers, so curvature conditions can express exactly the properties that pass to finite covers"
---

**OPEN. A question of our own of 16 December 2026; we found no earlier source for it.** A weaker form is proved and was read as correct by one independent reader (an AI): the statement is true if finitely many derivatives of the curvature may be used too, see `curvature-jets-identify-closed-manifolds`. Further partial results have proofs of ours that nobody else has read yet (see "What we can prove"): one derivative is enough from dimension 5 on, and in even dimensions the curvature tensor alone can tell the sphere from every other closed manifold.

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

**Small dimensions.** For `n = 2` both are false: if a metric on the sphere has its curvature in `U`, then `U` contains a positive number, and the projective plane has a metric with that constant curvature. For `n = 3` and `n = 4` we make no claim. Dimension 5 is where a count of dimensions begins to leave room (see "The wall").

## Why it would matter

- It would answer in one sentence what pointwise curvature can know about topology. So far there are single theorems: positive curvature on surfaces, positive Ricci curvature in dimension 3 (Hamilton 1982), quarter pinching (Brendle and Schoen 2009).
- "Simply connected", "is the standard sphere", "has amenable fundamental group", "is aspherical" would each be a curvature condition. None of these looks like something that can be seen at a point.
- The proof needs a tool that would be useful elsewhere: control of a metric when its curvature is only known to be *close* to given values, with no bound on how fast it changes.

## What is known

- **Curvature near one value does not identify.** For `n >= 4` there are closed manifolds with curvature as near to -1 as one likes that carry no metric of constant curvature (M. Gromov and W. Thurston, *Pinching constants for hyperbolic manifolds*, Invent. Math. 1987). So `g` must have curvature that varies and that tells the points of `M` apart.
- **Some conditions say nothing.** Every closed manifold of dimension at least 3 has a metric of negative Ricci curvature (J. Lohkamp, *Metrics of negative Ricci curvature*, Ann. of Math. 1994).
- **Only one direction can hold.** Finite covers can satisfy a condition that the base does not: for positive scalar curvature see https://arxiv.org/abs/2506.13885.
- **Conditions that survive surgery** are a different, coarser kind: S. Hoelzel, *Surgery stable curvature conditions*, https://arxiv.org/abs/1303.6531.
- **Without compactness** the topology disappears: https://arxiv.org/abs/1009.2912.
- *The check of 16 December 2026:* six web searches, read in excerpts only, for the statement, for the question, and for the same thing in the language of local rules and of weak limits; titles in OpenAI's list of preprints. The first two items above are quoted from memory. arXiv itself was not searched.

## What we can prove

**With derivatives** (read by one independent reader). *Both conjectures hold for every `n >= 2` if the curvature tensor `R` is replaced by the list `(R, ∇R, ..., ∇^m R)` with some `m` that depends on `n` only.* Proof: `curvature-jets-identify-closed-manifolds-proof`. *For `n >= 5` the pair `(R, ∇R)` is enough* (this sentence has not been read by anybody else yet).

*Idea.* For a generic metric this list, up to rotation, embeds `M` in a manifold `Q`. If the list of `N` is close to that of `M`, project `N` in `Q` to the nearest point of `M`. The last derivative in the list controls the differential of this map, so it is a local diffeomorphism from a closed manifold, hence a finite cover. []

**With the curvature tensor alone**, as in the conjectures (not yet read by anybody else):

1. *The sphere.* For every even `n >= 4` there is an open `O(n)`-invariant set `U` in `Curv` such that a closed `n`-manifold has a metric with curvature in `U` if and only if it is diffeomorphic to the standard sphere. Every condition that the round metric satisfies, such as positive or pinched curvature, allows projective space too. In odd dimensions `n >= 5`, `n ≠ 7`, there is still a `U` that `S^n` satisfies and projective space does not.
2. *Orientation.* For even `n >= 4`, "orientable" is a curvature condition.
3. *Properties of the tangent bundle.* For `n >= 5` the following are curvature conditions: to have a field of `k`-planes; to have an almost complex structure; for even `n`, to have Euler characteristic 0; for `n` divisible by 4, to be orientable and spin.

*Idea.* For a generic metric on `M` the curvature tensor at a point determines the point and, up to sign, the frame. So a closed `N` with nearly the same curvature tensors has a map `f : N -> M` with `TN = L ⊗ f*TM` for some line bundle `L`. For the sphere, choose the generic metric close to the round one; then `N` is the sphere or projective space (Brendle and Schoen), and the second is not orientable. In odd dimensions other than 7 projective space has the wrong tangent bundle (Adams). []

What is missing for the conjectures is that `f` can be deformed to a covering, **without any derivative of the curvature**.

## The wall

If only `R` is close, the map `f : N -> M` still exists, but nothing controls its differential. The curvature of `N` could jump back and forth, at finer and finer scales, between values that belong to different points of `M`. Then the map could fold, and `N` could be anything.

At very fine scales such jumps obey a linear law, the linearised Bianchi identity. A single wave in direction `x` changes the curvature by a tensor of the form `(x·x) ∧ H`, with `H` symmetric (Kulkarni–Nomizu product). These tensors form a cone of dimension `(n^2+n-2)/2`. The set `A(g)` has dimension at most `n(n+1)/2`, and `Curv` has dimension `n^2(n^2-1)/12`. From `n = 5` on, two points of a generic `A(g)` should not differ by such a wave.
But excluding single waves does not exclude all fine mixtures. **To exclude them is the wall.**

## The idea

Products of curvature behave well in the limit. If metrics converge and their curvatures converge only on average, then the average of `R ∧ R` is still the product of the averages: `R ∧ R` is a divergence up to small terms, as in the Gauss–Bonnet theorem. So a fine mixture of values `a` in `A(g)` with average `c` must satisfy

    average of (a - c) ∧ (a - c)  =  0.                                  (*)

- **Small jumps.** Near one value `a` the question is whether some linear function of `t ∧ t` is positive for all `t ≠ 0` tangent to `A(g)`. The products `t ∧ t` lie in a space of dimension 1, 15, 105, 490 for `n = 4, 5, 6, 7`; the quadratic forms on the tangent space have dimension 55, 120, 231, 406. So from `n = 7` on there is room for *every* quadratic form, and for a generic metric small jumps should be impossible. To be proved.
- **Large jumps** between far apart values of `A(g)` are the open part. One has to choose `g` on a given `M` so that (*), together with the same law for `R ∧ R ∧ R` and so on, leaves only the trivial mixture.

## Attempts

1. **"The Weyl part moves faster than the Ricci part."** Contract (*) completely. A mixture is impossible if `|a-a'|^2 - 4|Ric(a)-Ric(a')|^2 + (s(a)-s(a'))^2 > 0` for all different `a, a'` in `A(g)`. This holds for every Einstein metric.
   *Where it dies:* we cannot find such a metric on every `M`. Close to a flat torus there seems to be no room for one: in parallel frames the integral of the left side over all pairs of points vanishes to leading order. *What would save it:* a sufficiently generic Einstein metric on every closed manifold of dimension at least 5 (whether Einstein metrics always exist there is itself open), or a weaker substitute.
   The idea above replaces this single number by all entries of `R ∧ R`.
2. **"The Ricci part moves faster than the Weyl part."** The opposite inequality would also exclude mixtures.
   *Where it dies:* it would make the curvature tensor a function of its traceless Ricci part. That part has one dimension less than `A(g)` for a generic metric. So this cannot happen.

### Attempts to refute the conjecture (16 December 2026, by hand, unread by others)

Notation: `Λ` = tensors `x²∧H`; `W`, `Ric0`, `s` = Weyl part, traceless Ricci part, scalar curvature; `c_n = 4(n-3)/(n-2)`.

3. **A folding map with exactly the same tensors.** Every `N` with the same tensors as a generic `(M,g)` has a map `f : N -> M`; it might fold or have degree 0.
   *Where it dies:* at the second Bianchi identity. It is a linear system for the differential of `f` and the difference of the connections, and for generic `(R, ∇R)`, `n >= 5`, its only solutions are multiples of the identity. If the two sets of tensors are exactly equal, `f` is a covering. A written proof exists and waits for a second reader. *What would save the attempt:* dimension 4, where there are 20 equations for 40 unknowns.
4. **Fine mixtures of values in `A(g)`.** Then `N` could be any manifold that carries the average.
   *Where it dies:* for small jumps, because no tangent space of a generic `A(g)` meets `Λ` outside 0 (count of dimensions done for `n = 5`). Finite mixtures built from single waves fail by a count of parameters, which is not a proof. *What is left:* large jumps.
5. **A manifold on which every metric fails.**
   *Where it dies:* a generic enough Einstein metric identifies its manifold, also among nearly equal sets (sketch). So a counterexample `M` would have no such Einstein metric, and we know of no obstruction to Einstein metrics in dimension at least 5.

**What these attempts say about a proof.** Let `y` be a point of `M` with `|W|² = c_n |Ric0|²`. The tensor at `y`, turned uniformly in all directions, has constant curvature as its average, and this mixture passes every test by quadratic functions. So a proof with quadratic functions needs a metric on `M` with `|W|² ≠ c_n |Ric0|²` everywhere. Whether every closed `M` has a metric with `|W|² > c_n |Ric0|²` everywhere is open to us. There are more quadratic functions than the entries of `R ∧ R`: all products of two curvature forms are weakly continuous, a space of dimension 225 instead of 15 for `n = 5`.
