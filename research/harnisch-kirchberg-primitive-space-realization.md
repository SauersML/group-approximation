---
rg: 2
id: harnisch-kirchberg-primitive-space-realization
kind: claim
title: "A sober T0 space whose lattice of open sets embeds in that of a locally compact Polish space, keeping all unions and all interiors of intersections, is the primitive ideal space of a separable nuclear C*-algebra (Harnisch and Kirchberg)"
---
**Source.** Hergen Harnisch and Eberhard Kirchberg, *The inverse problem for primitive ideal spaces*, [arXiv:2401.05917](https://arxiv.org/abs/2401.05917), Theorem 1.4 and Corollary 1.5. Written in 2005 and put on the arXiv on 11 January 2024.

**Status.** A preprint; we know of no refereed version. We quote the theorem and did not check its proof. The survey of Schafhauser, Tikuisis and White ([arXiv:2506.10902](https://arxiv.org/abs/2506.10902), page 65, after Problem LXXI) states it as their main theorem and calls the paper unpublished.

## Statement

For a space `X` let `O(X)` be the lattice of its open sets.

**Theorem 1.4.** Let `X` be a sober T0 space, `P` a locally compact Polish space, and `Ψ` a map from `O(X)` to `O(P)` with

- (I) `Ψ(U) = P` exactly for `U = X`, and `Ψ(∅) = ∅`;
- (II) `Ψ` of the interior of an intersection is the interior of the intersection of the images, for every family of open sets;
- (III) `Ψ` of a union is the union of the images, for every family of open sets;
- (IV) `Ψ` is one to one.

Then there are a separable inductive limit `E` of type I C*-algebras and an automorphism `σ` of `E` such that `X` is homeomorphic to the primitive ideal space of the crossed product `E ⋊ Z` by `σ`. This algebra is separable and nuclear: type I algebras are nuclear, and inductive limits and crossed products by `Z` keep this.

**Corollary 1.5.** A T0 space is the primitive ideal space of a separable nuclear C*-algebra if and only if it is sober and there is a continuous map to it from a locally compact Polish space that is *pseudo-open* and *pseudo-epimorphic* (Definition 1.3 there).

**A case that is easy to use.** If `π` is a continuous open map from `P` onto `X`, then `Ψ(U) = π^-1(U)` has the properties (I) to (IV). For (II): if `W` is the interior of the intersection of the sets `π^-1(U_i)`, then `π(W)` is open and lies in every `U_i`, so `W` lies in `π^-1` of the interior of their intersection; the other inclusion is continuity. The paper says this too, before Definition 1.1.
