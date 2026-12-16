---
rg: 2
id: tape-groups-multiply-bounded-classes
kind: claim
title: "The tape group of L: a functor that keeps finite generation, residual finiteness and equality of finite quotients, and turns one bounded class of degree two into infinitely many"
distinct_from:
  branch-groups-need-not-be-boundedly-acyclic: "There a class of L is carried to a larger group by averaging, and it stays one class. Here one class of L gives a class for every invariant measure on the space of tapes, so infinitely many."
  bounded-class-outside-the-span-of-integral-classes: "That page is about wreath products, where only finitely many places carry an element of L. Here a function of the tape may be different from 1 on a large set, and invariant measures see it."
---

**The picture.** A *tape* is a two-sided infinite row of symbols 0 and 1. Let `L` be a group. A *local rule* chooses for every tape an element of `L`, and it looks only at finitely many places of the tape. Local rules are multiplied tape by tape. We may also shift the tape and turn it around. All this together is the tape group `W(L)`.

**Definition.** Let `X = {0,1}^Z` with the product topology, and let `D` be the infinite dihedral group, which acts on `X` by shifts and reflections. Let `C(X,L)` be the group of locally constant functions from `X` to `L`, with pointwise product. `D` acts on it by `(d.f)(x) = f(d^-1 x)`. Put

    W(L)  =  C(X,L) x| D      (semidirect product).

**Theorem.** Let `L` be a group.

1. If `L` is finitely generated and perfect, then `W(L)` is finitely generated.
2. If `L` is residually finite, then `W(L)` is residually finite.
3. If `L` and `L'` have isomorphic profinite completions, then so have `W(L)` and `W(L')`.
4. If `H_b^2(L; R) = 0`, then `H_b^2(W(L); R) = 0`. If `H_b^2(L; R)` is not 0, then `H_b^2(W(L); R)` has infinite dimension. More exactly, let `M` be the space of finite signed measures on `X` that are invariant under `D`. For `m` in `M` and a bounded cocycle `c` on `L` the average of `c` over the tape with weight `m` is a bounded cocycle on `W(L)`, and this gives an injective linear map from `M (x) H_b^2(L; R)` to `H_b^2(W(L); R)`.
5. Let `L` be perfect, and let `Q( . )` be the space of homogeneous quasimorphisms. Every `q` in `Q(W(L))` is determined by its restriction to `C(X,L)`. If `Q(L)` is spanned by one element `r`, then these restrictions are exactly the functions `f -> integral of r(f(x)) dm(x)`, with `m` in `M`. So `Q(W(L))` has infinite dimension if `r` is not 0.

**Why it works.** In a wreath product `L wr Z` a class of `L` dies, because the integers have no finite invariant measure. (Monod proved much more: all bounded cohomology of `L wr Z` with real coefficients vanishes, [arXiv:2112.13741](https://arxiv.org/abs/2112.13741).) The space of tapes has very many invariant measures: one for every bias of a coin, and one for every periodic tape. And the group is still finitely generated, since the commutator of two rules lives where both of them live.

**Used for two printed questions.** `one-automorphism-flips-infinitely-many-quasimorphisms` (Fournier-Facio and Wade) and `infinite-bounded-cohomology-is-not-a-profinite-property` (Fournier-Facio).

**What is from others.** Groups of locally constant functions with a shift, and the commutator trick for finite generation, are standard. The exact sequence for bounded cohomology in degree two is due to Bouarich for discrete groups, and to Burger and Monod in general. We did not look for this functor in the literature under other names.

**Status.** Proved in `tape-groups-multiply-bounded-classes-proof`. One AI agent of the project who had not seen it before was asked to find an error. It checked every step by hand and found none. No human expert has read it.

**What stays open.** Degrees above two: is `H_b^n(W(L); R)` given by the invariant measures with values in `H_b^n(L; R)`? Is there a finitely presented group that does the same?
