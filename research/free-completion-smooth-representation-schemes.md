---
rg: 2
id: free-completion-smooth-representation-schemes
kind: claim
title: If a finitely generated group has the finite quotients of the free group F_n, then its representation schemes are smooth over Z with irreducible fibres and have the point counts of GL_k^n, and dim Z^1(G,V) = n dim V for every finite-dimensional V over every field
---

**Setting.** `G` is a finitely generated group and `n >= 1`. The hypothesis is that the profinite completion of `G` is isomorphic to that of the free group `F_n`; equivalently, `G` and `F_n` have the same finite quotients. Residual finiteness of `G` is not assumed. For `k >= 1` let `X_k = Hom(G,GL_k)`, the affine scheme of finite type over `Z` with `X_k(A) = Hom(G,GL_k(A))` for every commutative ring `A`.

**Statement.**

1. For every field `K` and every finite-dimensional representation `V` of `G` over `K`, `dim Z^1(G,V) = n dim V`. So `dim H^1(G,V) = (n-1) dim V + dim V^G`.
2. `X_k` is smooth over `Z` of relative dimension `n k^2`, all its geometric fibres are irreducible, and `|X_k(A)| = |GL_k(A)|^n` for every finite commutative ring `A`.
3. Let `N_k` be the intersection of the kernels of all homomorphisms from `G` to `GL_k(K)`, `K` any field. Then `G/N_k` embeds in `GL_k(C)`.
4. If `n >= 2`, then no homomorphism from `G` onto `Z` has a finitely generated kernel, and `G` is not an ascending HNN extension of a finitely generated group. So the Bieri--Neumann--Strebel invariant `Sigma^1(G)` is empty.

**Meaning.** A counterexample to Remeslennikov's question cannot be told from a free group by the dimension of any first cohomology group with finite-dimensional coefficients, by obstructions to deforming representations, or by counting representations over finite rings. In particular, for `n >= 2` no representation of `G` of positive dimension, over any field, has `H^1(G,V) = 0`.

**What was known.** Jaikin-Zapirain, *The finite and solvable genus of finitely generated free and surface groups* (https://matematicas.uam.es/~andrei.jaikin/preprints/profinitefree.pdf), proves that `X_k` over `F_p` is irreducible for such `G` (proof of Proposition 2.10, with Theorem 2.12) and derives that `G` is residually-`p`, if it is residually finite, for every `p` (Theorem 1.1). His Lemma 2.9 compares the profinite completions of the coordinate rings over a finite field, and smoothness over `F_p` is implicit in it. The passage to `Z`, to characteristic zero and to arbitrary `V` is short. It was not found in print in the searches of 2026-12-15, and this is not a priority claim.

**What does not follow.** Nothing here shows that `G` is free. In item 3 it is not shown that the kernel `N_k` is trivial for some `k`, even if `G` is residually finite. Item 1 does not bound the second cohomology of `G`.

## Attempts

**Using this to answer Remeslennikov's question.** The hope was that a group that is not free has a singular point or a component of wrong dimension on some representation scheme. The statement shows that this never happens if the completion is free, so representation schemes alone cannot decide the question. What would revive it: a reason why a finitely generated group whose representation schemes in all ranks are smooth, irreducible and of dimension `n k^2` must be free.

**A faithful representation.** If `N_k = 1` for some `k`, then `G` is a linear group with a large family of representations, and valuations give actions of `G` on Bruhat--Tits buildings, for `k = 2` on trees. The step that breaks is the control of the edge stabilizers, which need not be small.
