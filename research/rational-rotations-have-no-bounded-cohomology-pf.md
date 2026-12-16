---
rg: 2
id: rational-rotations-have-no-bounded-cohomology-pf
kind: route
title: "Pass to the simply connected cover, where the archimedean factor is compact, and come back through an abelian quotient"
target: rational-rotations-have-no-bounded-cohomology
requires: [rational-and-real-points-share-bounded-cohomology]
---

We use these known rules [FM, Proposition 4.1], where [FM] is Monod, [arXiv:2407.01709v3](https://arxiv.org/abs/2407.01709v3). For discrete groups:

- (i) if a normal subgroup with amenable quotient is boundedly acyclic, then so is the group;
- (iii) a product of finitely many boundedly acyclic groups is boundedly acyclic;
- (iv) the quotient of a boundedly acyclic group by an amenable normal subgroup is boundedly acyclic.

**Proof of the theorem.** Let `π: 𝔾~ -> 𝔾` be the simply connected cover. Its kernel `μ` is finite and central. `𝔾~` is a product of finitely many simply connected, almost `K`-simple groups `𝔾_1, ..., 𝔾_r`. Let `v` be an archimedean place. The map `𝔾~(K_v) -> 𝔾(K_v)` has a finite kernel and a closed image, and it is proper. So `𝔾~(K_v)` is compact, and so is each `𝔾_i(K_v)`.

By `rational-and-real-points-share-bounded-cohomology` the group `H_b^n(𝔾_i(K); R)` is isomorphic to `H_cb^n` of a compact group. This is zero for `n > 0`. So each `𝔾_i(K)` is boundedly acyclic. By (iii) the product `𝔾~(K)` is boundedly acyclic, and by (iv) its image `N = π(𝔾~(K))` in `𝔾(K)` is boundedly acyclic.

The exact sequence of Galois cohomology

    𝔾~(K) -> 𝔾(K) -> H^1(K, μ)

shows that `N` is the kernel of the second map. Since `μ` is central, this map is a homomorphism into an abelian group. So `N` is normal in `𝔾(K)` with an abelian quotient, and (i) finishes the proof. ∎

**The examples.** For `n >= 3` the group `SO_n` of the form `x_1^2 + ... + x_n^2` is connected and semisimple, and `SO_n(R)` is compact. For `n = 1, 2` the group `SO_n(Q)` is abelian. The norm one group of the Hamilton quaternions is simply connected and almost simple, and its real points form the group `SU(2)`. The group `SU_n` for `Q(i)/Q` is an algebraic group over `Q` whose real points form the compact group `SU(n)`; it is simply connected and almost simple for `n >= 2`.

**Infinitely many primes.** Let `S` be an infinite set of primes, `𝔾 = SO_3` and `Δ = SO_3(Z[1/p : p in S])`. Let `D` be the product of the groups `SO_3(Z_p)` over the primes `p` outside `S`. It is a compact open subgroup of the restricted product of the `SO_3(Q_p)` over these `p`, and `Δ` is the set of elements of `SO_3(Q)` that lie in `D`. The preimage `C` of `D` in the restricted product of the `𝔾~(Q_p)` over the same primes is open. It is compact too. Indeed, for each `p` the map `𝔾~(Q_p) -> 𝔾(Q_p)` is proper. For almost all `p` the preimage of `SO_3(Z_p)` is `𝔾~(Z_p)`: it is a compact subgroup, it contains `𝔾~(Z_p)`, and `𝔾~(Z_p)` is a maximal compact subgroup of `𝔾~(Q_p) = SL_2(Q_p)`.

Let `Γ` be the set of elements of `𝔾~(Q)` that lie in `C`. By the general form of `rational-and-real-points-share-bounded-cohomology`, for the set `S` together with the real place, it is boundedly acyclic, since `𝔾~(R) = SU(2)` is compact. We have `Γ = π^{-1}(Δ)`. So `π(Γ) = N ∩ Δ` is normal in `Δ` with an abelian quotient, and it is boundedly acyclic by (iv). By (i) `Δ` is boundedly acyclic. ∎

**One prime.** For an odd prime `p` the group `SO_3(Z[1/p])` acts through `SO_3(Q_p) = PGL_2(Q_p)` on the tree of `SL_2(Q_p)`, which has `p + 1` edges at each vertex. The action is proper, because `SO_3(R)` is compact, and it has a finite quotient, because `SO_3` of this form is anisotropic over `Q`. So the group has a free subgroup of finite index and rank at least two. It is a hyperbolic group that is not virtually cyclic, so `H_b^2` has infinite dimension (Epstein and Fujiwara).
