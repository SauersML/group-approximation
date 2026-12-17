---
rg: 2
id: size-of-out-does-not-decide-the-rate-proof
kind: route
title: "Gaboriau's actions have no outer automorphisms; Bernoulli actions have an extremely amenable group of them"
target: size-of-out-of-the-orbit-relation-does-not-decide-the-rate
requires:
  - no-quantitative-orbit-equivalence-for-free-products
---

**1.** This is what `no-quantitative-orbit-equivalence-for-free-products-proof` shows. There the action `σ` comes from Theorem 1.8 of D. Gaboriau ([arXiv:0804.0358](https://arxiv.org/abs/0804.0358)) and has `Out(R) = {1}`, and all the other actions have the orbit relation `R`. For `G = A * B` the action `σ` is itself one of the actions that are compared there: it belongs to the empty set `M`. So for every `φ` it can be compared with the action of an infinite set.

**2.** *No cost.* By Theorem 1.4 of Y. Kida ([arXiv:math/0607601](https://arxiv.org/abs/math/0607601)) orbit equivalent ergodic actions of `G` are conjugate, that is isomorphic after an automorphism `δ` of `G`. The cocycle of this isomorphism is `α(g,x) = δ(g)`, which is bounded in `x`.

*A large group.* Let `λ` be the Lebesgue measure on `[0,1]`, and let `G` act on `X = [0,1]^G` by `(gx)(h) = x(g^(-1)h)`. This action is free and ergodic. An element `u` of `U = Aut([0,1], λ)` acts on `X` by `(ux)(h) = u(x(h))`. This commutes with `G`, so it is an automorphism of `R`. The map `U -> Aut(R)` is continuous: if `T` in `[R]` is given by `g` on the set `A_g`, then `uTu^(-1)` is given by `g` on `uA_g`, and `μ(uA_g Δ A_g) -> 0` for `u -> 1`.

*`U -> Out(R)` is injective.* Suppose that `u` acts as an inner automorphism. Then for some `g` in `G` we have `ux = gx` on a set of positive measure, that is `u(x(h)) = x(g^(-1)h)` for all `h`. If `g ≠ e`, then `x(h)` and `x(g^(-1)h)` are independent and `λ` has no atoms, so already for one `h` this has probability 0. So `g = e`, and `u(x(e)) = x(e)` on a set of positive measure. The same holds for all coordinates at once on a set of positive measure. As the coordinates are independent and `G` is infinite, `u` is the identity almost everywhere.

*The conclusion.* Suppose that `Out(R)` has a locally compact group topology for which `Aut(R) -> Out(R)` is continuous. (Locally compact groups are Hausdorff here, as usual.) Then `U -> Out(R)` is a continuous homomorphism into a locally compact group `L`. By T. Giordano and V. Pestov ([arXiv:math/0405288](https://arxiv.org/abs/math/0405288)) `U` is extremely amenable: every continuous action of `U` on a nonempty compact space has a fixed point. By W. Veech (*Topological dynamics*, Bull. Amer. Math. Soc. 83, 1977) `L` acts freely on some compact space. So `U` acts on this space through `L`, with a fixed point, and the image of `U` in `L` is trivial. This contradicts the injectivity. Apart from the paragraph "No cost", only that `G` is infinite and countable was used. ∎

**A shorter way to the conclusion** (by the second agent, checked by the first). Let `K` be a compact neighbourhood of the identity in `L`. If a set `A` in `[0,1]` is small enough, all of `Aut(A)`, extended by the identity, is mapped into `K`, by the definition of the weak topology. So `Aut(A)` embeds in a compact group. By Peter and Weyl and by Malcev, finitely generated subgroups of compact groups are residually finite. But every countable infinite group embeds in `Aut(A)` by its Bernoulli action, for example Higman's infinite group without nontrivial finite quotients. This is a contradiction.
