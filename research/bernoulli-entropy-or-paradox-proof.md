---
rg: 2
id: bernoulli-entropy-or-paradox-proof
kind: route
title: Apply Tarski's theorem to the monoid of direct factors, take its smallest ideal, and use the infinite product as a swindle
target: bernoulli-entropy-or-paradox
requires:
  - bernoulli-shifts-with-equal-base-entropy-are-isomorphic
  - kmp-tarski-theorem-preordered-monoids
  - coinduced-finite-subgroup-shifts-add-entropy-to-bernoulli
---
Write `X <= X'` if `X' = X x Z` for some action `Z`. If `X'` is projective, so are `X` and `Z`. Products give `B_h x B_k = B_(h+k)`.

**Preliminaries.**
- *(Swindle)* If `W` is projective, then `W x B_oo = B_oo`. Let `W x Y = B_h` with `0 < h < oo`. Then `B_oo = (B_h)^N = (W x Y)^N = W x (Y x W)^N = W x B_oo`, since `(B_h)^N` has a base of infinite
  entropy.
- *(Gap)* If `B_h = B_(h+a) x Z` with `a > 0`, then `B_h = B_(h+na) x Z^n` for all `n >= 1`, by induction:
  `B_(h+na) = B_h x B_(na) = B_(h+a) x Z x B_(na) = B_(h+(n+1)a) x Z`. So `B_h >= B_k` for every finite `k`. Multiplying by `B_t` shows the same with `h + t` in place of `h`.
- *(Zero classes)* `[X] = 0` in `K(G)` iff `X x V = V` for some projective `V`; multiplying by a complement of `V` gives `X x B_h = B_h` for a finite `h`, and `h > 0` unless `X` is a point.

**1.** `P(G)` with `<=` is a preordered abelian monoid.
- If `G` is paradoxical, then (Gap) gives an integer `n` with `B_n >= B_(n+1)`, that is `(n+1)[B_1] <= n[B_1]`. Conversely this inequality is a paradox. So `G` is paradoxical iff `[B_1]` is
  paradoxical in the sense of Tarski's theorem.
- If it is not, that theorem gives an additive monotone `v: P(G) -> [0, oo]` with `v(B_1) = 1`. A projective `X` lies below some `B_n`, so `v(X)` is finite. `h -> v(B_h)` is additive and monotone on
  `[0, oo)`, so it is `h`.
- If `v` exists and `B_h = B_h' x Z`, then `h = h' + v(Z) >= h'`. So both cannot hold.

**2.** By (Gap) some `B_h` satisfies `B_h >= Y` for all `Y` in `P(G)`, since every `Y` lies below some `B_k`. Let `I` be the set of all `X` in `P(G)` with `X >= Y` for all `Y` in `P(G)`. It is a nonempty
ideal contained in every ideal. Write `+` for `x`.
- Take `x` in `I`. As `x >= 2x`, we have `x = 2x + z`. Put `e = x + z`. Then `x + e = x`, `e` is in `I`, and `2e = 2x + 2z = x + z = e`.
- Any `y` in `I` is `e + w`, so `y + e = y`. And `e >= y` gives `e = y + v`, so `v + e` is an inverse of `y` in `I`. So `I` is a group with neutral element `E = e`.
- A homomorphism from `P(G)` to a group kills the idempotent `e`, so it factors through `X -> X + e`. So `K(G) = I`.
- An action with the two properties in the statement lies in `I` and is idempotent there, so it is `E`.

**3(a).** If all nontrivial Bernoulli shifts are isomorphic, then `B_h = B_2h`, a paradox for every `h > 0`. Conversely let `h_0(G) = 0`, and let `0 < h < oo`. By (Gap), `B_(h/2^i) = B_1 x W_i` for every
`i >= 1`, with `W_i` projective. The product over `i` is `B_h = B_oo x W`, where `W` is the product of the `W_i`: on the left the base has entropy `h`, on the right `(B_1)^N = B_oo`. `W` is a direct factor of
`B_h`, so it is projective, and `B_oo x W = B_oo` by (Swindle). So `B_h = B_oo`.

**3(b).** Let `B_h = B_h' x Z` over `G`, `h < h'`. Let `J <= L` be finite of order `r >= 2`, and let `J` act trivially. Over `G x J` this reads
`A^((G x J)/J) = A'^((G x J)/J) x Z`, with `H(A) = h` and `H(A') = h'`. Multiply by `B_c`, `0 < c < oo`. By Corollary D of `coinduced-finite-subgroup-shifts-add-entropy-to-bernoulli`, `A^((G x J)/J) x B_c = B_(h/r + c)`, and the
same for `A'`. So `B_(h/r + c) = B_(h'/r + c) x Z` over `G x J`. By item 4 this gives a paradox at height `h/r + c` over `G x L`. Now let `r` grow and `c` shrink, and use (a).

**4.** For `H <= G` co-induction respects products and takes the Bernoulli shift `A^H` to `A^G`. So it carries `B_h = B_h' x Z` over an infinite `H` to the same over `G`.

**5.** `L` acts freely on `Y`. Let `R` be the orbit relation, and `[y]` the orbit of `y`. Then `Y x A^(G x L)` is the bundle of the pairs `(y, x)` with `x` in `A^(G x [y])`, and `G x L` acts by moving `y` along its orbit and `x` by the shift in `G`.
- Fix `r >= 1`. The classes of `R` are infinite, so `R` contains a measurable equivalence relation `T` with all classes of size `r`, off a null set (a standard fact on aperiodic relations, see Kechris and Miller, *Topics in Orbit Equivalence*). The set `[y]/T` depends only on the orbit.
- Let `B_h = B_h' x Z` over `G`, `h < h'`. Take `C, C'` of entropies `h/r, h'/r`, and `A = C^r`, `A' = C'^r`. Then `A^G = A'^G x Z`. Use this isomorphism once for every `T`-class: `A^(G x [y]/T) = A'^(G x [y]/T) x Z^([y]/T)`, equivariantly for `G x L`.
- A measurable linear order on `Y` numbers the `r` points of each `T`-class. So `A^(G x [y]/T) = C^(G x [y])`, and the same for `A'`. Hence `Y x B_(h/r) = (Y x B_(h'/r)) x_Y W` for an action `W` over `Y`, where `x_Y` is the product over `Y`.
- So over `Y` there is a paradox at every positive height. Now repeat (Swindle), (Gap) and the proof of 3(a) with `x_Y` in place of `x`: `Y x B_h = Y x B_oo` for every `h > 0`.

**Values.** Let `G` be infinite amenable and `X` projective. Then `X x B_1` is free and a factor of a Bernoulli shift, so it is a Bernoulli shift (Ornstein and Weiss), and its class is its entropy.
Entropy is additive on products over amenable groups. If all nontrivial Bernoulli shifts are isomorphic, then every projective `X` satisfies `X x B_1 = X x B_oo = B_oo = B_1`, so `K(G) = 0`.
