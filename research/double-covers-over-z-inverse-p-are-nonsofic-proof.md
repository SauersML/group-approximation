---
rg: 2
id: double-covers-over-z-inverse-p-are-nonsofic-proof
kind: route
title: A virtual splitting would write the real Hilbert symbol as a product of l-adic symbols without p, which a quaternion algebra ramified at p and infinity forbids; then use the theorems over Z[1/p]
target: double-covers-over-z-inverse-p-are-nonsofic
requires:
  - finite-by-sl6-s-integer-lattice-sofic-iff-rf
  - finite-by-sp10-z-inverse-n-lattice-sofic-iff-rf
---

Sections 1 and 2 are written for a number field, because they are also used in `metaplectic-groups-over-local-fields-are-nonsofic-proof`.

## 1. A virtual splitting gives an adelic extension

Let `K` be a number field, `G = SL_d` with `d >= 3` or `G = Sp_2g` with `g >= 2`, and `S` a finite set of places of `K` that contains the archimedean ones and at least one finite one. `O_S` is the ring of `S`-integers and `A^S` the restricted product of the `K_w`, `w not in S`. For an ideal `n` of `O_S` let `G(n)` be the principal congruence subgroup of `G(O_S)`. By Bass, Milnor and Serre, *Solution of the congruence subgroup problem for SL_n (n >= 3) and Sp_2n (n >= 2)*, every subgroup of finite index in `G(O_S)` contains some `G(n)`, `n != 0`.

Let `1 -> C -> E -> G(K) -> 1` be a central extension with `C` finite. Suppose that the preimage of some finite-index subgroup of `G(O_S)` in `E` is residually finite. Then it has a subgroup of finite index that meets `C` trivially. So there are an ideal `n_0 != 0` and a homomorphism `s : G(n_0) -> E` that is a section of `E -> G(K)`.

**(1.1)** For every `x in E`, with image `x'` in `G(K)`, there is `n` such that `x s(h) x^(-1) = s(x' h x'^(-1))` for all `h in G(n)`. For `h` in the finite-index subgroup of `G(n_0)` where both sides are defined, they differ by an element of `C`, and this defines a homomorphism to `C`. Its kernel has finite index, so it contains some `G(n)`.

So the subgroups `s(G(n))`, `n` contained in `n_0`, are a basis of neighbourhoods of 1 for a group topology on `E`. It is Hausdorff, and it induces on `G(K)` the topology of `G(A^S)`, in which `G(K)` is dense by strong approximation. The completion `E^` is a locally compact group, because `s(G(n_0))` is precompact. It is a central extension of `G(A^S)` by `C`, it contains `E`, and `s` extends to a continuous section `s : U_0 -> E^` over an open subgroup `U_0` of `G(A^S)`.

## 2. Symbols

Let `r` be the order of `C` and `k = 2r`. Let `SL_2 -> G` be the subgroup in the first two coordinates for `SL_d`, and the subgroup of a long root for `Sp_2g`. Let `R` be a commutative ring in which `k` is invertible, and let `1 -> C -> E_R -> SL_2(R) -> 1` be a central extension. For `t in R` put `X(t) = g^k`, where `g` lies over `[1,t/k;0,1]`, and define `Y(t)` in the same way with `[1,0;t,1]`. As in (1.1) of the proof of `finite-by-sl6-s-integer-lattice-sofic-iff-rf`, `X` and `Y` are well-defined homomorphisms. For units `a, b` of `R` put

`W(a) = X(a) Y(-1/a) X(a)`, `H(a) = W(a) W(-1)`, `c(a,b) = H(a) H(b) H(ab)^(-1)`.

`H(a)` lies over the diagonal matrix with entries `a, 1/a`, so `c(a,b) in C`. All this is compatible with homomorphisms of rings and with maps of extensions that are the identity on `C`. It is also compatible with quotients of `C`, because in an extension with kernel of order `r`, or a divisor of `r`, the elements `X(t)` are the only lifts that form a homomorphism from the `k`-divisible group `R`.

**(2.1)** Let `R` be a completion `K_w` at a finite place, and let the extension be topological. Then `c(a,b) = phi((a,b)_w)`, where `(a,b)_w` is the norm residue symbol with values in the group `mu(K_w)` of roots of unity, and `phi : mu(K_w) -> C` is a homomorphism (Moore, in the paper cited in the claim; for `SL_2` see also Kubota).

**(2.2)** In the situation of Section 1 let `a, b in K^*`. For `w not in S` let `c_w` be the symbol of the restriction of `E^` to `SL_2(K_w)`, and `c_E` that of the restriction of `E` to `SL_2(K)`. For every sufficiently large finite set `T` of places outside `S`

`c_E(a,b) = product over w in T of c_w(a,b)`.

Choose `T` such that it contains the places dividing `k`, those where `a` or `b` is not a unit, and all `w` for which `U_0` does not contain `G(O_w)`; as `U_0` is open, we may also assume that it contains the product `U^T` of the `G(O_w)`, `w not in S`, `w not in T`. The preimages in `E^` of the subgroups `SL_2(K_w)`, `w in T`, and of the restricted product over the remaining places commute with each other: the commutator of lifts of commuting elements is bimultiplicative with values in `C`, and the groups `SL_2(K_w)` are perfect. So `c_E(a,b)` is the product of the `c_w(a,b)`, `w in T`, and of the symbol for the ring of the remaining places. For this last symbol all of `a, b, 1/k` lie in the product of the rings `O_w`. So `X(t)`, for `t` in this product, is the `k`-th power of `s([1,t/k;0,1])`, and it lies in `s(U^T)`; the same holds for `Y(t)`. So the last symbol lies in the intersection of `s(U^T)` and `C`, which is trivial.

## 3. The real symbol

Let `K = Q` and `S = {infinity, p}`. Let `G~` be the universal cover of `G(R)` and `z` a generator of its fundamental group. Let `r` be a prime, `r = 2` if `G = SL_d`, and let `E^(r)` be the quotient of `G~` by the group generated by `z^r`. This is an extension of `G(R)` by `C = Z/r`.

**(3.1)** For `a, b < 0` the symbol `c(a,b)` of `E^(r)`, restricted to `SL_2(R)`, generates `C`. The map from the fundamental group of `SL_2(R)` to that of `G(R)` is onto. In the cover, `X` and `Y` are the lifts of the one-parameter groups. The symbol is continuous with values in a discrete group, so we may take `a = b = -1`. As `W(1)^(-1) = W(-1)`, we have `H(1) = 1` and `c(-1,-1) = W(-1)^4`. The element `W(-1)` is the end of the path `X(-s) Y(s) X(-s)`, `0 <= s <= 1`. Its matrix has trace `2(1 - s^2)`, in `[0,2]`, and lower left entry `s`. So for `0 < s <= 1` it is elliptic with rotation angle in `(0, pi/2]`, always in the same direction, and at `s = 1` it is the rotation by `pi/2`. So `W(-1)^4` is the full rotation, a generator of the fundamental group of `SL_2(R)`.

## 4. Item 1

Let `Upsilon` be as in item 1. Suppose that its preimage in `SL~(d,R)`, or in `Sp^(m)(2g,R)`, is residually finite. In the second case let `r` be a prime divisor of `m`, and `r = 2` in the first case. A subgroup of finite index in the preimage that meets the kernel trivially has an image in `E^(r)` that meets `C` trivially. So a subgroup of finite index in the preimage of `Upsilon` in `E^(r)` maps isomorphically to its image in `G(Z[1/p])`, and Section 1 applies to the preimage `E` of `G(Q)` in `E^(r)`. By (2.2) and (2.1), for all `a, b in Q^*`

`c_E(a,b) = product over primes l != p, l in T, of phi_l((a,b)_l)`, with `phi_l : mu(Q_l) -> Z/r`.

*Let `r` be odd.* Take `a = b = -1`. The symbols `(-1,-1)_l` have order at most 2, so the right side is trivial. By (3.1) the left side is not.

*Let `r = 2`.* A homomorphism from the cyclic group `mu(Q_l)` to `Z/2` is trivial or is the power `x -> x^(e/2)`, `e` the order of `mu(Q_l)`. So `phi_l((a,b)_l)` is trivial or is the quadratic Hilbert symbol. There is a quaternion algebra over `Q` that is ramified exactly at `p` and at infinity. Let `a, b` be such that it is generated by `i, j` with `i^2 = a`, `j^2 = b`, `ij = -ji`. Then `a, b < 0`, and the quadratic Hilbert symbol of `a, b` at every prime `l != p` is 1. So the right side is trivial, and by (3.1) the left side is not. This contradiction proves item 1.

## 5. Items 2 and 3

Let `d >= 6` or `g >= 5`. The preimage of `Upsilon` is a central extension of `Upsilon` by a finite group. If it were sofic, it would be residually finite, by item 1 of `finite-by-sl6-s-integer-lattice-sofic-iff-rf` with `O_S = Z[1/p]`, or by `finite-by-sp10-z-inverse-n-lattice-sofic-iff-rf` with `N = p`. This contradicts item 1. `Upsilon` is finitely presented and has property (T), and both pass to extensions with finite kernel. Subgroups of sofic groups are sofic, which gives item 3.
