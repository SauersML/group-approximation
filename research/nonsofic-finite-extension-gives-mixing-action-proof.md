---
rg: 2
id: nonsofic-finite-extension-gives-mixing-action-proof
kind: route
title: Split the functions on the section space by their supports, whose stabilizers are finite, and co-induce to overgroups
target: nonsofic-finite-extension-gives-mixing-action
requires:
  - op-finite-extension-sofic-iff-section-action-sofic
---

Notation as in the target claim. "`rho <= sigma`" means that `rho` is isomorphic to a subrepresentation of `sigma`, and `oo.sigma` is a countable multiple. Three standard facts are used for a countable group `H` and a subgroup `K`:

- (R) the restriction of `oo.lambda_H` to `K` is `<= oo.lambda_K`; and `Ind_K^H(rho) <= oo.lambda_H` if `rho <= oo.lambda_K`;
- (F) `lambda_H tensor rho` is a multiple of `lambda_H` for every unitary representation `rho` (Fell);
- (S) every unitary representation `rho` of a finite group is `<= oo.lambda` (all representations are on separable spaces).

## Item 1

Freeness is part of `op-finite-extension-sofic-iff-section-action-sofic`, item 1.

**The representation.** For `q` in `Q` let `V_q` be the space of functions on `pi^(-1)(q)` with sum `0`. As the coordinates `s(q)` are independent, `L^2_0(Omega)` is the orthogonal sum, over the finite nonempty subsets `F` of `Q`, of the spaces `H_F`, the tensor product of the `V_q` for `q` in `F`. An element `w` of `W` maps functions of `s(q)` to functions of `s(pi(w)q)`, so `w H_F = H_(pi(w)F)`. If `pi(w)F = F` then `pi(w)` is in the finite set `F F^(-1)`, so the stabilizer
`W_F` of `F` in `W` is finite. The sum of the `H_F'` over the orbit of `F` is the representation of `W` induced from `W_F` on `H_F`. By (S) and (R) it is `<= oo.lambda_W`. So `L^2_0(Omega) <= oo.lambda_W`.

`L^2_0(Omega/N)` is the space of `N`-invariant vectors in `L^2_0(Omega)`. The `N`-invariant vectors of `lambda_W` are the functions on `W` that are constant on the cosets `Nw`, that is, the functions on `N\W = Q`, on which `Q` acts by left translation. This is `lambda_Q`. So `L^2_0(Omega/N) <= oo.lambda_Q`.

**Independence.** Let `A` be an event of `Omega` that depends only on the `s(q)` with `q` in a finite set `F`. Since `(w^(-1).t)(q) = w^(-1) t(pi(w)q)`, the event `wA` depends only on the values of `t` on `pi(w)F`. Let `F` serve for all `A_1, ..., A_k`, regarded as `N`-invariant events of `Omega`, and put `S = F F^(-1)`. If `h_i^(-1) h_j` is outside `S` for `i != j`, the sets `h_i F` are pairwise disjoint and the events `h_i A_i` are independent.

Events that depend on finitely many coordinates are dense among the `N`-invariant events of `Omega`: approximate by such an event and average over `N`, which preserves the set of coordinates, then cut the averaged function at `1/2`. So the action is mixing of all orders.

## Item 2

This is the implication from (b) to (a) in `op-finite-extension-sofic-iff-section-action-sofic`, item 1.

## Item 3

Put `Z = Omega/N` with its measure `nu`. `Q` is infinite and acts freely on `Z`, so `nu` has no atoms. Let `X` be the space of maps `x : G -> Z` with `x(gh) = h^(-1) x(g)` for `h` in `Q`, with `G` acting by `(kx)(g) = x(k^(-1)g)`. Choose representatives `r(c)` of the cosets `c` in `G/Q`, with `r(Q) = 1`. Then `x -> (x(r(c)))_c` identifies `X` with `Z^(G/Q)`, and `X` gets the product measure. For `k` in `G` write `k^(-1) r(c) = r(k^(-1)c) h` with `h` in `Q`. Then

`(kx)(r(c)) = h^(-1) x(r(k^(-1)c))`,   (1)

so `G` preserves the measure.

**Free.** Let `k != 1`. Suppose first that `k` fixes some coset `c`. Then `h_0 = r(c)^(-1) k r(c)` is in `Q` and is not `1`, and `(kx)(r(c)) = x(r(c) h_0^(-1)) = h_0 x(r(c))`, which differs from `x(r(c))` for almost every `x`. If `k` fixes no coset, take any `c` and `c' = k^(-1)c != c`. By (1), `kx = x` implies `x(r(c)) = h^(-1) x(r(c'))`. The two values are independent and `nu` has no atoms, so this has probability `0`.

**Not sofic.** Suppose the action of `G` on `X` is sofic. By the form of the definition, the action of the subgroup `Q` on `X` is sofic. The map `x -> x(1)` from `X` to `Z` is measure preserving, and `(kx)(1) = x(k^(-1)) = k x(1)` for `k` in `Q`. Pulling back partitions of `Z` along it shows that the free action of `Q` on `Z` is sofic, against item 2.

**The representation.** `L^2_0(X)` is the orthogonal sum, over the finite nonempty subsets `F` of `G/Q`, of the spaces `H_F`, the tensor product over `c` in `F` of copies of `L^2_0(Z)` belonging to the coordinates `x(r(c))`. By (1), `k H_F = H_(kF)`. Fix `F`, let `G_F` be its stabilizer and `P` the subgroup of `G_F` that fixes every `c` in `F`; it has finite index in `G_F`. For `k` in `P` and `c` in `F` the element `r(c)^(-1) k r(c)` is in `Q`, and by the computation for freeness `k` acts on the
factor of `c` through this element. So each factor is the pullback of `L^2_0(Z)` along an injective homomorphism from `P` to `Q`. By item 1 and (R) it is `<= oo.lambda_P`, and by (F) so is the tensor product `H_F`.

The constant functions show that the trivial representation is contained in `l^2(G_F/P)`, as this set is finite. So `H_F <= H_F tensor l^2(G_F/P)`, which is the representation of `G_F` induced from the restriction of `H_F` to `P`. By (R), `H_F <= oo.lambda_(G_F)`. The sum of the `H_F'` over the orbit of `F` is induced from `H_F`, so it is `<= oo.lambda_G`. Summing over the orbits gives `L^2_0(X) <= oo.lambda_G`.

The coefficients of `oo.lambda_G` tend to `0` at infinity. So the action is mixing.

## Item 4

Suppose a free p.m.p. action of `G` on `X` is sofic in the sense of Paunescu's Definition 1.4: there is a trace preserving embedding of the crossed product of `L^oo(X)` by `G` into a tracial ultraproduct of matrix algebras that sends `L^oo(X)` into the ultraproduct of the diagonal algebras and every canonical unitary `u_g` to the class of a sequence of permutation matrices `sigma_n(g)`. We may take `sigma_n(1) = 1`. Let `F` be a finite subset of `G` containing `1` and `P : X -> C` a finite partition. (Paunescu writes only that the crossed product embeds. That the embedding preserves the trace is stated by Kun and Thom, https://arxiv.org/abs/2608.06222, Definition 2.2. If the action is ergodic, as in items 1 and 3, it is automatic: the image of `u_1` is a projection and a permutation, so it is `1`, and the crossed product is a II_1 factor, which has only one trace.) The projections `1_(P=c)` lift
to partitions `p_n` of the index sets.
- `u_g u_g' = u_(gg')`, so `sigma_n(g) sigma_n(g')` and `sigma_n(gg')` agree at most points, along the ultrafilter.
- The trace of `u_g` is `0` for `g != 1`, so `sigma_n(g)` moves most points.
- `u_g^* 1_(P=c) u_g` is the indicator function of `{x : P(gx) = c}`. So for every pattern `(c_g)` the measure of `{x : P(gx) = c_g for g in F}` is the trace of the product of the `u_g^* 1_(P=c_g) u_g`, which is the limit of the proportion of points `v` with `p_n(sigma_n(g)v) = c_g` for all `g` in `F`.

So the action is sofic in the present sense. QED
