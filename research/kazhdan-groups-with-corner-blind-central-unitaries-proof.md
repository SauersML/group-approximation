---
rg: 2
id: kazhdan-groups-with-corner-blind-central-unitaries-proof
kind: route
title: "A projection that commutes with a Kazhdan group has an almost constant diagonal on G/N, and the twisted ball is a vanishing share of G/N"
target: kazhdan-groups-with-corner-blind-central-unitaries
requires:
  - fading-twist-makes-central-z-extensions-mf
  - deligne-universal-cover-lattice-is-mf
---

**What I am least sure of.** Nothing in the argument. The quoted facts are standard: a Kazhdan constant exists for a finite generating set, so property (T) gives the uniform gap for every choice of the `N_n`; balls in a finitely generated group that isn't amenable grow by a fixed factor; projections lift from `Q` to projections; a tracial state on a finite von Neumann algebra is determined by its values on the centre. The examples without (T) rest on Selberg's theorem, quoted from a survey that one of the readers has opened.

## 1. The models

`e(x) = exp(2 pi i x)`. `B(r)` is the ball of radius `r` in `G`. From the proof of `fading-twist-makes-central-z-extensions-mf`, with the quotient maps for `f` (its remark on residually finite groups): there are an irrational `theta` in `(0,1)`, radii `R = R_n` tending to infinity, and normal subgroups `N = N_n` of finite index such that `B(R)` embeds in `X = G/N`. For `x = hN` with `l(h) <= R` put

    t(x) = theta (1 - log(1 + l(h)) / log(1 + R)),

and `t(x) = 0` for all other `x`. For `y = z^a s(g)` in a finite set that grows with `n`, the unitary `u_y` on `l^2(X)` sends `d_x` to a multiple of `d_(gx)`, and

    (1)   u_(z^m) d_x = e(m t(x)) d_x.

At the coset `N` this is the eigenvalue `e(m theta)`, which isn't 1. This is part 1.

## 2. The twist lives on a vanishing share of the space

Let `0 < delta < theta` and `X_delta = {x : t(x) > delta}`. Its points are cosets `hN` with `1 + l(h) < (1 + R)^(1 - delta/theta)`. So with `r_n = (1 + R)^(1 - delta/theta)`

    (2)   |X_delta| / |X|  <=  |B(r_n)| / |B(R)|  ->  0.

For the limit: `G` isn't amenable. Otherwise there would be a finite set `F` in `G` whose normalized indicator function is moved by less than `k/2` by every element of `S`. For large `n` the group `N_n` is trivial on a ball so large that `F` and its translates embed in `X`, and `|F|/|X|` is as small as we like, so this function is almost orthogonal to the constants. That contradicts the uniform gap. So there is `c > 0` with `|B(j+1)| >= (1 + c) |B(j)|` for all `j`. And `R - r_n` tends to infinity.

## 3. A commuting projection is spread evenly

The argument of this section is on this graph already, for one lattice: Step 3 of `brieskorn-345-gauge-pair-has-no-eigencorner-proof`.

Let `q` be as in the theorem. Lift it to projections `q_n`. From here on only those `n` with `q_n` not 0 are used; there are infinitely many. Let `r` be the rank of `q_n`, and

    rho(x) = <q_n d_x, d_x>,      so that rho >= 0 and the sum of rho is r.

Let `S` and `k` be as in the assumption, and let `e_n` be the largest `||u_y q_n u_y^* - q_n||` over `y = s(g)`, `g` in `S`. As `q` commutes with `Theta(E)`, `e_n -> 0`.

`u_y^*` sends `d_x` to a multiple of `d_(g^-1 x)`, so the diagonal of `u_y q_n u_y^*` at `x` is `rho(g^-1 x)`. The sum of the absolute values on the diagonal is at most the trace norm, and the difference of the two projections has rank at most `2r`. So

    sum over x of |rho(g^-1 x) - rho(x)|  <=  2 r e_n.

Let `w = sqrt(rho)`, a vector in `l^2(X)` with `|w|^2 = r`. As `|sqrt a - sqrt b|^2 <= |a - b|`, each `g` in `S` moves `w` by at most `sqrt(2 r e_n)`. Split `w` into a constant function `c` and a part `v` orthogonal to the constants. The elements of `S` move `w` exactly as much as `v`, so by the uniform gap

    w = c + v,    c constant with c^2 |X| <= r,    |v| <= sqrt(2 r e_n) / k.

Hence, by (2), for every fixed `delta`

    (3)   sum of rho over X_delta  <=  ( sqrt(r |X_delta|/|X|) + sqrt(2 r e_n)/k )^2  =  o(r).

## 4. Part 2

By (1), `u_(z^m)` is diagonal. Outside `X_delta` its entries are within `2 pi m delta` of 1. So with (3)

    ||(u_(z^m) - mu) q_n||_HS^2  =  sum over x of |e(m t(x)) - mu|^2 rho(x)
                                 >=  max(0, |1 - mu| - 2 pi m delta)^2 (1 - o(1)) r.

The left side is at most `||(u_(z^m) - mu) q_n||^2 r`. Divide by `r`, let `n` tend to infinity, and then `delta` to 0. This gives `||(Theta(z^m) - mu) q|| >= |1 - mu|`.

## 5. Part 3

In the same way

    (1/r) ||(u_(z^m) - 1) q_n||_HS^2  <=  (4 o(r) + (2 pi m delta)^2 r) / r,

and this tends to 0 when first `n` tends to infinity and then `delta` to 0. So the normalized traces of `q_n |u_(z^m) - 1|^2 q_n` tend to 0. The product of the matrix algebras `q_n M_(d_n) q_n` is a finite von Neumann algebra. By Dixmier averaging each of its tracial states is a state of the centre composed with the centre-valued trace, that is, with the sequence of normalized traces. A tracial state `sigma` of `q Q q` is a tracial state of this product that vanishes on the sequences tending to 0. So it vanishes on `q |Theta(z^m) - 1|^2 q`. As `q` commutes with `Theta(z^m)`, this is the square of `||q Theta(z^m) q - q||_(2, sigma)`. QED

## 6. The examples

*Deligne's group.* `Sp(2g,Z)` is infinite, residually finite, and has property (T) for `g >= 2` (Kazhdan). In the proof of `deligne-universal-cover-lattice-is-mf` a section is constructed for which `b(g,h)` is bounded in `h` for each `g`. That `E_g` itself has property (T) isn't used in the proof, only in the remark on normal subgroups on the claim page; it is recorded, for all `g >= 2`, in `deligne-universal-cover-lattice-is-non-rf-kazhdan`.

*`SL(3,Z) x Z`.* `SL(3,Z)` is infinite, residually finite, and has property (T) (Kazhdan). Take `b = 0`. Then `u_g` is the permutation of `X` by `g`, and `u_z` is the diagonal matrix with entries `e(t(x))`.

*Without property (T): `SL(2,Z) x Z`, and Deligne's group for `g = 1`.* Take for `N_n` the kernel of `SL(2,Z) -> SL(2,Z/M)` with `M = M_n` large. An element of word length at most `r` has entries of size at most `C^r`, and an element other than 1 of the kernel has an entry of size at least `M - 1`. So the kernel meets any given ball only in 1 when `M` is large. The uniform gap for all these quotients is Selberg's theorem (the first eigenvalue is at least 3/16 for all congruence subgroups), in the form of property (tau) for congruence quotients; see A. Lubotzky, Expander graphs in pure and applied mathematics, arXiv:1105.2389, Corollary 2.13 (one constant for all `SL(2,Z/M)`), with Proposition 1.11 (ii) for the translation into the gap used here. Both are quoted word for word in `torus-knot-k34-expander-pair-has-no-eigencorner-proof`. It fails for the family of all finite quotients of `SL(2,Z)`, so the choice of the `N_n` matters here. For `SL(2,Z) x Z` take `b = 0`; for `g = 1` the bounded section is the same as above.

## 7. Why this doesn't contradict what is said about Kazhdan groups elsewhere

`cone-fields-refute-commutant-projection-extraction`, Remark K, shows for a Kazhdan group that a norm-continuous path of representations, whose value at `t = 0` contains a finite-dimensional representation and on which the central element acts as `e(ct)`, can't exist. Our models aren't such a path. If `N` is chosen so that `|B(R)| / |X| -> 0`, the constant function on `X` is almost invariant, so the trivial representation does occur over the point 1 of the spectrum of `z`; but it doesn't continue to the points nearby. So the remark is right about continuous paths, and it doesn't exclude counterexamples of other kinds. Its last part, that a counterexample for a Kazhdan group must have a base fibre without finite-dimensional subrepresentations, holds for such paths only.
