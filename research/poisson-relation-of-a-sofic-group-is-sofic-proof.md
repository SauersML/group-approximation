---
rg: 2
id: poisson-relation-of-a-sofic-group-is-sofic-proof
kind: route
title: "Scatter random points in a finite model of the group and count local patterns"
target: poisson-relation-of-a-sofic-group-is-sofic
requires: []
---

**Conventions.** `|X|` is Haar measure of `X` in `G`. `omega` is a random element of `Omega_1` with law `nu`, that is, `{1}` together with a Poisson process of intensity Haar measure. For `x` in `omega` the set `x^-1 omega` is in `Omega_1` again, and the class of `omega` consists of the sets `x^-1 omega`, `x` in `omega`. (If `g omega` contains 1, then `g^-1` is in `omega`.) That the relation preserves `nu` is well known; it is used by Bowen and Burton (BB) in the statement of their problem. `[[R]]` is the set of all Borel bijections `phi : dom(phi) -> im(phi)` between Borel subsets of `Omega_1` with `phi(omega)` equivalent to `omega`; two of them are identified if they agree almost everywhere. Products `phi psi` mean: first `psi`, then `phi`, where this is defined. For `phi, psi` let `d(phi, psi)` be the measure of the set of all `omega` at which exactly one of them is defined, or both are and differ.

If `G` is compact, almost every class is finite, and a relation with finite classes is sofic. So let `G` be not compact. `G` is not discrete, so points have Haar measure 0.

## 0. Two known facts

**Freeness.** For almost every `omega` in `Omega_1`, `g omega = omega` holds only for `g = 1`.

*Proof.* If `g omega = omega`, then `g = g . 1` is in `omega`. So by the formula of Mecke it is enough that for almost every `g` in `G` (in particular `g != 1`) the set `omega_0 = omega ∪ {g}` satisfies `g omega_0 != omega_0` almost surely. Let `g != 1`. Choose an open, relatively compact, nonempty set `B` with `gB ∩ B` empty. For `h` in `G` also `gBh ∩ Bh` is empty, and `|Bh| = |B|`. Since `G` is not compact, there are `h_1, h_2, ...` such that the sets `B h_i`, `g B h_i` are all disjoint and do not contain 1 or `g`. The events "`omega` has a point in `B h_i` and none in `g B h_i`" are independent and have the same positive probability. So almost surely one of them occurs, and then `g omega_0 != omega_0`. QED

So for `phi` in `[[R]]` there is an almost everywhere unique Borel function `x_phi : dom(phi) -> G` with `x_phi(omega)` in `omega` and `phi(omega) = x_phi(omega)^-1 omega`. We have

(1)  `x_(phi psi)(omega) = x_psi(omega) x_phi(psi(omega))`,   `x_(phi^-1)(phi(omega)) = x_phi(omega)^-1`,

and `phi(omega) = omega` if and only if `x_phi(omega) = 1`, for almost every `omega`.

**Soficity.** `R` is sofic if for every finite subset `A_0` of `[[R]]` and `eps > 0` there are a finite set `V`, not empty, and for each `phi` in `A_0 ∪ A_0 A_0` a partial bijection `Theta(phi)` of `V` such that

- `Theta(phi psi)` and `Theta(phi) Theta(psi)` agree at all but `eps|V|` points of `V`, for `phi, psi` in `A_0` (agree: both are undefined, or both are defined and equal);
- the share of the fixed points of `Theta(phi)` in `V` differs from `nu({omega : phi(omega) = omega})` by at most `eps`, for `phi` in `A_0 ∪ A_0 A_0`.

(Elek and Lippner; that this form agrees with theirs is due to Păunescu, *On sofic actions and equivalence relations*, [arXiv:1002.0605](https://arxiv.org/abs/1002.0605); see also Dykema, Kerr and Pichot, *Sofic dimension for discrete measured groupoids*.) It is enough to do this for finite subsets of a set `A` in `[[R]]` that is closed under products and inverses and dense for `d`. Indeed, the two conditions, used for a somewhat larger finite set in `A`, determine the share of the points at which `Theta(phi)` and `Theta(psi)` differ, up to a small error: `Theta(phi)` and `Theta(psi)` are both defined and equal at the fixed points of `Theta(phi)^-1 Theta(psi)`, and the domains are the sets of fixed points of `Theta(phi)^-1 Theta(phi)` and `Theta(psi)^-1 Theta(psi)`. (That `Theta(phi^-1)` is close to `Theta(phi)^-1` follows from the conditions for `phi, phi^-1` and their products.) So `Theta` is almost isometric on finite subsets of `A`, and for `phi` in `[[R]]` one can put `Theta(phi) = Theta(phi')` with `phi'` in `A` close to `phi`.

## 1. Local maps

Call an element `phi` of `[[R]]` *half-local* if there is a compact set `B` in `G`, a window, such that `x_phi` has values in `B`, and it depends only on `omega ∩ B` whether `omega` is in `dom(phi)`, and what `x_phi(omega)` is (almost everywhere). Let `A` be the set of all `phi` for which `phi` and `phi^-1` are half-local. By (1), if `phi` and `psi` have windows `B` and `B'`, then `phi psi` has the window `B' ∪ B'B`. So `A` is closed under products and inverses.

**Lemma 1.** `A` is dense in `[[R]]`.

*Proof.* Let `psi` be in `[[R]]` and `0 < eps < 1`. After removing a set of measure `eps` from `dom(psi)` we may assume that `x_psi` has values in a compact set `B`. Since points have measure 0, `B` is a disjoint union of finitely many Borel sets `A_1, ..., A_k` of measure at most `eps' = eps/(1 + |B|)`. The probability that some `A_i` contains two points of `omega` is at most `eps' + sum |A_i|^2 <= eps' (1 + |B|) = eps`: the first term is for the point 1 and a further point in the same `A_i`. For `i = 1, ..., k` let `X_i` be the set of all `omega` in `dom(psi)` with `x_psi(omega)` in `A_i` and `|omega ∩ A_i| = 1`. These sets are disjoint. Sets that depend only on `omega ∩ B''` for some compact `B''` are dense in the Borel sets. So there are disjoint sets `X'_i` of this kind, contained in `{|omega ∩ A_i| = 1}`, such that the sum of `nu(X_i Δ X'_i)` is at most `eps`. For `omega` in `X'_i` let `phi'(omega) = x^-1 omega`, where `x` is the point of `omega ∩ A_i`.

The map `phi'` is half-local, but perhaps not injective. The points `omega` with `phi'(omega) = omega'` are the sets `y^-1 omega'`, where `y` is in `omega'`, `y^-1` is in some `A_i` and `y^-1 omega'` is in `X'_i`. How many such `y` there are, and which, depends only on `omega' ∩ B'''` for some compact `B'''`. Let `phi` be the restriction of `phi'` to the set of all `omega` for which `phi'(omega)` has exactly one preimage under `phi'`. Then `phi` is injective, `phi` and `phi^-1` are half-local, so `phi` is in `A`.

It remains to estimate `d(phi, psi)`. Let `X` be the set of all `omega` at which `phi'` and `psi` are both defined and equal, and `D = dom(phi') \ X`. By construction `nu(dom(psi) \ X) <= 2 eps` and `nu(D) <= eps`. Since `psi` is injective, two different points of `X` have different images under `phi'`. So if `omega` in `X` is not in `dom(phi)`, then `phi'(omega) = phi'(omega_1)` for some `omega_1` in `D`. The set of all these `omega` is mapped by `psi` injectively into `phi'(D)`, and `nu(phi'(D)) <= nu(D)`, since `phi'` is a countable union of elements of `[[R]]` with disjoint domains, and these preserve `nu`. So `nu(X \ dom(phi)) <= eps`. Hence `phi = psi` on a subset of `X` that is missed by at most `3 eps` in `dom(psi)` and `2 eps` in `dom(phi)`. QED

## 2. Random points in a model

Let `A_0` be a finite subset of `A` and `0 < eps < 1/10`. Let `B` be a compact symmetric set in `G` that contains 1 and windows of all elements of `A_0 ∪ A_0 A_0` and of their inverses. Let `U` be an open relatively compact set that contains `B^10`. Let `M` be a `(U, delta)`-sofic approximation of `G` (BB, Definition 8), not empty, and `P = M[U]`. (There is one: a sofic approximation of `G` has members for open sets `U'` that contain `U`, and `M[U']` is contained in `M[U]`.) So `m = vol(M)` is finite and positive, and `vol(M \ P) <= delta m`. For `p` in `P`: `p.g.h = p.(gh)` if `g, h, gh` are in `U`, and `g -> p.g` is a homeomorphism from `U` to an open set which preserves measure. For each `g` the map `p -> p.g` is injective and preserves measure where it is defined (BB, Lemmas 2.1 and 2.5; `G` is unimodular). Disjoint copies of `M` form another such approximation, so we may take `m` as large as we like. The numbers `delta` and `m` will be chosen at the end.

Let `V` be a Poisson process on `M` with intensity `vol`. Almost surely this is a finite set, and the expectation and the variance of `|V|` are `m`. For `p` in `V ∩ P` let

`omega_p = {g in U : p.g in V}`.

It contains 1. If `p` and `q = p.g` are in `V ∩ P`, with `g` in `B^4`, then

(2)  `omega_q ∩ B^4 = g^-1 omega_p ∩ B^4`,

because `q.h = p.(gh)` for `h` in `B^4`. Let `V'` be the set of all `p` in `V ∩ P` such that `p.g` is in `P` for all `g` in `omega_p ∩ B^4`.

**Counting.** Let `F` be a Borel set in `Omega_1` that depends only on `omega ∩ B`, and let `N_F` be the number of all `p` in `V ∩ P` for which `omega_p ∩ B` is of the kind described by `F`. By the formula of Mecke the expectation of `N_F` is the integral over `p` in `P` of the probability that `V ∪ {p}`, seen from `p`, is of this kind. Since `g -> p.g` preserves measure on `B`, what is seen is `{1}` and a Poisson process on `B`, so this probability is `nu(F)`. Hence

(3)  `E N_F = vol(P) nu(F)`,   `Var N_F <= m (1 + |B^2|)`.

For the variance: `E N_F(N_F - 1)` is the integral over pairs `(p,q)` in `P x P` of the probability that both are of this kind in `V ∪ {p,q}`. If `p.B` and `q.B` are disjoint, the two events are independent and have probability `nu(F)` each. Otherwise `q` is in `p.B^2`, and for given `p` the measure of these `q` is at most `|B^2|`. So `E N_F^2 <= E N_F + (E N_F)^2 + m|B^2|`.

In particular, if `nu(F) = 0`, then almost surely `N_F = 0`.

**Few bad points.** `E |V \ V'| <= delta m (1 + |B^4|)`. Indeed, `E|V \ P| = vol(M \ P)`. And by the formula of Mecke for pairs the expected number of pairs `(p, p.g)` in `V x V` with `p` in `P`, `g` in `B^4` and `p.g` not in `P` is the integral over `g` in `B^4` of the measure of `{p in P : p.g not in P}`, which is at most `vol(M \ P)`.

## 3. The maps on the finite set

For `phi` in `A_0 ∪ A_0 A_0` and `p` in `V'` let

`Theta(phi)(p) = p.x`  with  `x = x_phi(omega_p)`,

if `omega_p` is of the kind described by `dom(phi)`. (Both depend only on `omega_p ∩ B`.) Otherwise, and for `p` outside `V'`, let `Theta(phi)(p)` be undefined. Since `x` is in `omega_p ∩ B`, the point `p.x` is in `V ∩ P`.

For almost every `omega` all equations in (1) hold, `x_phi(omega)` is in `omega ∩ B`, and `omega` is in `dom(phi psi)` if and only if it is in `dom(psi)` and `psi(omega)` is in `dom(phi)`. All this depends only on `omega ∩ B^3`. By (3), with `B^3` in place of `B` (and `B^6` in place of `B^2`), almost surely they hold for `omega_p` at every `p` in `V ∩ P`. So we may use them.

*Injective.* Let `q = Theta(phi)(p)`, `x = x_phi(omega_p)`. By (2), in the window `B` the set `omega_q` agrees with `x^-1 omega_p`. By the second equation in (1), `x_(phi^-1)(omega_q) = x^-1`. So `q` determines `x`, and `p = q.x^-1`.

*Products.* Let `phi, psi` be in `A_0`, and let `p` be in `V'`. If `omega_p` is not of the kind `dom(psi)`, both `Theta(phi psi)` and `Theta(phi)Theta(psi)` are undefined at `p`. Otherwise let `x = x_psi(omega_p)` and `q = p.x`. If `q` is in `V'`, then by (2) `omega_q` is of the kind `dom(phi)` if and only if `omega_p` is of the kind `dom(phi psi)`, and then `Theta(phi)(q) = q.y` with `y = x_phi(omega_q)`, and `q.y = p.(xy)`, which is `Theta(phi psi)(p)` by the first equation in (1). So the two maps can only differ at points `p` outside `V'`, or for which `Theta(psi)(p)` is outside `V'`. Since `Theta(psi)` is injective, these are at most `2 |V \ V'|` points.

*Fixed points.* `Theta(phi)(p) = p` if and only if `x_phi(omega_p) = 1`, because `g -> p.g` is injective on `U`. Let `F` be the set of all `omega` in `dom(phi)` with `x_phi(omega) = 1`. Up to measure 0 this is the set of the fixed points of `phi`. So the number of fixed points of `Theta(phi)` is between `N_F - |V \ V'|` and `N_F`.

*End.* Choose `delta` so small that `delta (1 + |B^4|)` is at most `eps^2/100`, and then `m` large. By the inequalities of Markov and Chebyshev and by (3), with positive probability all of the following hold: `| |V| - m | <= (eps/10) m`, `|V \ V'| <= (eps/10) m`, and `|N_F - vol(P) nu(F)| <= (eps/10) m` for the finitely many sets `F` that belong to the elements of `A_0 ∪ A_0 A_0`. Since `(1 - eps^2/100) m <= vol(P) <= m`, both conditions for soficity hold with `eps` for such a finite set `V`. QED

## 4. Remarks (not used above)

1. Exactness of the model was used only near most of its points, and only in a bounded window. This suggests why the converse can fail.
2. *Factors of the Poisson process* (the argument is the referee's). Let `G` be sofic and not compact, and let `P'` be an equivariant random set of points that is a factor of the Poisson process `P`, with finite positive intensity, on which `G` acts freely. Then the relation of `P'` is sofic. Take the relation on the pairs `(P, P')` seen from a point of `P` or of `P'`. Its restriction to the pairs seen from a point of `P` is `R(G)`, which is sofic, and this part meets almost every class. So the whole relation is sofic, and so is its restriction to the pairs seen from a point of `P'`. This maps onto the relation of `P'`, bijectively on classes, since `G` acts freely on `P'`. So partial maps can be lifted, with the same products and the same measure of fixed points, and the relation of `P'` is sofic.
