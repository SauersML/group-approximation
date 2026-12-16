---
rg: 2
id: mapping-torus-presentations-have-sharp-tree-defect-proof
kind: route
title: Push every a-edge up to the next marked level; the bound by b_2^(2) and the Euler characteristic show that nothing more can be saved
target: mapping-torus-presentations-have-sharp-tree-defect
requires:
  - broken-2-cells-at-least-second-l2-betti-number
---

Notation as in `broken-2-cells-at-least-second-l2-betti-number`; words are read from right to left, and `a(u, x)` is the word of the rerouted path that starts at `x` and reads `u`. Let `k_0` be the number of the `a_i` (called `k` in the claim) and `A` the free group on them.

**Upper bound.** All `a_i` have exponent sum 0 in `t`, and so have the relators `v_1, ..., v_j`. So there is a homomorphism from `G` onto the integers with `a_i -> 0` and `t -> 1`. Let `Z_0` be a free
probability-measure-preserving action of the integers, `X_1` a free one of `G`, and `X = Z_0 x X_1`, where `G` acts on `Z_0` through this homomorphism. So the `a_i` do not change the coordinate in `Z_0`.

Let `e > 0`. There is a Borel set `B` in `Z_0` of measure at most `e` such that for almost every `z` some `t^k z` with `k >= 0` is in `B`. Let `k(z)` be the least such `k` (on the exceptional null set, which we take invariant, let all `p_s(x) = s`). Put, for `x = (z, x_1)` and `k = k(z)`,

    p_t(x) = t,      p_(a_i)(x) = t^(-k) Phi^k(a_i) t^k.

In `G` we have `t^k a_i t^(-k) = Phi^k(a_i)`, so this is a rerouting. As the `a_i` do not change `z`, `a(w, x) = t^(-k) Phi^k(w) t^k` for every `w` in `A`.

Let `z` be outside `B`. Then `k = k(z) >= 1` and `k(tz) = k - 1`. So

    a(t a_i, x)      = t . t^(-k) Phi^k(a_i) t^k            = t^(-(k-1)) Phi^k(a_i) t^k,
    a(Phi(a_i) t, x) = t^(-(k-1)) Phi^(k-1)(Phi(a_i)) t^(k-1) . t = t^(-(k-1)) Phi^k(a_i) t^k.

So the 2-cell of `t a_i t^(-1) = Phi(a_i)` at this place is not broken. (How the relator is written does not matter, by (1) in the proof for `broken-2-cells-at-least-second-l2-betti-number`.) The sum of the errors is at most `k_0 e + j`. So `td(P) <= j`.

**Lower bound.** Let the presentation complex be aspherical. `G` is infinite, so `b_0^(2) = 0`, and the Euler characteristic gives

    b_2^(2)(G) = b_1^(2)(G) + 1 - (k_0 + 1) + (k_0 + j) = b_1^(2)(G) + j.

With Theorem 1 of `broken-2-cells-at-least-second-l2-betti-number`

    j >= td(P) >= b_2^(2)(G) = b_1^(2)(G) + j >= j.

So all are equal, and `b_1^(2)(G) = 0`.

**Example.** The four relators of the Rips presentation have exponent sum 0 in `t`, the first two have the form `t a_i t^(-1) = Phi(a_i)` with `Phi(a_i) = A_i`, and `j = 2`. The words are long and different, so no relator is a cyclic conjugate of another one or of its inverse. A `C'(1/6)` presentation of this kind without proper powers has an aspherical presentation complex (Lyndon--Schupp, *Combinatorial Group Theory*, Chapter III), and
its group is hyperbolic. Each relator contains `t` exactly twice, with opposite signs. In a proper power two such letters would have the same sign, so the relators are not proper powers. QED
