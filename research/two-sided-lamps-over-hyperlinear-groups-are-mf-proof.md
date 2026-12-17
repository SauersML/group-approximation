---
rg: 2
id: two-sided-lamps-over-hyperlinear-groups-are-mf-proof
kind: route
title: "Let each lamp be the reflection in one matrix, seen as a vector for the Hilbert-Schmidt norm"
target: two-sided-lamps-over-hyperlinear-groups-are-mf
requires: []
---

Write `tr` for the normalized trace on `k × k` matrices, and `<X,Y> = tr(X Y*)`, `|X|_2 = <X,X>^(1/2)`. With this inner product the matrices form a Hilbert space `H_k` of dimension `k^2`. Unitary matrices are unit vectors in it. For a unit vector `X` let `P(X)` be the projection onto its line. For unit vectors `|P(X) - P(Y)| ≤ 2 |X - Y|_2` and `|P(X) P(Y)| = |<X,Y>|`, where `|.|` is the operator norm on `H_k`.

**The matrices.** Let a finite set `T` of elements of `W(Q)` and `e > 0` be given. Let `M` be a finite subset of `Q` that contains 1 and every element of `Q` that occurs below; it depends only on `T`. As `Q` is hyperlinear, there are `k` and unitary `k × k` matrices `m(q)`, `q` in `M`, with

- `|m(q) m(q') - m(q q')|_2 < e` if `q, q', q q'` are in `M`, and `|m(q^-1) - m(q)*|_2 < e` if `q, q^-1` are in `M`;
- `|tr(m(q) m(q')*)| < e` for `q ≠ q'` in `M`.

(The second line is the usual form of hyperlinearity with traces near 0, applied to `q q'^-1`.)

For the free generators `s` of `F` that occur in `T` put `v_s = m([s])`, and `v_s = 1` for the others. This gives a homomorphism `w ↦ v_w` from `F` to the unitary matrices. For the finitely many words `w` that occur, `|v_w - m([w])|_2 ≤ c e`, where `c` depends only on `T`. Here one uses that `|.|_2` doesn't change under multiplication by unitary matrices.

Let `F × F` act on `H_k` by `V(a,b) X = v_a X v_b*`. This is a unitary representation, with no error. For `q` in `M` let `p_q = P(m(q))` and `x_q = 1 - 2 p_q`.

**The relations.** For `q` in `M` and the `(a,b)` that occur, `V(a,b) p_q V(a,b)*` is the projection onto the line of `v_a m(q) v_b*`. This matrix is within `c' e` of `m([a] q [b]^-1)` in `|.|_2`. So

    |V(a,b) x_q V(a,b)* - x_(q')| ≤ 4 c' e,      q' = (a,b) · q.

For `q ≠ q'` we have `|p_q p_(q')| < e`, so `x_q` and `x_(q')` commute up to `8e`. And `x_q^2 = 1`. Fix an order of `M` and send the element with the lamps `D`, a finite subset of `Q`, and the actor `(a,b)` to `(product of the x_q, q in D) · V(a,b)`. By these three facts this map is multiplicative on `T` up to a constant times `e`, and the constant depends only on `T`.

**No element is lost.** Let `g ≠ 1` in `T` have the lamps `D` and the actor `(a,b)`.

- If `(a,b) = 1`, then `D` is not empty. For `q` in `D` apply the product of the `x_(q')` to the unit vector `m(q)`. The factor `x_q` gives `-m(q)`, and every other factor moves `±m(q)` by at most `2e`. So the image of `g` has distance at least `2 - 2 |D| e` from 1.
- If `(a,b) ≠ 1`, use a second model: `F × F` is residually finite, so there is one finite quotient in which all the nontrivial actors in `T` stay nontrivial. Its regular representation, with all lamps sent to 1, is a representation of `W(Q)`, and there `g` has distance at least `3^(1/2)` from 1.

The direct sum of the two models does what is needed for `T` and `e`. So `W(Q)` is MF. QED
