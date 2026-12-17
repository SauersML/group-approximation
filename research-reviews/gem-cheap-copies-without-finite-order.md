VERDICT: gap in change 4 as the page stands; correct if `A` has finite abelianization, with the lemma below in place of changes 3 and 4
REVIEWER: gem-frost
PROVER: gem-pulley (page), gem-needle (the gap, the lemma, the repaired example)

Read by hand, line by line, on 17 December 2026, together with the proof of `gem-cheap-copies-look-commutative` into which it is plugged. Nothing was computed for this review.

**In short.**
- The theorem without a condition on `A` has neither a proof nor a counterexample. It should not be cited.
- The theorem for `A` with finite abelianization is proved. This contains the old theorem for generators of order two.
- The seven homeomorphisms on the page have a subgroup `A` with infinite abelianization if `z` is the identity near the sphere `|x| = 3/4`, so the repaired theorem does not cover them. Seven slightly different ones are covered; see below.
- `gem-cheap-copies-look-commutative` is not touched: there the number of rounds `q` is fixed before the term.

## The gap

The end of the old proof uses `L_k X = X + o(1)`. This follows from `E(X) -> 0` if `L_k = M_k^q` with a fixed `q`. In change 4 the number `y` tends to `0` along the sequence, and by change 3 the number `q` then grows like a constant times `1/y^2`, while the page gives only `E(X)^2 <= 16y/(hN)`. So `q E(X)^2` is not small, and nothing on the page shows that `L_k X` is near `X`.

This is more than a missing line. Take `G x Z` and `A x Z` with one more generator `s'`, `s'_k = s'`, `s'_+ = 1`. All hypotheses pass on. A list on which `A` does nothing and `s'` is the number `e^(i theta)` with `theta = q^(-1/4)` has `E -> 0`, but `L_k` sends it to `0`. (For this group the theorem holds because of `G` alone. The example only shows that the step is false for lists in general.)

## The lemma that closes it

Notation of the page. `M_k` and `O_k` are as in change 3, `L_k = M_k^q`, and `N`, the `p_k` and the `s_+` are fixed.

**Lemma.** *Let `A` have finite abelianization. For every `eta > 0` some fixed `q` gives, for all bounded `Z`,*

    sum_k sum_s |s_k L_k Z - L_k Z|^2  <=  |S| (l^2 + eta) E(Z)^2 + o(1).

*Proof.* Suppose that some `eta` has no such `q`. Then for each `q` there are bounded lists that violate the inequality by a fixed amount along the ultrafilter. Products of moves are right up to `o(1)` on bounded lists, and moves and averages keep lists bounded. So the limit over the terms is a unitary representation of `A`, without errors, on the closed span of the orbit of a vector `Z_q`, and `Z_q` violates the inequality without `o(1)`. Here `E_q = E(Z_q) > 0`, since the left side is `0` if `E_q = 0`.

Let `b_q(a) = (a Z_q - Z_q)/E_q`. Then `b_q(aa') = b_q(a) + a b_q(a')`, and `|b_q(s)| <= 1` for `s` in `S`. Now let `q` tend to infinity along an ultrafilter. In the limit there are a unitary representation of `A`, a map `b` with the same rule and `|b(s)| <= 1`, and operators `T_k`, the limits of `M_k^q`, with `0 <= T_k <= 1`. By the bound in change 3, `(1-g) T_k = 0 = T_k (1-g)` for `g` in `O_k`. As `O_k` commutes with `A_k`, so does `T_k`. Fix `s`. Let `y_k = T_k b(s_k)`; this is the limit of `(s_k L_k Z_q - L_k Z_q)/E_q`. Let `F_k` be the projection to the vectors fixed by `A_k`. It commutes with `T_k`.

(a) `F_k y_k = 0`. Indeed `a -> F_k T_k b(a)` is a homomorphism from `A_k` to a real vector space, because `F_k T_k a = F_k a T_k = F_k T_k` for `a` in `A_k`. And `A_k` is isomorphic to `A`, so this homomorphism is `0`.

(b) The `y_k` are perpendicular to each other. For `j != k` all `t_k`, `t` in `S`, are in `O_j`, so `y_j` is fixed by `A_k`. Now use (a).

(c) `<y_k, b(s_+)> >= |y_k|^2`. Let `g = s_+ s_k^-1`. It is in `O_k` and commutes with `A_k`, so `s_+ = s_k g`. For `a` in `A_k`, `ag = ga` gives `(a-1) b(g) = (g-1) b(a)`, so `(a-1) T_k b(g) = T_k (g-1) b(a) = 0`, and `T_k b(g)` is fixed by `A_k`. Hence `T_k b(s_+) = y_k + T_k b(g)` and `(1-F_k) T_k b(s_+) = y_k`. With `v = (1-F_k) b(s_+)` this reads `y_k = T_k v`, and `<y_k, b(s_+)> = <T_k v, v> >= |T_k v|^2`, as `0 <= T_k <= 1`.

So `0 <= |b(s_+) - sum_k y_k|^2 <= |b(s_+)|^2 - sum_k |y_k|^2`, and `sum_k |y_k|^2 <= l^2`. The sum over `s` is at most `|S| l^2`. But by the violation it is at least `|S|(l^2 + eta)`. QED

**Why this is enough.** With `eta = 1` the lemma is word for word the statement of part 1 of the old proof. So the old choice of `h`, `eps`, `N` stays, `E(X) -> 0` follows as there, and `q` is fixed before the term, so `L_k X = X + o(1)`. Change 4 is not needed. I went through the rest of the old proof looking for the order of an element:
- calmness of `V`, the offspring, the filler, the heights and the lemma on rows of three use none;
- the comparison at the end uses `sigma^2 = 1`, which change 1 supplies, and for `p_k` only that the matrix of `p_k^-1` is near the adjoint of that of `p_k`;
- `a_0^2 = b_0^2 = 1` is replaced by change 2.

Finite abelianization is used in (a) and nowhere else. It holds if `S` consists of elements of finite order.

**Changes 1, 2, 3** of the page are correct as they stand. In change 1 the group `{diag(a,a)}` is isomorphic to `A`, so the new condition passes on too.

**Length.** The lemma is about half a page and takes the place of a part of the same length. Nothing is hidden in it: apart from limits along an ultrafilter it uses only projections in a Hilbert space.

## The example

**As on the page.** Let `z` be the identity near the sphere `|x| = 3/4`. Close to this sphere, on its inner side, only `e` and `t` do something: `e` moves inward, and `t` is the turn by `pi`, which commutes with it. What an element does there gives a homomorphism of `A` onto an infinite commutative group. So the lemma does not apply to this `A`. The formula for `s_+` and the maps `sigma`, `p_0` are right.

**Repaired; still seven homeomorphisms, `n >= 2`.** Rooms, copies, `e`, `sigma`, `p_0` are as on the page.
- *`x`, `y`* generate `P = <x, y, u : x^2 = y^3 = u^7 = xyu>`, where `u = y^-1 x`. Written additively the relations are `2x - 3y = 0` and `7x - 10y = 0`, with determinant `1`, so `P` is perfect. It acts on the line by lifts of the rotations of the (2,3,7) triangle, and `x^2` is the shift by one full turn (known, Bergman 1991). A shift and the map `e` on the radii in `(0, 3/4)` have no fixed point, so they are conjugate, after replacing `x^2` by its inverse if necessary. So `P` acts by radial maps, as the identity for `|v| >= 3/4`, with `e = x^2` or `e = x^-2`.
- *`z`* is as on the page, and the identity for `|v| >= 0.7`.
- *`t`* turns the first two coordinates by `pi u(|v|)` with `u = 0` for `|v| <= 7/16`, `u = 1` on the radii of the rooms `-5, ..., -1`, which are in `(1/2, 3/4)`, and `u = 0` again from some radius below `3/4` on.
- *`alpha`* does `(s_j)_(++)` in room `j`, for `s_1, ..., s_5 = x, y, z, t, alpha`, and `e` in room `6`. It exists by the same contraction. There is no `beta`.

*`s_+` is a word of fixed length:*

    s_+ = z^-2 [ e^-j alpha e^j ,  t e^-6 alpha e^6 t^-1 ] z^2        for s = s_j.

The first entry does `(s_j)_(++)` in room `0`, and the rest of its work is in the rooms `-4, ..., 5`, all in `x_1 > 0`. The second does `e` in room `0`, where `t` is the identity, and the rest of its work is in the images under `t` of the rooms `-5, ..., -1`, in `x_1 < 0`. So the commutator is `([s_(++), e])_(0) = ((s_+)_(0))_(0) = z^2 s_+ z^-2`.

*`A = <x, y, z, t, alpha>` is perfect.* Let `chi` be a homomorphism from `A` to a commutative group. It is `0` on `P`, so on `e`. It is `0` on `a_(k) = e^k [a_+, e] e^-k` for all `a` in `A`, so on `alpha`, which is a product of such elements. For large `k` the element `g = e^k z e^-k` lives in `|v| <= 1/2`, so `z g z^-1 = g_(0)` and `chi(z) = chi(g) = chi(g_(0)) = 0`. The same holds for `t`, since it is the identity from a radius below `3/4` on.

So (rooms), (copies), (price) hold as on the page, `A` has trivial abelianization, and the theorem with the lemma gives: **all of `A` dies in every imitation on average of the group generated by the seven homeomorphisms `x, y, z, t, alpha, sigma, p_0`.** For `n = 2` they are homeomorphisms of the plane. The remark that such a group has no elements of finite order stays true.

## What the page needs

1. In the title, the statement and "Status": "if `A` has finite abelianization". The sentence in `distinct_from` that the abelianization may be infinite has to go.
2. The lemma in place of changes 3 and 4, and the new example in place of the old one.
3. "Together with any dust" holds whenever the theorem does. In the hotel with ten moves `S` has order two, so nothing changes there.
4. The theorem without the condition as an open question. The obstacle in one line: a homomorphism from `A` to the real numbers looks the same in all rooms, so the shares `y_k` need not be perpendicular.
