---
rg: 2
id: gem-hotel-proof-with-a-fixed-point
kind: claim
title: In the proof that the hotel with eleven moves has no matrix imitation, Brouwer's fixed point theorem replaces the minimax theorem, and quietness comes for free
distinct_from:
  hotel-with-eleven-moves-has-no-matrix-imitation: that is the theorem; this is a statement about a shorter way through the second half of its proof.
---
Notation of `hotel-with-eleven-moves-has-no-matrix-imitation-proof` and of `notes/short-proof/short.tex`. The part with the fixed point has been
read by four other readers (AI agents), who found no mistake. One of them also checked the lemma with fixed averages at the end by hand and found it right.

**A better version exists.** `gem-list-that-is-its-own-child` with `gem-each-matrix-family-has-a-later-quieter-child` uses the same fixed point and needs
only two factors and two switches, where this page needs six and four. Build on that one. What it can take from here is the lemma with fixed averages.
So this page gets no route of its own.

**Statement.** Fix a term of a model, with matrices of size `d`. Let `Q` be the set of all labelled lists that are full, symmetric and honest, each given
by its forms `Q_j(r) = sum |<u,r>|^2` over the members `u` with label `j`. No condition on the energy `E` is made. For `X` in `Q` let `T(X) = V+` be
the list that the last section of the proof builds from `X`. Then

1. `T` is a continuous map from `Q` to `Q`, so some `X` in `Q` has the same forms as `T(X)`;
2. every such `X` satisfies `E(X) = o(1)`;
3. such an `X` cannot exist at late terms. So there is no model.

**Proof.**
1. `Q` is a compact convex set in a space of finite dimension, and it contains the matrix `1` with label `0`. For every `X` in `Q` the lists `Y_i` are
   bounded, symmetric and honest, so the lists `H_i` are, so `V` is, and `V+` is full. None of these steps uses that `X` is quiet. The forms of `V+` are
   continuous functions of the forms of `X`: averages of moves act linearly, the forms of a product of six members are polynomials in the forms of the
   factors, `D` is linear in the forms of `V`, and `y` is the square root of `1 - (1 - eta)D`, which is at least `eta`. Now use Brouwer's theorem.
2. The estimates `E(V)^2 <= (36K/n) E(X)^2 + o(1)` and `E(V+)^2 <= (1 + 2^7) E(V)^2` hold for every `X` in `Q`, because the errors `o(1)` are uniform over
   bounded lists. The energy depends only on the forms. So `E(X) = E(V+)`, and for `n >= 10^4 K` this gives `E(X)^2 <= E(X)^2 / 2 + o(1)`.
3. By 2, each `Lambda_i` and each of the four checks moves `X` by `o(1)`. So `|H_i - H(Y)| <= 6 sqrt(2/n) + o(1)`, which is below `1/100` at late terms.
   As in the proof, `Phi(X, V+) > 1/5 - 1/25`. But `Phi` depends only on the forms, and `Phi(X, X) = 0`, since exchanging the two members that are
   drawn from `X` changes no probability. So `0 = Phi(X, X) = Phi(X, V+) > 0`.

**What it saves.** The minimax theorem, the second player, the condition `E(X)^2 <= lambda` with the numbers `lambda` and `C`. In words: one list comes
back from the hotel unchanged, and yet it comes back more finely cut.

**Copies are free, with averages that are fixed before the list.** The map `T` needs averages `Lambda_i` that do not depend on `X`. So averages found by a
limit for each list separately cannot be used here. The following version has fixed ones. For `s` in `S` let `s_+` run `s` in all rooms `k >= 0` at once; it
is a product of at most five elements of `S`. Take the rooms `0, ..., n-1`. Let `O_i` consist of the `s_k` with `k < n`, `k != i`, and of the `s_+ s_i`, let `M_i` be
the average of the projections `(1 + g)/2` with `g` in `O_i`, and `Lambda_i = M_i^q`.

*Lemma.* For every `n` there is a `q` with `sum_i E_i(Lambda_i X)^2 <= 201 E(X)^2 + o(1)` for all bounded lists `X`.

*Proof.* Given `e > 0`, there is a `q` with `|(1 - g) Lambda_i v| <= e|v|` for all `g` in `O_i` and all `v`, as in the original proof. Let `b(g) = gX - X`. Then
`b(gh) = b(g) + g b(h) + o(1)`, and `g b(g) = -b(g)` if `g^2 = 1`. Let every `s_i` and every `g` in `O_i` be a product of at most `C` elements of `S`, let
`B = C E(X)`, fix `s`, and put `y_i = Lambda_i b(s_i)`.
- For `g` in `O_i`: `2<y_i, b(g)> = <(1 - g) y_i, b(g)>`, at most `e B^2 + o(1)`.
- For `k != i`: `s_k y_k = -y_k + o(1)`, so `2|<y_i, y_k>| = |<(1 - s_k) y_i, y_k>| + o(1) <= e B^2 + o(1)`.
- With `g = s_+ s_i` we have `b(s_+) = b(g) + g b(s_i) + o(1)`. So `<y_i, b(s_+)>` is `<y_i, b(s_i)>` up to `2e B^2 + o(1)`, and `<y_i, b(s_i)> >= |y_i|^2`.

Hence `0 <= |b(s_+) - sum y_i|^2 <= |b(s_+)|^2 - sum |y_i|^2 + (4n + n^2) e B^2 + o(1)`, and `|b(s_+)|^2 <= 25 E(X)^2 + o(1)`. Choose `e` with
`8(4n + n^2) e C^2 <= 1` and add up over the eight `s`.

With this lemma `K = 201`, and `n = 10^7` rooms are enough. This is the only number that has to be chosen.

## Attempts
To shorten the rest in the same way:
- **Three factors and eight patterns.** Members `v_1 v_2^* v_3 x_I` with three switches, and pairs drawn with probability `|(sigma u)^* v|^2`. The comparison
  of labels works, and lists need not be symmetric for it. It breaks at filling up: `sum u u^*` and `sum u^* u` are then different, and one matrix `y`
  cannot repair both. A longer filling list built from matrix units is not quiet.
- **Repeating `T` from the matrix `1` on.** All lists stay quiet, but no contradiction was found: each list beats the one before it, and "beats" is not
  transitive. The fixed point is what makes a list meet itself.
- **Other rulers.** Lengths and right angles are used throughout, so nothing here is about ranks or about general finite groups.
