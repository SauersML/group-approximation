---
rg: 2
id: gem-hotel-proof-with-a-fixed-point
kind: claim
title: In the proof that the hotel with eleven moves has no matrix imitation, Brouwer's fixed point theorem replaces the minimax theorem, and quietness comes for free
distinct_from:
  hotel-with-eleven-moves-has-no-matrix-imitation: that is the theorem; this is a statement about a shorter way through the second half of its proof.
---
Notation of `hotel-with-eleven-moves-has-no-matrix-imitation-proof` and of `notes/short-proof/short.tex`. The argument below has been checked only by
its author. No route is attached until somebody else has read it.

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

## Attempts
To shorten the rest in the same way:
- **Three factors and eight patterns.** Members `v_1 v_2^* v_3 x_I` with three switches, and pairs drawn with probability `|(sigma u)^* v|^2`. The comparison
  of labels works, and lists need not be symmetric for it. It breaks at filling up: `sum u u^*` and `sum u^* u` are then different, and one matrix `y`
  cannot repair both. A longer filling list built from matrix units is not quiet.
- **Repeating `T` from the matrix `1` on.** All lists stay quiet, but no contradiction was found: each list beats the one before it, and "beats" is not
  transitive. The fixed point is what makes a list meet itself.
- **Other rulers.** Lengths and right angles are used throughout, so nothing here is about ranks or about general finite groups.
