---
rg: 2
id: gem-one-quiet-room-doubles-the-best-bundle
kind: claim
title: If a finite staff can work in each room and in all rooms at once, and a central sign hides in one more room, then rotations of finite-dimensional spaces cannot tell the sign from doing nothing, with one error bound for all dimensions
distinct_from:
  gem-fair-bundles-double-in-the-hotel: "The same fair bundles, the same doubling, and nearly the same rules for the group. There the proof passes to a limit space along a sequence. Here only finitely many rooms and finitely many moves are used, and the error is one number that does not depend on the dimension."
  gem-cheap-copies-and-a-hidden-switch: "That theorem also covers errors on average, needs the extra moves sigma and p_k of square 1, and has a longer proof. Here the movers g_k are any elements, and only worst-case errors are treated."
---
**Statement.** Let `c` be an element of a group `G` that commutes with all of `G`, `cc = 1`, `c` not `1`. Let `S` be a finite set of `h` elements of `G` that undo themselves, and `A` all products of members of `S`. Suppose there are `z` in `A`, `x` in `G`, elements `g_1, g_2, ...` of `G`, and for each `s` in `S` an element `s_+`, a product of at most `L` members of `S`, such that with `s_k = g_k s g_k^-1`, for all `s, t` in `S` and all `j` not `k`:
- `s_k` is in `A`; `s_+ s_k` undoes itself and commutes with `t_k`;
- `s_k` commutes with `t_j`, `x` and `z`; and `z x = c x z`.

To *imitate* a finite list of elements up to `e` is to choose a dimension `d` and for each `g` in the list a rotation `g^` of `d`-dimensional space with `|g^(h^v) - (gh)^v| <= e|v|` for all `v`, whenever `g`, `h`, `gh` are in the list. Then there are a finite list and a number `e0 > 0` such that in every imitation of the list up to `e < e0`, in every dimension, `c^` moves each `v` by at most `2e|v|`. So `G` is not MF.

**Example.** The hotel with a staff of seven: `h = 7`, `L = 5`. The proof uses `n > 8h(LL+1)` rooms, here 1500.

**What is known.** That there are groups that are not MF was known before. The rules are nearly those at the end of `gem-fair-bundles-double-in-the-hotel`, and so are the bundles and the doubling. What differs here is the way to the quiet room, which uses only averages of finitely many moves, and one *score*, size minus a large multiple of the noise, in place of "large and quiet".

## Attempts
- *One page.* Not reached: about three pages. Half of the text shows that a finite staff can work in one room and in all rooms at once, and finds the quiet room by averaging. A simpler group, or a quiet room without averaging, would help.
- *Errors on average (hyperlinear, sofic).* Not covered. The proof uses that an error costs the same for all tables, and this is false on average. For that see `gem-cheap-copies-and-a-hidden-switch`.
