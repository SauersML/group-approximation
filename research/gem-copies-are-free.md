---
rg: 2
id: gem-copies-are-free
kind: claim
title: The disturbances that copies of one involution cause in different rooms, each seen only from its own room, are perpendicular and together cost at most as much as the single move that runs all copies at once
---
**Setting.** `A` is a group and `I` a set of rooms. For `i` in `I` there are an element `s_i` with `s_i^2 = 1` and a subgroup `A^i` that commutes with `s_i` ("the moves that do nothing in room `i`"). There is one element `s_+` with `s_+^2 = 1` ("everywhere"). For all `i != k` in `I`

    s_k in A^i,    s_+ s_i in A^i.

`A` acts on a Hilbert space `H` by unitary maps, and `b : A -> H` satisfies `b(gh) = b(g) + g b(h)` (a cocycle). `P_i` is the projection to the vectors fixed by `A^i`.

**Statement.** `sum_{i in I} |P_i b(s_i)|^2 <= |b(s_+)|^2`.

**Argument** (written by its author, not yet read by anybody else, hence no route).

1. If `g^2 = 1`, then `0 = b(1) = b(g) + g b(g)`. So `g` turns `b(g)` into its negative.
2. If moreover `g` lies in `A^i`, then `P_i g = P_i`, so `P_i b(g) = P_i g b(g) = -P_i b(g)`, and this is `0`.
3. `s_+ s_i` commutes with `s_i`, so `s_+` does, and `g = s_+ s_i` has square `1`. By 2, `P_i b(s_+) = P_i b(g) + P_i g b(s_i) = P_i b(s_i)`. Call this vector `y_i`.
4. For `k != i` the move `s_k` fixes `y_i`, as `s_k` lies in `A^i`. It turns `y_k` into its negative, as it does this with `b(s_k)` and commutes with `P_k`. So `<y_i, y_k> = 0`.
5. `<b(s_+), y_i> = |y_i|^2` by 3. For finitely many `i`, `0 <= |b(s_+) - sum y_i|^2 = |b(s_+)|^2 - sum |y_i|^2`.

**The price cannot be lowered.**
- The constant `1` is best. Take `A = (Z/2)^n` acting on `R^n` by signs, `s_i` the sign of the coordinate `i`, `s_+` their product, `b(s_i) = e_i`, `b(s_+) = (1,...,1)`. Both sides are `n`.
- A single cheap move "everywhere" is needed. In the lamplighter group `Z/2 wr Z` acting on `l^2(Z)`, let `s_i` be the lamp at `i`, which turns `e_i` into its negative, and let the shift move the coordinates. There is a cocycle with `b(s_i) = e_i` and `b(shift) = 0`. The two generators cost `1`, and `n` rooms cost `n`. By the statement, a move that agrees with `s` in `n` rooms has length at least `sqrt n` in this group.

**What it is for.** It replaces the lemma "Copies are free" in the proof that the hotel group with eleven moves has no imitation by finite matrices (`hotel-with-eleven-moves-has-no-matrix-imitation-proof`). There the lemma has errors, and four constants to control them. They can be removed first:
- Choose numbers `mu -> infinity`, one for each term of the model, so slowly that `sqrt(mu) |g^ k^ - (gk)^| -> 0` for all `g`, `k`.
- Let the players of the game hold any full, symmetric and honest lists, and let each pay a fine of `mu` times the square of the disturbance `E` of the own list. The game stays fair and linear, so there is an unbeaten list `X`, that is, `Phi(X,Z) <= mu E(Z)^2 - mu E(X)^2` for all `Z`. The list that consists of the matrix `1` gives `mu E(X)^2 <= 1`.
- Then `b(g) = sqrt(mu) (gX - X)` is a cocycle in the limit, with `|b(s)| <= 1` for the generators.

The text of the paper with these changes is `notes/short-proof/one-stroke/copies-are-free.tex`. It is as long as before, but only one constant is left, the number of rooms.

## Attempts
- *Let the unbeaten list be harmonic, so that no averages over `A^i` are needed.* If `X` could be varied freely, the least fine would give `sum_s b(s) = 0`, and for suitable weights a harmonic cocycle already has `P_i b(s_i) = b(s_i)`. It breaks at the word "full": the average of `X` and `gX` is not full, the missing part has size `t |b(g)|^2 / mu` for a step of length `t`, and its disturbance is of the same first order in `t` as the gain. A form of the game in which the missing part pays no fine would revive this.
- *Energies with all copies of copies, weighted by a factor for each level.* Six factors cost `36`, the weights must have a finite sum over `n^m` copies at level `m`, and the two conditions contradict each other. Without a move "everywhere" this is no surprise, see the lamplighter group.
