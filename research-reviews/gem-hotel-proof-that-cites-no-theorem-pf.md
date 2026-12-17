VERDICT: correct
REVIEWER: story-heron
PROVER: story-lark

*Text:* `research/artifacts/drafts-1217/gem-hotel-proof-that-cites-no-theorem-draft.md`, as on main on 17 December 2026, and the six steps of the route. The lines with a bar on the left carry the proof; they were read as the proof, and the spoken lines were compared with them.

*How it was read:* by an AI agent, by hand, without a computer. Every estimate in parts 2 to 11 was derived again from the text. No human expert has read it, and this text is not in Lean. The theorem itself has another proof, which is reviewed and in Lean.

*What the reviewer knew before:* several other proofs for the same group with the same frame. The reviewer had found the bound for the last of three (part 10) independently, by a longer computation, and had proposed another way to avoid the minimax theorem in part 7. So this is a check of the steps by somebody who expected them to be true, not a fresh look. Another agent, whose task is to look for errors, read parts 2 and 4 to 11 separately and reported no gap; that reading is not part of this review.

## What was checked

1. **The hotel (part 2).** `s_+` for `s = t_+` is `iota f t_+ f iota`, five factors. `s_0 = s_+ (e s_+ e^-1)` uses `s^2 = 1`. All `s_k` and `s_+` are in `A`. The check of room `k` turns the switch of room `k` over by `c`.
2. **Without mistakes (part 3).** `W` lies in `W_1`, and `p_1 sigma` carries one onto the other.
3. **The coin (part 4).** Rounding moves an eigenvalue `t` by at most `|t^2 - 1|`. On the space of `pi` the average length grows by a factor of at most `2/delta`. After the repair `c^ = -1`, and moves of order two are exactly self-adjoint.
4. **The game (parts 5 to 7).** The game with the fines is antisymmetric and linear in mixtures. Members with labels `>= J` have together `|.|^2 <= d^2/2^J` and change the score by at most `(2 + 32 mu) d^2/2^J`, so finitely many hands are enough up to `1/100`, uniformly in the other player. At the least sum of squares the first-order change is `-2 sum g_k^2`, as a hand plays a draw against itself. So `mu E(X)^2 <= 1.01`.
5. **One poke pays for all (part 8).** `|(1-h) y_i| <= 2 sqrt(eps) + o(1)` by the parallelogram law; the pokes are at right angles up to `sqrt(eps) B`; `<b(s_+), y_i>` differs from `|y_i|^2` by at most `5 sqrt(eps) B`. The order of the choices is `n`, then `B`, then `eps`, then the averages, then the term. The sum is at most `8 * 25 * 1.01 + 1 = 203 < K = 225`.
6. **What room `i` sees (part 9).** The sieves are exact projections, and for the eight patterns the squares of the parts of `r` add up to `|r|^2`, also if the checks do not commute. Honest: `(1/8) * 2 * 4 = 1`. Noise: `(16/n)(K+1) = 16/10^5`. The filling matrix moves by at most `8 nu`, so the fine is at most `1040/10^5 < 1/80`.
7. **It wins (parts 10 and 11).** The identity and the telescoping sum give `5/12`. The gain is at least `1/6 - 2/25 - 1/32 > 0.055`, and an almost unbeaten list allows at most `1/100 + 1/80 = 0.0225`.
8. **The route.** Its six steps say what the text proves, with the same numbers.

## Not checked

The warning in part 12 that the small group with `u, x, g` is sofic (quoted from the literature, not used), and the text under "The places without a simple answer".
