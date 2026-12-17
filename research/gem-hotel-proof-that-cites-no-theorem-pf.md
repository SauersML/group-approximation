---
rg: 2
id: gem-hotel-proof-that-cites-no-theorem-pf
kind: route
title: Take a list that is nearly unbeaten in a fair game with a fine for noise, hang copies of it into the rooms of the hotel, and let one room see a list that beats it
target: gem-hotel-proof-that-cites-no-theorem
requires: []
---
The complete proof is the text [`research/artifacts/drafts-1217/gem-hotel-proof-that-cites-no-theorem-draft.md`](artifacts/drafts-1217/gem-hotel-proof-that-cites-no-theorem-draft.md); its lines with a bar on the left contain every definition and estimate. Its steps:

1. **The hotel** (part 2). Eight programs of order two generate a group `A` that contains the copy of each program in each room, and for each generator `s` the move `s_+` that runs `s` in all rooms `k >= 0` at once, a product of at most five generators. A check notices a switch in its own room: `z_k x_k = c x_k z_k`.
2. **The coin is minus one** (part 4). An imitation of `G` gives unitary matrices with small errors, exactly `-1` for `c`, and exactly self-adjoint for moves of order two. A factor `mu` tends to infinity so slowly that the errors, multiplied by its root, still tend to `0`.
3. **A nearly unbeaten list** (parts 5 to 7). Lists of matrices with honest labels play a fair game with a fine of `mu` times the noise. Honest labels die out because the matrices have finite size, so finitely many lists are enough up to `1/100`. Mix the one that is beaten least; copying from those who beat it would improve it, so nobody beats it.
4. **One poke pays for all** (part 8). Averaged over what the other rooms do, the disturbances of `n` rooms are at right angles up to a small error, and `s_+` contains them all. So, at late terms of the model, their squares add up to at most `K + 1` with `K = 225`, for every `n`.
5. **What one room sees** (part 9). Hang the list into `n = 22 600 000` rooms and three switches into three more. Products of four members and a pattern of switches may carry a label one higher than the best of the four. Seen from a room and averaged over the rooms, they form a list with little noise.
6. **It wins** (parts 10 and 11). The last of three members in a row is the highest with probability at most `5/12` (`gem-last-of-three-is-rarely-the-highest`; the text contains the proof). So the new list gains more than `1/20` against the unbeaten one, but it may gain at most `1/100 + 1/80`. Contradiction.
