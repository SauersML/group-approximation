---
rg: 2
id: finite-latin-squares-of-2v-break-almost-all-brackets-proof
kind: route
title: The rows of a Latin square are permutation matrices with trace distance zero, so a price below 1 would be an imitation better than guessing
target: finite-latin-squares-of-2v-break-almost-all-brackets
requires:
  - imitation-by-matrices-is-perfect-or-guessing
  - bracket-rule-costs-only-at-two-neighbouring-letters
  - brin-2v-trivial-maps-to-matrix-ideal-quotients
---
**The remarks in the setting.** If `H` is a subgroup of `G`, the table of a finite subset of `H` is the table of a finite subset of `G`, so `b(H) <= b(G)`. If `b(G) = 0`, then `G` is sofic, and if `G` is sofic, then `b(G) = 0`, both by Part 2 of `bracket-rule-costs-only-at-two-neighbouring-letters`; the squares there have a unit. That some Latin square with unit contains the table of `F` at all is Part 1 there. The infimum is attained since the condition is asked for every `e > 0`.

**Part 1.** Suppose that `b = b(G) < 1`. Let `S` be a finite subset of `G` that contains 1, and `e > 0`. Take a Latin square `Q` with unit for `S` and `e`. For `x` in `S` let `u_x` be the permutation matrix of `L_x: y -> x*y`. Then

- `u_1 = 1`, since `1` is a unit of `Q`;
- for permutation matrices `||u - v||_2^2` is twice the share of the points at which the permutations differ. For `y, z, yz` in `S` the permutations `L_y L_z` and `L_(yz)` differ exactly at the `c` with `y*(z*c) != (y*z)*c`. So `||u_y u_z - u_(yz)||_2 <= (2(b + e))^(1/2)`;
- for different `y, z` in `S` the permutations `L_y` and `L_z` agree at no point, since every column of the table contains each element once. So `tr(u_y* u_z) = 0`.

As `e` is arbitrary, `G` is imitated with errors `(D, 0)` in the sense of `imitation-by-matrices-is-perfect-or-guessing`, where `D = (2b)^(1/2)`. As `G` contains `G x G`, it contains all powers `G^n`, up to isomorphism (if `G^n` embeds in `G`, then `G^(n+1) = G^n x G` embeds in `G x G`, so in `G`). So all `G^n` are imitated with errors `(D, 0)`, by restriction. And `0 + D^2/2 = b < 1`. By part 1 of that claim `G` is hyperlinear, against the assumption. So `b(G) = 1`.

**Part 2.** `2V` contains `2V x 2V` (let the two factors act on the two halves of the square) and is not hyperlinear, by `brin-2v-trivial-maps-to-matrix-ideal-quotients`. So `b(2V) = 1`. If for some `d > 0` there were no `F` as in the statement, then for every `F` some Latin square with unit would contain its table with a share of failures of at most `1 - d` for all pairs, and `b(2V) <= 1 - d`.

**Part 3.** This is Part 1 of `bracket-rule-costs-only-at-two-neighbouring-letters`, for the places `...`, `F..` and `F.F`. QED
