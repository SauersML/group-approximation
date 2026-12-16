---
rg: 2
id: rooms-force-exponentially-large-imitations-proof
kind: route
title: Halve the largest share of a quiet list that lies in one direction, at a cost of eps^2 per step, until the d^2 directions are used up
target: rooms-force-exponentially-large-imitations
requires: []
---
The complete proof is `notes/short-proof/size.tex` (sha256 `52f5657daf173c49725d68a004145b634386e4f1eb5803fe2b207612cebf6f9c`). Its steps:

1. **Lists.** A list `X = (x_i)` of `d x d` matrices is bounded if `sum x_i x_i^*` and `sum x_i^* x_i` are at most 1. On bounded lists, two products that are the same element of `G` act by conjugation in the same way up to a constant times `eps`, whatever `d` and the length of the list are. The energy `E(X)` measures how much the elements of `S` move `X`.
2. **Copies are cheap (Lemma 2).** For each room `i`, a high power `Lambda_i` of an average over moves in the other rooms makes `X` quiet for room `i`. By Pythagoras the squared energies in all rooms together are at most `|S|(l^2 + 1) E(X)^2` plus a constant times `eps^2`. So with `n >= 4|S|(l^2 + 1)` rooms some room `i` has at most half the energy. The squared length drops by at most a constant times `(E(X) + eps)^2`.
3. **The step.** In another room `k`, take the part of `Lambda_i X` that is fixed by `z_k`, and the part of `Lambda_i X x_k` that changes sign; mix them equally and carry room `i` back to `A` with `r_i^-1`. The two parts are perpendicular, so the largest share `a(X)` of the list in one direction is at least halved. The energy obeys `E' <= E/2 + L eps`, so it stays below `2 L eps` for ever. The squared length drops by at most `L eps^2`.
4. **The count.** Start with the list `(1)`. After `m` steps, `1 - L m eps^2 <= |X_m|^2 <= d^2 a(X_m) <= d^2 2^-m`. With the first `m` such that `2^m >= 2 d^2` this gives `L m eps^2 >= 1/2`, and `m <= 3 (1 + log d)`.
