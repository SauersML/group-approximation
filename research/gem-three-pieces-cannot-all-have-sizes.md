---
rg: 2
id: gem-three-pieces-cannot-all-have-sizes
kind: claim
title: If three interchangeable pieces have random sizes, and two of them glued together are bigger than both and still interchangeable with the third, then the errors are at least 1/13
---
**Statement.** Let `a, b, c, A` be random variables on one probability space with values in one totally ordered set, and let `e >= 0`. Suppose

1. `A > max(a, b)` fails with probability at most `e`;
2. the three events "`a` is larger than `b` and `c`", "`b` is larger than `a` and `c`", "`c` is larger than `a` and `b`" have probabilities that differ by at most `e` from each other;
3. `P(A > c)` and `P(c > A)` differ by at most `e`.

Then `e >= 1/13`.

**Argument** (written by its author, not yet read by anybody else, hence no route). Let `p = P(c > a and c > b)`. The three events in 2 exclude each other, so `3p - 2e <= 1` and `p <= (1 + 2e)/3`. If `c` is not larger than both `a` and `b`, then `max(a, b) >= c`, and outside an event of probability `e` this gives `A > c`. So

    P(A > c) >= 1 - p - e >= (2 - 5e)/3.

By 3, `2 P(A > c) <= P(A > c) + P(c > A) + e <= 1 + e`. Together `2(2 - 5e) <= 3(1 + e)`, that is `e >= 1/13`.

**What it is for.** Think of a group that acts on a Cantor set, with a subgroup `H_J` for every piece `J`, such that `H_J` and `H_K` commute for disjoint `J, K` and `H_J x H_K` lies in `H_(J+K)`. Suppose the group permutes three disjoint pieces in every way, and carries the pair (`a+b`, `c`) to the pair (`a`, `c`). In an exact representation by `d x d` matrices let the size of `J` at a random point be the dimension of the irreducible block of `H_J` there. A block of `H_(a+b)` contains the tensor product of a block of `H_a` and one of `H_b`. So if no block has dimension `1`, all three conditions hold with `e = 0`, a contradiction.

- The only property of finite matrices in this argument is that any two sizes can be compared.
- The bound for `e` is a constant. No scale is chosen, nothing is added up along a chain, and sizes may be as large as they like. In the drift of `gem-no-ranking-of-lists-can-replace-the-game` all sizes agree and grow by one step except on a small share. There conditions 1 and 2 hold up to small errors, and condition 3 is the one that fails.

**What it does not give.** It is a tool and proves no new case. The picture above, with groups `H_J` and moves between them, also occurs inside sofic groups, see the first two attempts. So the picture
alone never shows that a group is not sofic.

## Attempts
- **Amenable `H_J`.** Fails. Let `K` be a finitely generated amenable group, not trivial, that contains `K x K`; Grigorchuk's group has such a subgroup of finite index. Start with `K_12 x K_3`, where
  `K_12` contains `K_1 x K_2`, and add letters that permute `K_1, K_2, K_3` and one that carries `K_12 x K_3` onto `K_1 x K_3`. These are HNN extensions of an amenable group over amenable subgroups, so the
  result is sofic, with the whole picture inside. By the statement above, no choice of sizes for its good imitations can satisfy 1, 2 and 3 with `e < 1/13`.
- **`H_J` = Thompson's group `V` on the piece `J`.** Fails in the same way, since `V` is sofic by a preprint, see `thompson-v-is-sofic`.
- **Imitations with errors on average.** The exact step that is missing: a size at a point that changes only on a small share of the space when the generators of `H_J` are changed on a small share. The dimension of an irreducible block does not have this property in general, since a small change can join blocks or split them. What might revive it: a group in which matrices that almost commute with the generators of `H_J` are near matrices that commute with them (we have no proof that this is enough for
  errors on average), or another definition of size that is stable by itself.
- **Counting without comparing.** The plain count "a block of `H_(a+b)` is at least as large as the product of two blocks" is not enough with errors on average. If the size is `2^(2^i)` on a share `1/n` of the points for `i = 1, ..., n`, then squaring all sizes changes their distribution only on a share `1/n`.
