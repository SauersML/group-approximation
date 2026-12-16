---
rg: 2
id: free-metabelian-group-is-a-limit-of-thompson-f
kind: claim
title: The free metabelian group of rank 2 is a limit of two-generator markings of Thompson's group F
distinct_from:
  thompson-f-is-k-free-like: that finds generating sets along which F looks more and more like a free group, with a uniform Cheeger constant; this finds generating pairs along which F looks more and more like an amenable group.
---

**ESTABLISHED (2026-12-15)** by `free-metabelian-limit-of-thompson-f-proof`.

There are generating pairs `(U_n, V_n)` of Thompson's group `F` such that the marked groups `(F; U_n, V_n)` converge to the free
metabelian group `F_2 / F_2''` with its standard generators. In words: a fixed word `w(x, y)` satisfies `w(U_n, V_n) = 1` for all large
`n` if `w` lies in the second derived subgroup of the free group `F_2 = <x, y>`, and `w(U_n, V_n) != 1` for all large `n` otherwise.

The pairs are explicit. Let `a(t) = t + 1` and `b(t) = t + 1` for `t <= -1`, `2t + 2` for `-1 <= t <= 0`, `t + 2` for `t >= 0`. These
generate `F`, as a group of homeomorphisms of the line. Put `(U_0, V_0) = (a, b)` and

```text
U_{n+1} = U_n V_n U_n,     V_{n+1} = V_n U_n.
```

All these pairs have the same commutator `[a, b]`.

**Consequence.** `thompson-f-is-not-uniformly-nonamenable`.

**Known before.** Free groups are limits of `F`: Brin for rank 2 (arXiv:0904.2626), Akhmedov, Stein and Taback for rank at least 3
(arXiv:0908.1268). Searches on 2026-12-15 (web, and the texts of these two papers and of Ivanov and Zarzycki, arXiv:2509.20035v2) found no
mention of a metabelian or amenable limit of `F`. The closest earlier result is Example 2.26 of Bartholdi and Erschler, *Ordering the space of finitely generated groups*, arXiv:1301.4669: the group `Z wr Z` has generating
pairs that converge to `F_2/F_2''`, for the same reason, that the conjugates of the commutator get different supports. As `Z wr Z` embeds in `F`, it was already easy that `F_2/F_2''` is a limit of two-generator *subgroups* of `F`. New here is that the pairs generate `F`.
