---
rg: 2
id: finite-latin-squares-of-2v-break-almost-all-brackets
kind: claim
title: For each d > 0 Brin's group 2V has a finite piece F such that in every finite Latin square with unit that contains its table some a, b in F break (ab)c = a(bc) for more than the share 1 - d of all c
distinct_from:
  imitation-by-matrices-is-perfect-or-guessing: that is the dichotomy for unitary matrices, from which this follows; this is the statement for finite tables, where only one rule of a group is given up.
  bracket-rule-costs-only-at-two-neighbouring-letters: that says for all groups at which places the bracket rule has a price; this gives the price for one group.
---
**Setting** (as in `bracket-rule-costs-only-at-two-neighbouring-letters`). A *Latin square with unit* is a finite set `Q` with a product `*` such that each row and column of the table contains every element once, and with an element `1` such that `1*x = x = x*1`. It *contains the table* of a finite subset `F` of a group, with `1` in `F`, if `F` is a subset of `Q` with the same `1`, and `a*b = ab` whenever `a, b, ab` are in `F`.

For a group `G` let the *bracket price* `b(G)` be the smallest number `b` such that for every `F` and every `e > 0` some Latin square with unit contains the table of `F`, and for all `a, b'` in `F` with `ab'` in `F` the rule `(a*b')*c = a*(b'*c)` fails for at most `(b + e)|Q|` elements `c`. So `0 <= b(G) <= 1`, the price of a subgroup is at most that of the group, and `b(G) = 0` exactly for the sofic groups.

## Statement

1. If a countable group `G` contains a copy of `G x G` and is not hyperlinear, then `b(G) = 1`.
2. `b(2V) = 1` for Brin's group `2V`. In words: for every `d > 0` there is a finite subset `F` of `2V` such that in every finite Latin square with unit that contains the table of `F` there are `a, b` in `F`, with `ab` in `F`, for which `(a*b)*c = a*(b*c)` is false for more than `(1 - d)|Q|` elements `c`.
3. For the same `F` and every `e > 0` there is a Latin square with unit that contains the table of `F` in which the share of all triples that break the bracket rule is at most `e`, and also the share of the pairs `(b,c)` for each fixed `a` in `F`, and of the elements `b` for each fixed `a, c` in `F`.

## In plain words

Every finite piece of `2V` has a finite table in which everything is right except brackets. One can even have 99.99% of all brackets right. But if the piece is large enough, some pair `a, b` in it pays for this: 99.99% of the brackets `(ab)c = a(bc)` with these two letters are wrong. There is no compromise.

## What is not claimed

- Nothing is said about the size of `F`. For groups that are not sofic, `b(G)` is computed only if they contain a group as in statement 1. In particular nothing is said about a group that contains its own square and is hyperlinear, but not sofic.
- Whether a number strictly between 0 and 1 occurs for some group is not discussed here.

Route: `finite-latin-squares-of-2v-break-almost-all-brackets-proof`.
