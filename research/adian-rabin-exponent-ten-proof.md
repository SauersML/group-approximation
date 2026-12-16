---
rg: 2
id: adian-rabin-exponent-ten-proof
kind: route
title: "A linear-time machine for the free or free abelian group of rank two, embedded effectively, then one word killed"
target: adian-rabin-exponent-ten
requires:
  - bors-embedding-is-effective-in-the-machine
  - killing-one-word-collapses-a-rel-hyperbolic-overgroup
---

Let `G_e` be the free group on `a, b` if the `e`-th Turing machine does not halt on input `0`, and `Z^2` with the same
generators if it halts. The following machine `M_e` accepts exactly the words that are trivial in `G_e`. (The empty word is
accepted at once. It plays no role for the time function, where only `n ≥ 1` matters.) It reads the word once. On one tape it
keeps the freely reduced form of what it has read, as a stack. On two more tapes it keeps the exponent sums of `a` and `b`,
as positions of the heads relative to a marked cell. If at the end the stack is empty, it accepts. If not, and both exponent
sums are `0`, it simulates the `e`-th machine on input `0` on further tapes, and accepts if this halts. Otherwise it rejects.

If the `e`-th machine halts, a word is trivial in `Z^2` if and only if both sums are `0`, so `M_e` is right. If it does not
halt, `M_e` accepts exactly the freely trivial words. The time for accepted words is at most `T_e(n) = C_e n` for `n ≥ 1`,
because the simulation takes a constant time when it ends. The function `T_e(n)^4` satisfies `f(a) + f(b) ≤ f(a + b)`.

By `bors-embedding-is-effective-in-the-machine` there is a finite presentation of a group `H_e`, computable from `e`, that
contains `G_e` with known words for `a` and `b`, and whose Dehn function is equivalent to `n^2 T_e(n^2)^4 = C_e^4 n^10`. So
`H_e` lies in `𝒬_d` for every `d ≥ 10`, and `[a, b] = 1` in `H_e` if and only if the `e`-th machine halts. So the uniform
word problem is not solvable on `𝒬_d`. By Part 2 of `killing-one-word-collapses-a-rel-hyperbolic-overgroup` no Markov
property of `𝒬_d` is solvable on `𝒬_d`, and being trivial is one of them.
