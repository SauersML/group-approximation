---
rg: 2
id: some-group-has-a-clock-at-bounded-area
kind: claim
title: "In some group an equation w(v^k) = 1 holds for all k other than 0 with a number of relators that does not depend on k, although w(1) is not 1"
refuted_by:
  - no-group-has-a-clock-at-bounded-area
---

**REFUTED** by `no-group-has-a-clock-at-bounded-area`.

**Statement.** There are a free group `F` of finite rank, a finite set `R` of words, an element `v` of `F`, a word `w(x)` in the letters of `F` and one more letter `x`, a number `A`, and a set `K` of integers that contains a nonzero multiple of every `m ≥ 1`, such that
- `w(v^k)` is a product of at most `A` conjugates of elements of `R` and their inverses, for every `k` in `K`, and
- `w(1)` is not 1 in the group `F/<<R>>`.

**Why it was wanted.** Such a group would not be MF: a unitary matrix comes back close to 1 after some number `k` of steps, and at this moment `w(v^k)`, which is close to 1, is also close to `w(1)`. See `non-mf-via-a-clock-that-never-repeats`.
