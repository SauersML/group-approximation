---
rg: 2
id: no-group-has-a-clock-at-bounded-area
kind: claim
title: "If the words w(v^k), with k running through a nonzero multiple of every number, are products of boundedly many conjugates of relators, then so is w(1)"
---

**ESTABLISHED.** Proof: `no-group-has-a-clock-at-bounded-area-proof`.

**Theorem.** Let `F` be a free group of finite rank, `R` a finite set of words in `F`, `v` an element of `F`, and `w(x)` a word in the letters of `F` and one more letter `x`. Let `A ≥ 0`, and let `K` be a set of integers that contains a nonzero multiple of every `m ≥ 1`, for example all positive integers, or all factorials. Suppose that for every `k` in `K` the element `w(v^k)` is a product in `F` of at most `A` conjugates of elements of `R` and their inverses. Then `w(1)` is also a product of at most `A` such conjugates. In particular `w(1) = 1` in the group `F/<<R>>`.

**What it is for.** A unitary matrix comes back close to 1 after finitely many steps. So a group in which `w(v^k) = 1` for all `k ≥ 1` at one bounded price, but `w(1) ≠ 1`, would not be MF. The theorem says that no group does this when the price is a number of relators: `non-mf-via-a-clock-that-never-repeats`.

**A second reading.** In the profinite topology of `F` the elements `w(v^(j!))` converge to `w(1)`. Glebsky and Rivera (arXiv:0709.0026) showed that all groups are weakly sofic exactly when, in every free group of finite rank, the profinite closure of every product of finitely many conjugacy classes lies in the normal subgroup that these classes generate. By the theorem, sequences of the form `w(v^(j!))` never give a counterexample.

**Near it.** `power-return-certificates-have-linear-area` treats the words `a w a^-1 w^-m`, where `a` may change with `m`. Neither statement contains the other.

**Credit and prior work.**
- The method is known. Changing the lengths of periodic pieces along a system of linear equations is Bulitko's lemma of 1970. What the proof adds is a short argument with divisibility that reaches the exponent 0.
- We have not found the statement itself. We looked at three papers through a page reader (Touikan, arXiv:0912.0924; Dahmani and Guirardel, arXiv:0901.1830, section 4; Glebsky and Rivera, arXiv:0709.0026) and did a few web searches.
- Not read, because we could not open them: Bulitko's own paper, and T. Coulbois and A. Khelif, Equations in free groups are not finitely approximable, Proc. Amer. Math. Soc. 127 (1999), 963-965. Judging by its title, the second one may be close.
- So we do not claim that the theorem is new. It may well be known to people who work on equations in free groups.

**Status.** The proof is by an AI agent, and a second AI agent has read every step and found it correct. No human expert has read it.
