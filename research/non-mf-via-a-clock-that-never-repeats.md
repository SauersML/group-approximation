---
rg: 2
id: non-mf-via-a-clock-that-never-repeats
kind: route
title: "Dead. A matrix must come back close to 1 after finitely many steps, so let a group run a clock that never comes back, at a price that does not grow"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-group-has-a-clock-at-bounded-area
---

**This road is closed**, in the form where the price is a number of relators. The obstacle is a theorem: `no-group-has-a-clock-at-bounded-area`.

**The idea.** Find a group with an element `v` and a word `w(x)` such that `w(v^k) = 1` for all `k ≥ 1`, at one bounded price for all `k`, while `c = w(1)` is not 1.

**How far it got.** Such a group is not MF. *Proof.* Let all `w(v^k)` with `k ≥ 1` be products of at most `A` conjugates of relators and their inverses. Take unitary `n × n` matrices for the letters, with all relators at distance at most `ε` from 1, and let `V` be the value of `v`. For every `h > 0` there is `k ≥ 1` with `||V^k - 1|| < h`, because `U(n)` is compact. The value of `w(v^k)` is at distance at most `A ε` from 1. It is at distance at most `h (|e_1| + ... + |e_m|)` from the value of `c`, where the `e_i` are the exponents of `x` in `w`. With `h → 0` we get `||c - 1|| ≤ A ε`. So `c` goes to 1 in all models. QED

The size of the matrices is used honestly: in the von Neumann algebra of an infinite group, an element of infinite order never comes back close to 1 in norm. Property (T) is not used.

**Where it dies.** If the `w(v^k)` have bounded area, then `w(1)` has the same bound, so `c = 1`.

**A test.** In the lamplighter group with a finite nonabelian group `L` of lamps, let `t` be the shift, `a` and `b` two lamps at the place 0 that do not commute, and `w(x) = [x a x^-1, b]`. Then `w(t^k) = 1` for all `k ≠ 0` and `w(1) ≠ 1`. This group is amenable, so it is MF, and the areas of the `w(t^k)` are unbounded for every finite set of relators.

**What is not closed.**
- *A bounded price that comes from an inequality of norms and not from a number of relators.* Two sources of such inequalities are known, a spectral gap and many cheap copies, and both belong to proofs that we have already.
- *Words `w(v^k, a_k)` with a second element that changes with `k` in an arbitrary way*, where `w(1, a)` is always a conjugate of `c`. The proof of the theorem breaks there, because `a_k` can be long. An example would also give a group that is not weakly sofic, and whether there is one is an open question.
