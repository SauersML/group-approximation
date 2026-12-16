---
rg: 2
id: flexible-and-strict-permutation-stability-differ-proof
kind: route
title: Combine flexible stability of higher rank arithmetic groups with the failure of strict stability and testability for infinite residually finite Kazhdan groups
target: flexible-and-strict-permutation-stability-differ
requires: [thom-sl-and-sp-over-z-flexibly-p-stable]
---
Let `G` be `SL(d,Z)` with `d >= 6` or `Sp(2g,Z)` with `g >= 5`. Then `G` is finitely presented, infinite and
residually finite, and it has property (T) (Kazhdan).

1. *Flexibly stable.* This is `thom-sl-and-sp-over-z-flexibly-p-stable`.
2. *Flexibly testable.* Let `E` be a finite set of defining relators of `G`. The "sample and substitute"
   algorithm with `k` samples checks `k` random relators at random points. Suppose that for some `eps` no `k` works.
   Then for every `k` there is an input `G_k` at flexible distance at least `eps` from all solutions that is accepted
   with probability more than 0.01. So a random relator fails at a random point with probability less than
   `log(100)/k`. Hence the `G_k` give an asymptotic action of `G`. By step 1 its flexible distance to actions tends to
   0, a contradiction. So `E` is flexibly testable (arXiv:2011.05234v4, Definitions 2.5 and 2.6).
3. *Not permutation stable.* An infinite sofic group with property (T) is not permutation stable: O. Becker and
   A. Lubotzky, *Group stability and Property (T)*, J. Funct. Anal. 278 (2020), 108298. Residually finite groups
   are sofic.
4. *Not testable.* If the group of `E` has property (tau) and infinitely many finite quotients, then `E` is not
   testable: Becker--Lubotzky--Mosheiff, arXiv:2011.05234v4, Theorem 2'. See also the same authors, *Testability in
   group theory*, Israel J. Math. 256 (2023), 61--90, Theorem 1.15(1), which says "not BS-rigid"; for finite `E` this
   means not testable, by Theorem 1.8 there. QED

*Why there is no contradiction.* Remove one point from a large finite transitive `G`-set. The result is almost an
action. It becomes an action after one point is added, but property (T) prevents a correction on the same set.
