---
rg: 2
id: invsub-contraction-root-n-growth-is-sharp
kind: claim
title: For every w(n) with w(n)/sqrt(n) tending to infinity there is a Hilbert space contraction with spectrum {1} and ||T^(-n)|| <= exp(w(n)) for large n that has no nontrivial closed invariant subspace
---

**Open.** There is no proof and no refutation here.

**Why this is the natural threshold.** Atzmon, Acta Math. 144 (1980), Theorem 1: if `||T^n|| = O(n^k)` as `n → +∞` and
`||T^(-n)|| = O(exp(c n^(1/2)))` for some `c`, then `T` has a nontrivial closed invariant subspace. Every contraction satisfies the first
condition. So `exp(c n^(1/2))` is enough, and the claim says that nothing larger is enough.

**What is known.** Kmita-Lizama, arXiv:2612.20257, construct a contraction with spectrum `{1}` and no invariant subspace. The resolvent of
their example has infinite order, far above this threshold. `invsub-wermer-growth-condition-is-sharp` settles the
analogous question without the contraction condition. Its operators are never similar to contractions: a limit of the
coupled matrix blocks lies in a C*-algebra with a faithful trace, where a power bounded element with spectrum `{1}` is the
identity (arXiv:2612.20257, Section 7.2).

First attempts are in `notes/invsub/contraction-growth-attempts.md`.
