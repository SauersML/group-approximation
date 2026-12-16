---
rg: 2
id: barratt-conjecture-is-false
kind: claim
title: "For every prime p some double suspension whose identity map has order p^r has homotopy groups with elements of order greater than p^(r+1) (Huang, Wu and Yang, and Ionin, Kuzminskiy, Mikhailov and Semidetnov, for p = 2; Huang, Li, Wu and Yang)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Vasily Ionin, Artem Kuzminskiy, Roman Mikhailov and Artem Semidetnov, [*A counterexample to Barratt's conjecture*](https://arxiv.org/abs/2612.20276), arXiv 2612.20276v1, 12 December 2026, the theorem of the introduction; Ruizhi Huang, Jie Wu and Juxin Yang, [*Counterexamples to the Barratt conjecture at the prime two*](https://arxiv.org/abs/2612.20061), arXiv 2612.20061v1, 12 December 2026, Theorem 1.3; Ruizhi Huang, Pengcheng Li, Jie Wu and Juxin Yang, [*Counterexamples to the Barratt conjecture at every prime*](https://arxiv.org/abs/2612.22515), arXiv 2612.22515v1, 14 December 2026, Theorem 1.1.

**Statement.** Write `P^k(m)` for the space obtained from the sphere `S^(k-1)` by attaching a `k`-cell along a map of degree `m`, and let `X` be a double suspension.
1. (First paper.) For `X = P^21(4) ∧ HP^2` the identity map has order 4, and `π_102(X)` has exponent 16.
2. (Second paper.) For every `r ≥ 2` the identity map of `X = P^9(2^r) ∧ HP^2` has order `2^r`, and `π_54(X)` has exponent `2^(r+2)`.
3. (Third paper.) Let `p` be a prime and `r ≥ 16` for `p = 2`, `r ≥ 11` for `p = 3`, `r ≥ 9` for `p = 5`, `r ≥ 8` for `p ≥ 7`. There is a double suspension `X` with four cells whose identity map has order `p^r`, such that for every `a ≥ 1` infinitely many homotopy groups of `X` contain an element of order `p^a`.

**The question it answers.** Barratt's conjecture: if the identity map of a double suspension `X` of a connected space has order `p^r`, then `p^(r+1)` annihilates all homotopy groups of `X`. The first two papers have the same date. The proof of part 3 uses the theorem of the same authors on Moore's conjecture ([arXiv:2612.21217](https://arxiv.org/abs/2612.21217)), so part 3 depends on that preprint as well.

**What it gives us.** No page here uses it yet. Related: `moore-conjecture-on-homotopy-exponents-is-false`.
