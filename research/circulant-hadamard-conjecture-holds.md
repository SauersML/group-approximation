---
rg: 2
id: circulant-hadamard-conjecture-holds
kind: claim
title: "A real circulant Hadamard matrix has order 1 or 4 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The circulant Hadamard conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-circulant-Hadamard-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** Let `n >= 1`. There are signs `h_0, ..., h_{n-1}` in `{1, -1}` with `sum_j h_j h_{j+t} = 0` for all `t ≠ 0` modulo `n` if and only if `n` is 1 or 4. A Barker sequence of length `n` is a sequence of signs `a_0, ..., a_{n-1}` such that
`|sum_{0 <= j < n-t} a_j a_{j+t}| <= 1` for `1 <= t < n` (these sums are not cyclic). As a consequence, Barker sequences of length `n > 1` exist exactly for `n = 2, 3, 4, 5, 7, 11, 13`.

**The question it answers.** A conjecture usually attributed to Ryser, and the Barker sequence conjecture. Turyn and Storer had done odd lengths of Barker sequences. The paper names five earlier works that claim complete proofs of the conjecture; it does not discuss whether they are right, and we did not look.

**What it gives us.** A statement about integral group rings of finite cyclic groups: let `x*` be `x` with each group element replaced by its inverse; then `x x* = n` has a solution `x` in `Z[Z/n]` with all coefficients `1` or `-1` only for `n = 1` and `n = 4`.
For other finite groups this fails: in the group ring of `(Z/2)^{2m}` such elements with `x x* = 4^m` exist for every `m` (bent functions). So the cyclic group is essential.
