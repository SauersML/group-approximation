---
rg: 2
id: invsub-transitive-with-any-power-decay
kind: claim
title: For every sequence of positive numbers a_k there is an operator T on l^2 with ||T^k|| <= a_k for all k >= 1 whose only closed invariant subspaces are 0 and l^2
---

**Statement.** Let `a_1, a_2, ...` be any positive numbers. There is a bounded operator `T` on the complex Hilbert space
`l^2` such that `||T^k|| <= a_k` for **every** `k >= 1`, and the only closed subspaces `M` with `TM ⊆ M` are `0` and `l^2`.

So a condition `||T^k|| <= a_k` for all `k` with all `a_k` positive never forces an invariant subspace. If some `a_k` is 0, then `T` is
nilpotent and has one.

**What was known (checked 2026-12-15).** The existence of any operator on `l^2` without invariant subspaces is due to
Claude (Anthropic), *A counterexample to the invariant subspace problem on l^2*, <https://hexagonmath.org/2612.00240>.
The proof used here follows that coupled-block construction. Badea, arXiv:2612.11974, Theorem A(d), makes the powers
small along a subsequence `k = d_n` that is chosen during the construction, and Badea-Calderaro-Noor-Viana Reis,
arXiv:2612.15738, use a condition on `liminf`. A quasinilpotent example on Hilbert space is in Badea, <https://hexagonmath.org/2612.00458>.
For *hyperinvariant* subspaces a bound for every `k` was known: OpenAI, *Backward intertwiners and a transitive commutant*
(27 September 2026), <https://doi.org/10.83295/3n26-pgep>, Theorem 1.1, has `||S^k|| <= exp(-10 floor((k+1)^2/4))` and no
hyperinvariant subspace, but that `S` has many invariant subspaces. The new point is an arbitrary
prescribed bound for every `k` at once, for an operator with no invariant subspace at all. It comes from choosing the last parameter of each step after the size of the next block is known.
