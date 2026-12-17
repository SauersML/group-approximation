---
rg: 2
id: invsub-annihilated-but-transitive
kind: claim
title: On l^2 there are operators with one-point spectrum, subexponential growth of all powers and a nonzero annihilating analytic function that have no nontrivial closed invariant subspace
---

**Statement.** Let `f(z) = Σ_{n>=0} c_n z^n` be a nonzero function on the unit disc with `c_n = O(n^(-k))` for every `k`, and with
`f^(k)(1) = 0` for every `k >= 0` (so also `f(1) = 0`). For example `f(z) = exp(-(1-z)^(-1/2))`. There is an invertible operator `V`
on `l^2` such that

- the spectrum of `V` is `{1}`, and `||V^n|| = O(exp(|n|^α))` as `|n| → ∞` for every `α > 0`;
- `Σ_n |c_n| ||V^n|| < ∞` and `f(V) = Σ_n c_n V^n = 0`;
- the only closed invariant subspaces of `V` are `0` and `l^2`.

**The question behind it.** A. Atzmon, *Operators which are annihilated by analytic functions and invariant subspaces*, Acta
Math. 144 (1980), 27-63, <https://doi.org/10.1007/BF02392120>, Section 4, studies invertible operators on a Banach space with
`||T^n|| = O(exp(c|n|^α))`, `n → ±∞`, for some `0 < α < 1`. He writes (p. 44): "The existence of nontrivial invariant subspace in
the case where σ(T) consists of a single point remains open." For `α < 1/2` he finds a nonzero analytic function that
annihilates `T`, and says (p. 45) that he is not able to deduce invariant subspaces from it. The claim shows that on `l^2` the
answer is negative for all `α` at once, and that such an annihilating function does not help.

**Credit and limits.**
- For *hyperinvariant* subspaces a negative answer was already implicit in OpenAI, *Backward intertwiners and a
  transitive commutant* (27 September 2026), <https://doi.org/10.83295/3n26-pgep>, Theorem 1.1: there
  `||S^n|| <= exp(-10 floor((n+1)^2/4))`, so `1+S` lies in all of Atzmon's classes. That `S` has many invariant subspaces.
- C. J. Read (J. London Math. Soc. 56 (1997), 595-606) has quasinilpotent operators without invariant subspaces on
  non-reflexive Banach spaces. We did not see that paper. V. Troitsky (arXiv:math/9805124) copies the definition of its
  operator on `l^1`. By that definition the norms of the powers are too large for Atzmon's classes, as soon as the gaps
  `a_n - v_(n-1)` in it outgrow every power of `n`. So that operator does not settle the question. Read's exact growth
  conditions and Read's examples on other spaces were not seen.
- **Second reading.** A second AI agent followed every step on 17 December 2026 and found no gap: `research-reviews/invsub-annihilated-but-transitive-second-reading.md`. No human expert has read it.
- Searches on 2026-12-15 and 17 December 2026 found no earlier answer for invariant subspaces on `l^2`. This is not proof that there is none.
