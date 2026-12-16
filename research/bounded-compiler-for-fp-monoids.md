---
rg: 2
id: bounded-compiler-for-fp-monoids
kind: claim
title: From a program for a partial word function f one computes a finite monoid presentation, with an evaluator whose calls to f are bounded by an additive grade, in which coded words multiply by f
distinct_from:
  mutually-encoding-monoid-pairs-exist: that applies this compiler to a self-referential program to build a pair of monoids; this is the compiler, for an arbitrary program index and with conclusions conditional on the behaviour of f up to a length bound.
---

Fix a finite alphabet `Σ` and an acceptable numbering `η ↦ f_η` of the partial computable functions `Σ* -> Σ*`.

**Statement.** From `η` one can compute, without running `f_η`:
- a finite monoid presentation `K_η` on a finite alphabet `X_η` with a zero letter `Ω`;
- an additive grade `γ : X_η* -> N` with `γ(Ω) = 0` and `γ(x) <= 2` for every letter;
- a partial algorithm `N_η : X_η* -> X_η*`;

with letters `α, Q, ω` and `a^R` (`a ∈ Σ`) in `X_η`, pairwise distinct and different from `Ω`, such that the
following hold. For `u ∈ Σ*` write `raw(u) = α Q u^R ω`.

(a) `N_η(ε) = ε`, `N_η(raw(u)) = raw(u)` for all `u`, and `N_η(w) = Ω` if `w` contains `Ω`. These hold with no
hypothesis on `f_η`.

(b) On input `w`, `N_η` calls `f_η` only on words of length at most `γ(w)`. Everything else it does is a terminating
computation.

(c) Let `m >= 0` and suppose

    (H1)_m   f_η(w) is defined and |f_η(w)| <= |w|     whenever |w| <= m,
    (H2)_m   f_η(x f_η(w) y) = f_η(x w y)              whenever |xwy| <= m.

Then:
  - `N_η(w)` is defined whenever `γ(w) <= m`, and `w = N_η(w)` in `K_η` by a derivation all of whose words have grade
    at most `γ(w)`;
  - if `w, w'` differ by one application of a defining relation in a context and `γ(w), γ(w') <= m`, then
    `N_η(w) = N_η(w')`;
  - hence, if `N_η(u) = N_η(v)` (both defined, with `γ(u), γ(v) <= m`) and `γ(xuy), γ(xvy) <= m`, then
    `N_η(xuy) = N_η(xvy)`.

(d) If (H1)_m and (H2)_m hold for all `m`, then `u = v` in `K_η` iff `N_η(u) = N_η(v)`, and
`N_η(raw(u) raw(v)) = raw(f_η(uv))` for all `u, v ∈ Σ*`.

**Source.** OpenAI, *Finite algebraic envelopes and the Boone–Higman conjecture*, 23 September 2026, Lemma 7.1 and
Appendix A
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026)),
read 2026-12-15. Full proof: `bounded-compiler-for-fp-monoids-proof`. Encoding machines by finite semigroup
presentations goes back to Post and Murskii. The new point is the grade bound on the evaluator.

**State of checking (2026-12-15).** The source is an unrefereed preprint, and the mathematics is its authors', not ours. This
write-up was checked by AI referees only. We have not built the authors' Lean proof of their main theorem.
