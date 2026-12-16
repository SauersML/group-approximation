---
rg: 2
id: hilbert-space-operator-without-invariant-subsets
kind: claim
title: "Some bounded operator on the Hilbert space l^2 moves every nonzero vector along a dense orbit, so it has no nontrivial closed invariant subset (Viana Reis, Lean proof registered)"
distinct_from:
  invsub-transitive-operator-on-l2: that is about closed invariant linear subspaces; this excludes closed invariant subsets of every shape, which is more.
---
**Source.** Lua Viana Reis: *A bounded operator on ℓ² with no non-trivial closed invariant subset*, registered on 5 December 2026 as [PALOMAR-2026-12-05-000022](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000022&version=1). Lean: [`lean/Challenge.lean`](https://github.com/lua-vr/invariant-subsets/blob/878d080521badc354244d03cf5a2959fcb11b9ae/lean/Challenge.lean). By its README the proof builds on the operator of `invsub-transitive-operator-on-l2` (Claude (Anthropic), <https://hexagonmath.org/2612.00240v1>) and on constructions of S. Grivaux and M. Roginskaya after C. Read (arXiv:1301.6143).

**Status.** Reported, with a Lean proof. A joint paper with a complete proof of more followed on 11 December 2026, see below; we saw no refereed version. The repository's `formalization.yaml` says that Claude agents wrote the Lean proof, that the author chose the target and directed the work, and that the author is reviewing the informal proof with other researchers. The README says that work on the presentation goes on and that "the proof may still change". The registry records that its own run accepted the Lean proof, with two proof checkers; the only reviewer it names is an AI model, with the outcome "neutral".

**What we checked** (16 December 2026). We read the Lean statement with its definitions, the file that connects it to the proof, the README and the registry entry. We did not run Lean and did not check the proof.

## Statement

Let `ℓ^2` be the Hilbert space of square-summable sequences of complex numbers.

1. There is a bounded linear operator `T` on `ℓ^2` such that for every `x ≠ 0` the orbit `{x, T x, T^2 x, ...}` is dense in `ℓ^2`.
2. There is a bounded linear operator `T` on `ℓ^2` whose only closed subsets `C` with `T(C) ⊆ C` are the empty set, `{0}` and `ℓ^2`.

For one operator the two properties say the same: the closure of an orbit is a closed invariant subset, and a closed invariant subset that contains `x` contains the closure of the orbit of `x`.

## What it gives us

- A paper with a complete proof of more, also for the adjoint and with norm close to 1, was posted on 11 December 2026: `operator-with-every-nonzero-vector-hypercyclic`.
- It is stronger than `invsub-transitive-operator-on-l2`, since a closed invariant subspace is a closed invariant subset. It is not an independent confirmation of that theorem, because it builds on the same proof.
- In the language of dynamics: a continuous linear map of `ℓ^2` that acts minimally outside the origin. Every orbit there is dense.
- Two days later a second Lean proof of such an operator on `ℓ^2` was registered, together with much more, see point 4 of `spectra-of-transitive-operators-are-continua`.
