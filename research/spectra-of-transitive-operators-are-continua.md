---
rg: 2
id: spectra-of-transitive-operators-are-continua
kind: claim
title: "On c_0, l^p and L^p[0,1] with 1 <= p < infinity the spectra of operators without nontrivial closed invariant subspaces are exactly the nonempty compact connected sets (registered by CoolRmal, Lean proof)"
distinct_from:
  invsub-transitive-operator-on-l2: that is the existence of one such operator on l^2; this describes all spectra, inverses, powers and the norm closure, on more spaces.
  hilbert-space-operator-without-invariant-subsets: that is about one operator with all nonzero orbits dense; this is a list of theorems on operators without nontrivial closed invariant subspaces, one of which contains it.
---
**Source.** *Transitive operators on classical Banach spaces: prescribed spectra, inversion, dense orbits and norm closure*, registered on 7 December 2026 by the account CoolRmal as [PALOMAR-2026-12-07-000002](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000002&version=1). Lean: [`Challenge.lean`](https://github.com/CoolRmal/transitive-operators/blob/370686330be62860af62527c9f4aa1683fb56afe/Challenge.lean). The entry names the counterexample of Claude (Anthropic), <https://hexagonmath.org/2612.00240v1>, among its sources.

**Status.** Reported, with a Lean proof. The README says that the underlying draft of 5 December 2026 is unpublished, was written with ChatGPT and has not been peer reviewed. By the repository's `formalization.yaml` the Lean code was written by AI agents (Claude Code, with help from Codex) towards a goal set by the maintainer. The registry records that its own run accepted the Lean proof, with two proof checkers; the only reviewer it names is an AI model, with the outcome "neutral".

**What we checked** (16 December 2026). We read the whole Lean statement file with its definitions, the README and the registry entry. We did not see the draft, did not run Lean and did not check the proof.

## Statement

All spaces are complex. A bounded operator is *transitive* if its only closed invariant linear subspaces are `{0}` and the whole space. "Classical space" means `c_0`, `ℓ^p` or `L^p[0,1]` with `1 ≤ p < ∞`. "Hilbert space" means separable and infinite-dimensional.

1. **Spectra.** On each classical space a set `K` of complex numbers is the spectrum of a transitive operator if and only if `K` is nonempty, compact and connected.
2. **Inverses.** On each classical space and on Hilbert space there is an invertible transitive operator `T`, with the unit circle as spectrum, whose inverse is not transitive.
3. **Adjoints.** For every nonempty compact connected `K` there is a transitive operator on `c_0` with spectrum `K` whose adjoint on `ℓ^1` is transitive too.
4. **Dense orbits.** On each classical space there is a transitive operator `Q` with spectrum `{0}` such that every nonzero vector has a dense orbit under the powers of `exp(iQ)`.
5. **Limits.** On Hilbert space an operator `A` is a norm limit of transitive operators if and only if `A - z` is a norm limit of nilpotent operators for some number `z`. This is also equivalent to the following: the spectrum and the essential spectrum of `A` are connected, and for every number `w` for which `A - w` is semi-Fredholm its index is zero.
6. **Size.** On every infinite-dimensional Banach space the transitive operators form a nowhere dense set.
7. **Powers.** On Hilbert space there is a transitive operator with spectrum `{0}` whose square is not transitive. More generally, for every set `P` of primes there is an operator `T` with spectrum `{0}` such that, for every polynomial `p`, `p(T)` is transitive if and only if `p` is not constant and is not a polynomial in `z^ℓ` for any `ℓ` in `P`.

Not listed here: for the `T` of point 2 and `|z| ≠ 1` the inverse of `T - z` is transitive exactly when `|z| > 1`; and norm limits of transitive operators satisfy the conditions of point 5 on spectrum, essential spectrum and index on every infinite-dimensional Banach space.

## What it gives us

- Our pages `invsub-transitive-with-any-power-decay` and `invsub-wermer-growth-condition-is-sharp` have examples on `ℓ^2` whose spectrum is one point. By 1 every nonempty compact connected set occurs, and nothing else.
- Having no nontrivial closed invariant subspace does not pass to the inverse or to the square.
- Point 4 for `ℓ^2` contains `hilbert-space-operator-without-invariant-subsets`, registered two days earlier. We do not know how the two proofs are related.
