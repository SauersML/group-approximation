---
rg: 2
id: spectra-of-transitive-operators-are-continua-citation
kind: route
title: "Import the theorems on transitive operators registered by CoolRmal (Lean proof recorded by the Palomar registry, not run by us)"
target: spectra-of-transitive-operators-are-continua
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Challenge.lean` and `Solution.lean`, github.com/CoolRmal/transitive-operators at commit `370686330be62860af62527c9f4aa1683fb56afe`, namespace `TransitiveOperators`, registered as PALOMAR-2026-12-07-000002, version 1. By the README the proofs use only `propext`, `Quot.sound` and `Classical.choice`.

**From the Lean statements to the claim.** The statement file imports only Mathlib. `IsTransitive T` says that every closed linear subspace that `T` maps into itself is `{0}` or everything.

| Point | Lean theorems |
|---|---|
| 1 | `spectra_c0`, `spectra_seqLp`, `spectra_funLp` |
| 2 | `nontransitiveInverse_c0`, `nontransitiveInverse_seqLp`, `nontransitiveInverse_funLp`, `nontransitiveInverse_hilbert` |
| 3 | `c0_and_adjoint_transitive` |
| 4 | `hypercyclicExponential_c0`, `hypercyclicExponential_seqLp`, `hypercyclicExponential_funLp` |
| 5 | `closure_transitive_hilbert_tfae` |
| 6 | `transitive_nowhereDense` |
| 7 | `square_not_transitive`, `prescribed_prime_divisors` |

`IsConnected` in Mathlib includes that the set is not empty. For 5, the theorem is stated for a given transitive operator with spectrum `{0}`; that one exists is part of `closure_transitive_hilbert_eq`.
