---
rg: 2
id: countable-groups-embed-in-type-fp-n-groups-citation
kind: route
title: "Import Theorem A of Bartholdi and Mikhailov (Lean proof recorded by the Palomar registry, not run by us)"
target: countable-groups-embed-in-type-fp-n-groups
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `TheoremA.palomarStatement` in `Challenge.lean` and `Solution.lean`, github.com/laurentbartholdi/theorem-a-fp-groups at commit `8970db6b7cc8ec2567dae486e48f34cf9226fe58`, registered as PALOMAR-2026-09-30-000032, version 1. It formalizes Theorem A of arXiv:2609.37562.

**From the Lean statement to the claim.** The statement file imports only Mathlib and defines `IsFP n G`: there are free left `ℤ[G]`-modules of finite ranks `c 0, c 1, ...` with maps between them and a surjective map `ε` from the first one to `ℤ`, compatible with the trivial action, such that the sequence is exact at `ℤ` and in degrees below `n`. This is type `FP_n`: the kernel in degree `n - 1` is the image of a free module of finite rank in degree `n`. The theorem says that for `n ≥ 2` and every countable `G` there are a group `E` with `IsFP n E` and an injective homomorphism from `G` to `E`. This is the claim.
