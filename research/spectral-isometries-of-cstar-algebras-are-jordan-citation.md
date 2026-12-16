---
rg: 2
id: spectral-isometries-of-cstar-algebras-are-jordan-citation
kind: route
title: "Import the theorem of Colbrook and Stepaniants on spectral isometries (Lean proof recorded by the Palomar registry, not run by us)"
target: spectral-isometries-of-cstar-algebras-are-jordan
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Challenge.lean` and `Solution.lean`, github.com/MColbrook/Proof-of-the-spectral-isometry-conjecture-for-C-star-algebras at commit `e08ba6700e58aff2ba00565b83ee24b71b226ed8`, namespace `SpectralIsometry`, registered as PALOMAR-2026-10-28-000031, version 1.

**From the Lean statements to the claim.** The statement file imports only Mathlib, where `CStarAlgebra` means a complex C*-algebra with unit. `PreservesRadius T` says that `T a` and `a` have the same spectral radius for every `a`. `IsJordanIsomorphism T` says that `T` is bijective and that `T (a ^ 2) = (T a) ^ 2`. `main_result` is point 1, `normalization` is point 2, `entire_group` is point 3.
