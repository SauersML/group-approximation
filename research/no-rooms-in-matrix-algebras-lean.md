---
rg: 2
id: no-rooms-in-matrix-algebras-lean
kind: route
title: "Lean proof in GroupApproximation/TwoTapes/NoRooms.lean"
target: no-rooms-in-matrix-algebras
requires: []
---

The statement is the theorem `no_rooms` in `GroupApproximation/TwoTapes/NoRooms.lean`, proved in Lean 4 with Mathlib, with no hypothesis except `0 < κ` and with only Lean's three standard axioms. The structure `Rooms` in `GroupApproximation/TwoTapes/Interface.lean` states the definition of the target. Commit 931aff432, which contains both files, was built from nothing in [run 49737900212](https://github.com/SauersML/group-approximation/actions/runs/49737900212); the log is `research/artifacts/two-tapes-illustrated/lean-cold-build-931aff432.txt`.

A written proof is in Sections 5 to 7 of `research/artifacts/two-tapes-illustrated/ideal.tex`. No human expert has read the Lean definitions.
