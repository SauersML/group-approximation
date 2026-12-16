---
rg: 2
id: sln-double-is-mf-in-no-finite-schatten-class-via-fold
kind: route
title: Residual finiteness of the base gives MF, compression of a parabolic lattice kills the fold kernel at finite exponent
target: sln-double-is-mf-in-no-finite-schatten-class
requires:
  - symmetric-double-weak-mf
  - compressed-doubles-are-schatten-invisible
---

`SL_n(Z[1/p])` is a finitely generated linear group, so it is residually finite by Malcev's theorem, and `D` is MF by
`symmetric-double-weak-mf`. It is finitely presented as an S-arithmetic group (Borel--Serre), and `SL_n(Z)` is finitely
generated. So `D` is finitely presented.

The Example of `compressed-doubles-are-schatten-invisible` applies to `G = SL_n(Z[1/p])` and `Lambda = SL_n(Z)`. The index is
infinite, so the fold kernel is free of infinite rank, and `D` has a nontrivial `S_q`-invisible element for every finite `q`.
A group with such an element is not `S_q`-approximated.
