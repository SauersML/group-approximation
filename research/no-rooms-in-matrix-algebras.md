---
rg: 2
id: no-rooms-in-matrix-algebras
kind: claim
title: "Matrix algebras contain no system of rooms with a fixed separation, many rooms and small tolerance"
distinct_from:
  brin-2v-tracial-collapse: "That is a statement about the group 2V; this is the statement about matrices, with no group in it, that its proof uses."
  two-tapes-switch-test: "That concerns matrix models of 2V; this concerns arbitrary matrices."
artifacts:
  - GroupApproximation/TwoTapes/NoRooms.lean
  - GroupApproximation/TwoTapes/Interface.lean
---

**Status: proved in Lean 4** (`no_rooms` in `GroupApproximation/TwoTapes/NoRooms.lean`, with Mathlib, without assumptions beyond Lean's three standard axioms; on main since c89a96f70; commit 931aff432, which contains it, was built from nothing in [run 49737900212](https://github.com/SauersML/group-approximation/actions/runs/49737900212), log in `research/artifacts/two-tapes-illustrated/lean-cold-build-931aff432.txt`). This is the group-free half of the direct argument for Brin's group 2V.
The definitions below were compared with the structure `Rooms` in `Interface.lean` by one AI agent: same lists, same test list, same normalized norms, same three conditions. Lean also allows `d = 0`. The proof is written out in Sections 5 to 7 of `research/artifacts/two-tapes-illustrated/ideal.tex`.

## Definitions

`M_d` carries the normalized trace `τ` and the norm `‖x‖_2 = τ(x^*x)^(1/2)`. A **list** is a finite family `X = (X_i)` in `M_d`, with

```text
|X|^2 = Σ_i ‖X_i‖_2^2,    cov X = Σ_i |X_i><X_i|  (a positive operator on M_d),    uX = (u X_i u^*)  for unitary u.
```

`X` is **full** if `Σ X_i^* X_i = Σ X_i X_i^* = 1`, and **symmetric** if `cov X = cov (X_i^*)`. `XY` is the list of all products `X_i Y_j`. The mixture of `n` lists is their
concatenation, multiplied by `n^(-1/2)`. For a finite family `u = (u_s)` of unitaries, `E_u(X)^2 = Σ_s |u_s X − X|^2`. `X` is **good** for `(u, α)` if it is full and symmetric and `E_u(X) ≤ α`. For a list `Y` and a unitary `B` put

```text
T(Y,B) = mixture of  Y,  YY,  YYY,  Y Q Y,      Q = (B, B^*)/√2 .
```

Let `d ≥ 1`, `m ≥ 2`, `ε, κ > 0`. A **system of rooms** with these parameters consists of `α ≥ 0` and, for each sign `s in {+,−}`, a finite family `u^s` of unitaries of `M_d`, unitaries
`p^s_1, …, p^s_m`, and unitaries `H^s, B^s`, such that for each sign `s`:

1. `‖H^s B^s − B^s H^s‖_2 ≥ κ`;
2. `|H^s (p^s_j X) − (p^s_j X) H^s| ≤ ε` and the same for `B^s`, for every `j` and every list `X` that is good for `(u^s, α)`;
3. for every `X` that is good for `(u^s, α)` and every `i`, let `Y_i` be the mixture of the `p^s_j X` over `j ≠ i`. There are lists `E` and `D` with the same index set such that
   `cov E = cov( (p^s_i)^(-1) T(Y_i, B^s) )`, `D` is good for `(u^(−s), α)`, and `|E − D| ≤ ε`.

## Statement

For every `κ > 0` there are `m ≥ 2` and `ε > 0` such that for no `d` there is a system of rooms with the parameters `d, m, ε, κ`.

Uses: `contracting-branching-pairs-are-not-hyperlinear`.
