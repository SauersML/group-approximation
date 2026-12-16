---
rg: 2
id: odd-order-class-deficiency-many-values
kind: claim
title: "If the exponent of 2 in m > 0 is odd or of the form 3^r - 1, there is a finite non-abelian group G of odd order with |G| - k(G) = 16m: part of Kourovka 20.52 (Martín Salvador, Ben Avi, Lean proofs)"
---
**Sources.**

- Marcos Martín Salvador, *Kourovka problem 20.52, a partial answer*, registered on 27 November 2026 as [PALOMAR-2026-11-27-000085](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000085&version=1). Lean: [`Challenge.lean`](https://github.com/marcosmartinsalvador/conjecture-proofs-palomar/blob/cc2c9abe671ff1219cd8d573aeac3436ff1dd176/kourovka_20_52_class_deficiency/Challenge.lean), theorem `result`.
- Ariel Ben Avi, *Kourovka problem 20.52, a partial result*, registered on 8 December 2026 as [PALOMAR-2026-12-08-000062](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000062&version=1). Lean: [`palomar/Challenge.lean`](https://github.com/arielbenavi/kourovka-20-52/blob/29d3cf3cce924cdb346df8b1b1e88a5eb23417f3/palomar/Challenge.lean), theorem `kourovka_20_52_family`.

**Status.** Reported, with Lean proofs. The registry records a check by two Lean kernels, con-ron and nanoda. Both sources say that Claude Fable 5.2 wrote the Lean proof, and that no mathematician has reviewed the result. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, mentions the first result in its comment to the problem.

**What we checked** (16 December 2026). We read both Lean statements with their definitions. A script found the same statements in the proof files and no `sorry` there. We did not run Lean and did not check the proofs.

## Statement

`k(G)` is the number of conjugacy classes of `G`, and `v(m)` is the exponent of 2 in `m`.

**Theorem.** Let `m > 0` be an integer such that `v(m)` is odd, or `v(m) = 3^r - 1` for some `r ≥ 0`. Then there is a finite non-abelian group `G` of odd order with `|G| - k(G) = 16m`.

The case `r = 0` is that of odd `m`. So the theorem covers `v(m) = 0, 1, 2, 3, 5, 7, 8, 9, 11, ...`; the first values that it does not cover are `v(m) = 4, 6, 10`. For these values groups are reported without Lean: a preprint of A. Ferudun (2026), as Ben Avi's notes and Jiao's paper describe it, has groups for `m = 2^j` for all `j ≤ 120` except 14, 34 and 64.

## What it answers

Problem 20.52 (D. MacHale) asks whether every `m > 0` occurs. By a theorem of Burnside `|G| - k(G)` is divisible by 16 for every finite group `G` of odd order. The theorem is a yes for many `m` and does not decide the problem. There is a reported no: `no-odd-order-group-with-class-deficiency-2-to-18`, with `m = 16384 = 2^14`. The two do not contradict each other: 14 is neither odd nor of the form `3^r - 1`.
