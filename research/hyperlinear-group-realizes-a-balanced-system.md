---
rg: 2
id: hyperlinear-group-realizes-a-balanced-system
kind: claim
title: Some hyperlinear group contains a realization of a balanced system of local groups over a finite field
distinct_from:
  hyperlinear-nonsurjunctive-group: that asks for a nonsurjunctive hyperlinear group; this asks for a concrete configuration of finite abelian subgroups in a hyperlinear group, and implies it.
  local-group-systems-obstruct-rank-models: that proves what a realization excludes; this asks for a realization in a hyperlinear group.
---

**OPEN.** There are a balanced system with a finite field `k`, in the sense of `local-group-systems-obstruct-rank-models`, and a realization of it in a hyperlinear group.

**Equivalent matrix form** (part 4 of that claim). For one fixed system there are unitary representations `rho_v` of `(Z/l)^2` on a common space `C^n` that agree on the shared
subgroups `Z/l` up to any prescribed error in normalized Hilbert--Schmidt norm, while every nontrivial element stays at distance at least `delta` from `1`, with one `delta > 0` for all errors. The dimension `n` may
depend on the error. Exact agreement is impossible in finite dimension.

**What a negative answer means.** Then none of the groups built by OpenAI's criterion from such a system is hyperlinear, because their base groups contain realizations.

## Attempts

- **Central quotients of sofic groups: excluded (2026-12-15).** By `central-quotients-of-sofic-groups-carry-no-balanced-system` no such quotient contains a realization. This covers the hyperlinear nonsofic groups of Burton and Juschenko,
  arXiv:2612.02968, Theorem A, Remark 2.3 and Theorem C. A witness cannot be a subgroup of a central quotient of a sofic group.
