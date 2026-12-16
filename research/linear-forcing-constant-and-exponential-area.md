---
rg: 2
id: linear-forcing-constant-and-exponential-area
kind: claim
title: "Some residually finite, finitely presented group has an exponential Dehn function, although its forcing constant for trivial words of length n is at most a constant times n"
distinct_from:
  finite-models-fill-loops-below-the-dehn-function: "That proves a gap between linear and quadratic, for all trivial words. This asks for a gap between linear and exponential."
  finite-models-can-fill-exponential-loops-linearly: "That proves the exponential gap for one sequence of words. This asks for it for all trivial words of the group at once."
artifacts:
  - notes/new-branches/only-two-reasons.md
---

**OPEN.** Sub-question of `haagerup-groups-without-broken-laws-are-sofic`.

**In plain words.** To fill a loop, a group needs a certain number of its relations. Can this number be exponential in the length of the loop, while finite models fill every loop at a price proportional to its length?

**Exact statement.** For a finite presentation of a group let `A(n)` be the largest forcing constant `A_R(w)` over the words `w` of length at most `n` that are trivial in the group, as defined in `forcing-constant-is-area-in-dimension-two`, and let `D(n)` be the Dehn function. There are a finite presentation of a residually finite group and numbers `C, c > 0` such that `A(n) <= C n` for all `n >= 1` and `D(n) >= 2^(cn)` for all large `n`.

**Known.** Always `A(n) <= D(n)`. For `L x Z`, with `L` an infinite, residually finite hyperbolic group with property (T), `A(n)` is linear and `D(n)` quadratic (`finite-models-fill-loops-below-the-dehn-function`). For one sequence of words in a residually finite group the gap is exponential (`finite-models-can-fill-exponential-loops-linearly`). In `Z^2` both functions are quadratic, and in the groups `BS(1,m)`, `m >= 2`, both are exponential (`forcing-constant-is-area-in-dimension-two`).

**Two ways in.** Each of these open claims would give a yes. If one of them is false, the question stays open.
- `forcing-constant-of-sl-n-z-is-linear`, for `SL(3,Z)`.
- `rf-hyperbolic-kazhdan-by-cyclic-group-exists`: a residually finite hyperbolic group with an infinite, finitely generated normal subgroup that has property (T) and quotient `Z`. Adding a letter that commutes with this subgroup gives the example (`normal-kazhdan-subgroups-make-loops-cheap`).

**What it would mean.** Between groups that finite models see correctly and groups that they cannot imitate there would be a wide middle ground: loops that are trivial in the group, but exponentially cheaper to fill in finite models.
