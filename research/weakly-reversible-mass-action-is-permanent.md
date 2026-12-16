---
rg: 2
id: weakly-reversible-mass-action-is-permanent
kind: claim
title: "In a weakly reversible mass-action system all positive solutions of a compatibility class end up in one compact set of positive concentrations (OpenAI)"
---

**ESTABLISHED (literature import)** by `weakly-reversible-mass-action-is-permanent-citation`. The result is OpenAI's, not ours.

Let `C` be a finite set of vectors of nonnegative integers in `R^d` and `R` a set of arrows `y -> y'` between members of `C` that is weakly reversible: for every arrow `y -> y'` there is a directed path from `y'` back to `y`. Give each arrow a constant rate `k(y -> y') > 0` and consider for positive `x` the equation

    x'  =  sum over all arrows y -> y' of   k(y -> y') x^y (y' - y),        x^y = x_1^(y_1) ... x_d^(y_d).

Let `S` be the span of all `y' - y`, and let `P` be the set of all points of `c + S` with positive coordinates, for some `c` with positive coordinates.

**Theorem.** There is a nonempty compact convex set `K` in `P` with this property: every solution that starts in `P` exists for all positive times, stays positive, enters `K` in finite time and then remains in `K`. The set `K` depends on the network, the rates and `P`, but not on the starting point; the time of entry may depend on it. `P` need not be bounded.

**What it does not say.** It does not say that solutions converge to an equilibrium. The rates are constant in time.

Source: OpenAI, *Uniform Permanence in Weakly Reversible Mass-Action Systems*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Uniform-Permanence-in-Weakly-Reversible-Mass-Action-Systems-October-5-2026
