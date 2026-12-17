---
rg: 2
id: heat-bath-walls-of-bounded-weight-always-settle-proof
kind: route
title: "Products of spins move like finite sets that are killed at a rate of at least δ, so only the chance of ever becoming empty is remembered"
target: heat-bath-walls-of-bounded-weight-always-settle
requires: []
---

The model, `δ` and `s_A` are as in the claim.

*Proof.* As a, a' = ±1, `tanh(J_v a + J_v' a') = α_e a + β_e a'` with α_e, β_e >= 0 and `α_e + β_e = tanh(J_v+J_v') <= 1-δ`. Let ∂v be the set of all edges at v. Then s_e a = s_(∂v), and

    L s_A  =  Σ_(e in A) ( - s_A + α_e s_(A Δ ∂v) + β_e s_(A Δ ∂v') ).

So A moves as a Markov chain of finite sets: each e in A rings at rate 1, then A becomes A Δ ∂v with probability α_e, A Δ ∂v' with probability β_e, and otherwise the chain is killed. (It doesn't explode, as |A| grows at most at a rate proportional to |A|.) While A is not empty, it is killed at a rate of at least δ. The empty set stays, with s_∅ = 1. So E s_A(t) = P(A is empty before t) + an error of at most P(alive and not empty at t) <= e^(-δt). The limit P(A ever becomes empty) doesn't depend on the start, and it is approached with an error of at most 2e^(-δt). ∎

*The method is the usual duality for spin systems (Holley and Stroock). I don't claim that the statement is new.*
*Checked by machine:* 36 random cases on three small graphs. The formula for L s_A and detailed balance hold up to rounding, the bound with 2e^(-δt) holds from random starts. (H) holds in 20000 random cases.
