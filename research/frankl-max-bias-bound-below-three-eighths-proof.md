---
rg: 2
id: frankl-max-bias-bound-below-three-eighths-proof
kind: route
title: This is Proposition 5 in the proof of the max-bias inequality
target: frankl-max-bias-bound-below-three-eighths
requires: []
---
The statement is Proposition 5 of frankl-max-bias-edge-isoperimetry-proof, multiplied by 2^n: there w(A) = |∂A|/2^n, F(β,μ) = β log2(1/β) + βψ(μ) - βη(β) and μ = m/k, and Proposition 5 says w(A) >= F(β,μ) for every n and every nonempty A of density β < 3/8. Sections 1 to 5 of that page contain the complete proof (an induction on n, with the finite check (V0)-(V6) in exact arithmetic). Section 6 of that page, which derives the bound for k <= 2^(n-4), is not used.

The functions are the same: ψ is given there by the same nodes with the value 0 beyond 1, and σ = 3/16. That ψ is nonincreasing is (V0), and that η is nondecreasing is Lemma E there.

The example: for β <= 1/8, η(β) <= η(1/8) = (3/16)(1 - (1/2)log2 e) < 0.0523, and ψ(m/k) >= ψ(1/2) = 0.654 for m <= k/2. ∎
