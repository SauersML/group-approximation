---
rg: 2
id: long-strips-of-an-integer-surface-forget-their-ends-proof
kind: route
title: "A crossing cluster with a fair sign would make the sum of the differences too large"
target: long-strips-of-an-integer-surface-forget-their-ends
requires: []
---

Notation as on the page of the statement. The idea: the clusters have independent fair signs, so a cluster that crosses the strip makes the sum of `h-h'` over the strip large in both directions. But the surface answers to a weak field like a Gaussian one, at every temperature, and that keeps this sum small.

**The clusters have independent fair signs.** Let `x`, `y` be neighbours at which `h-h'` has the same sign, and `m` as in the definition of the clusters. Exchanging `h_x` and `h'_x` alone raises the energy by `2m`. So, given the unordered pairs `{h_x,h'_x}`, the signs of `h-h'` are an Ising model with weight `e^(-2βm)` for unequal signs, without fields, since `h = h'` outside `B`. By Edwards and Sokal the open clusters have independent fair signs.

## Proof of the Theorem

**1. A field costs only its square.** For real numbers `η_e` with `|η_e| < β`

`E exp(Σ_e η_e ∇_e h) ≤ Π_e c(η_e)`, `c(η) = (cosh β - 1)/(cosh β - cosh η)`.

*Proof.* `Σ_k e^(-β|k|+ηk+ikθ) = sinh β/(cosh β - cosh(η+iθ))`. The real part of the denominator is `cosh β - cos θ cosh η > 0`, and `(cosh β - z)/(cosh β - z cosh η)` grows with `z = cos θ`. So the modulus is at most `c(η)` times the value at `η = 0`, which is positive. The partition function is the integral of the product of these factors over all angles whose divergence is 0 at the sites of `Λ`. QED

For `|η| ≤ β/2` we have `c(η) ≤ e^(aη^2)` with `a = a(β)`.

**2. The field on a block.** Sum along the lines of `B` in direction 2, from the site just outside, where the copies agree:

`Σ_(x in B) (h_x-h'_x) = X(h) - X(h')`, `X(h) = Σ_e θ_e ∇_e h`, `0 ≤ θ_e ≤ R`,

with `θ_e > 0` on `|B|` edges. By conditional independence given `ξ`, `ab ≤ (a^2+b^2)/2`, Jensen's inequality and step 1, for `2sR ≤ β/2`

`E exp(s Σ_B (h-h')) ≤ (E e^(2sX) + E e^(-2sX))/2 ≤ exp(4as^2R^2|B|)`, `|B| = nR^(D-1)`.

**3. A crossing cluster would cost more.** Let `m_i` be the sum of `|h-h'|` over the `i`-th cluster; it is at least the number of its sites. By the fair signs the left side is `E Π_i cosh(s m_i) ≥ P(some cluster crosses B) cosh(sn)`, since a crossing cluster has a site in each of the `n` slices. Take `s = 1/(8a'R^(D+1))`, `a' = max(a, 1/(2β))`. Then `2sR ≤ β/2`, and the right side is at most `e^(sn/2)`. So the probability is at most `e^(sn/2)/cosh(sn) ≤ 2e^(-sn/2)`, which is the Theorem with `C = 16a'`. QED

## Proof of the Corollary

Open the edges to the near data by the same rule. A cluster that contains a place of the near data where the copies differ has a fixed sign; all others have independent fair signs. If no cluster with a fixed sign meets the last slice, exchange `h` and `h'` on all clusters that meet it. This keeps the joint law and the event. So the total variation distance is at most the probability that a cluster with a fixed sign meets the last slice. Such a cluster crosses `B`: it leads from the near data to the last slice, and it cannot pass through the far end, where the copies agree.

Whether `B` is crossed is decided by the heights in `B` and the coins of the edges in `B`. So its probability can be compared with the one for flat ends. The data at one end change the weight at `R^(D-1)` edges by a factor of at most `e^(βH)` each, and the normalisation by the same. With two ends and two copies this is the factor `exp(8βH R^(D-1))` in front of the bound of the Theorem. QED
