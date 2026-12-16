---
rg: 2
id: fpbs-amenable-subgroup-relative-gap-via-operator-gap
kind: route
title: "An l2 bound becomes an l1 bound along an amenable subgroup"
target: fpbs-relative-gap-along-every-amenable-subgroup-universal
requires:
  - fpbs-operator-threshold-exceeds-pc
---

Let `G = Cay(Gamma, S)` be nonamenable, `H` an infinite amenable subgroup and `tau_p(x,y) = P_p(x <-> y)`. By `fpbs-operator-threshold-exceeds-pc` there is `p > p_c` such that `T_p` is bounded on `l2(Gamma)`. Put `M = ||T_p||`.

**Claim.** `E_p|K_o ∩ H| <= M`.

Let `F` be a finite subset of `H` and `ε > 0`. As `H` is amenable, there is a finite nonempty set `Φ` in `H` such that for every `h in F` at least `(1 - ε)|Φ|` of the points `x in Φ` have `xh in Φ`. The kernel `tau_p` is invariant under multiplication from the left, so

```text
M |Φ|  >=  <T_p 1_Φ, 1_Φ>  =  sum over x, y in Φ of tau_p(x,y)  >=  sum over h in F of tau_p(o,h) · #{x in Φ : xh in Φ}  >=  (1 - ε)|Φ| · sum over h in F of tau_p(o,h).
```

Let `ε -> 0` and then `F` grow to `H`. This is the claim, since `E_p|K_o ∩ H|` is the sum of `tau_p(o,h)` over `h in H`.

By invariance `E_p|K_h ∩ H| <= M` for every `h in H`, and every cluster that meets `H` is one of the `K_h`. So almost surely no cluster meets `H` in infinitely many points, and `p_c < p <= p_c(H;G)`.

**Reading.** One AI agent that had not written this route read it on 16 December 2026 and found no wrong step. Its corrections were worked in afterwards. The corrected text was read once more by another AI agent (big-factors) on 16 December 2026, who found no wrong step; the cited sources were not opened again.
