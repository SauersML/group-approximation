---
rg: 2
id: fpbs-rank-100-amalgam-has-no-fixed-price
kind: claim
title: An explicit amalgam of a free group of rank 100 with a direct product has two free actions of different cost (OpenAI)
distinct_from:
  fpbs-fixed-price-counterexample-exists: that is the bare existence of some group without fixed price; this is the published theorem on one finitely generated group, with explicit bounds, which also refutes statements restricted to finitely generated groups.
artifacts:
  - https://github.com/openai/math/tree/main/preprints/A-group-without-fixed-price-October-5-2026
---
**ESTABLISHED (literature import)** by `fpbs-rank-100-amalgam-no-fixed-price-citation`, from an unrefereed preprint.

Let `A` be the free group on `a, b_1, ..., b_99`, let `w = a b_1 a b_2 ... a b_99 a`, and let `J = <b_1, ..., b_99, w> <= A`.
Put `Γ = A *_J (J x <t>)` with `<t>` infinite cyclic. Then there is an explicit `η > 0` such that
- the Bernoulli action `Γ` on `[0,1]^Γ` has cost at least `1 + η`;
- for every integer `M > 100`, the product of that action with the action of `Γ` on `Z/M` through the homomorphism `a -> 1`,
  `b_i -> 0`, `t -> 0` is free and p.m.p. and has cost at most `1 + 99/M`.

So `Γ`, a finitely generated group, does not have fixed price.

**Direct consequences.**
- The infimum of the costs of free actions of `Γ` is `1`, so `beta_1^(2)(Γ) = 0` by Gaboriau's inequality
  (`fpbs-amen2-betti-cost-input`). The Bernoulli cost of `Γ` is therefore strictly larger than `1 + beta_1^(2)(Γ)`.
- All free actions of `Γ` have finite cost, since `Γ` is finitely generated. So the pseudocosts differ too
  (`tucker-drob-pseudocost-exhaustion-bounds`, item 1).
- An action can become more expensive under a factor map of free actions: the second action maps onto the first.

**What stays open.** Fixed price for groups with property (T), and for the other classes named in this lane, is not touched.
