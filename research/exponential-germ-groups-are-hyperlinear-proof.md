---
rg: 2
id: exponential-germ-groups-are-hyperlinear-proof
kind: route
title: Germs asymptotic to the identity have derivative tending to 1, and the levels give an extension by the integers
target: exponential-germ-groups-are-hyperlinear
requires:
  - groups-asymptotic-to-translations-are-hyperlinear
  - amenable-quotient-preserves-metric-approximability
---

We use the monotonicity theorem for o-minimal structures: near +∞ a definable function of one variable is constant or strictly monotone, and it is continuously differentiable with definable derivative. So the germs of the definable functions f with f(x) → +∞ form a group 𝓖 under composition, and all of them are strictly increasing near infinity. For f ≠ g in 𝓖 the difference f − g is definable and not 0 near infinity, so it has a constant sign there. Hence f < g, if f(x) < g(x) for all large x, is a total order on 𝓖, and it is invariant from both sides.

**1.** Let f ∈ 𝓖 with f(x)/x → 1. The derivative f' is definable, so it is monotone near infinity and has a limit L ∈ [0, ∞]. By the mean value theorem f(x)/x → L. So L = 1. If f is not the identity, then f(x) ≠ x for all large x. So the group 𝓚 satisfies the hypothesis of `groups-asymptotic-to-translations-are-hyperlinear` with δ = 1, and 𝓚 is hyperlinear.

**2.** Now let exp be definable, and let every f ∈ 𝓖 have a level s(f). It is unique, since log_{k−s}(x) − log_{k−s'}(x) does not tend to 0 if s ≠ s'.

*The level is a homomorphism onto ℤ.* Let f, g ∈ 𝓖. For all large k we have log_k(f(g(x))) − log_{k−s(f)}(g(x)) → 0, because g(x) → +∞. And log_{k−s(f)}(g(x)) − log_{k−s(f)−s(g)}(x) → 0 for all large k. So s(f∘g) = s(f) + s(g). The level of exp is 1.

*The kernel.* Let exp_k = log_{−k}, and for k ≥ 0 let 𝓝_k be the group of all f ∈ 𝓖 with log_k∘f∘exp_k ∈ 𝓚. It is isomorphic to 𝓚. If f ∈ 𝓝_k and h = log_k∘f∘exp_k, then log(h(e^x)) − x = log(h(e^x)/e^x) → 0; so f ∈ 𝓝_{k+1}, and moreover log_{k+1}(f(x)) − log_{k+1}(x) → 0. Repeating this, we see that f has level 0. Conversely let f have level 0. Then log_k(f(x)) − log_k(x) → 0 for some k ≥ 0. Putting exp_k(x) for x, we get log_k(f(exp_k(x))) − x → 0, so f ∈ 𝓝_k. So the kernel 𝓝 of the level is the union of the increasing sequence of groups 𝓝_k. Every finitely generated subgroup of 𝓝 lies in some 𝓝_k and is hyperlinear by 1. So 𝓝 is hyperlinear.

*The end.* 𝓝 is normal in 𝓖 and hyperlinear, and 𝓖/𝓝 ≅ ℤ is amenable. So 𝓖 is hyperlinear by `amenable-quotient-preserves-metric-approximability`. ∎
